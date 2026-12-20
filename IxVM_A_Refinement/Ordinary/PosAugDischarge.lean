import IxVM_A_Refinement.Ordinary.PosAugRel
import IxVM_A_Refinement.Ordinary.BridgeFormers
import IxVM_A_Refinement.Ordinary.WireBlock
import IxVM_A_Refinement.Ordinary.ElimDeclared
import IxVM_A_Refinement.Ordinary.ScopedCtxLift
import IxVM_A_Refinement.Core.RomBound
import IxVM_A_Refinement.Core.Open

/-! # Discharging `PosAugRelHyps`, `blockNestCtx`, `classRead`, and fuel/outside obligations

Discharges as many as possible of the remaining hypotheses of
`PosAugRel.positivity_and_classes_of_posRel`:

1. **`whnfGood` & `hinstBd`** (Section 1): discharged unconditionally from `Core.CoreGood cS calls`
   when observed `KernelWhnf::whnf` / `KernelSubst::expr_inst1` child-call lists lie in `calls`.
2. **`caddrNotMem`, `caddrIsMem`, `memBlockPos`, `memBlockNeg`** (Section 2): discharged from
   `Core.ScopedLoadFacts cS`, `[cS.TableKeyed]`, `cS.t.wf = true`, singleton `blocks = [b]`, and
   block member/projection facts via `Core.keyOf_inj` and `Decl.addr_list_contains_singleton_spec`.
3. **`mentionsOne` (on `Let`-free terms) & `argsBound`** (Section 3):
   - `mentionsOne` is discharged unconditionally on `Let`-free heap terms (`NoLetHeap`) from
     `caddrIsMem`; as noted in `PosAugRel`, a `KExprNode::Let` node whose type or unused value
     mentions the block can genuinely return `1` while its ζ-expanded `Core.Tm` does not.
   - `argsBound` (`As.length < 18446744069414584321`) is discharged unconditionally from
     `IxVM.Consistency.Bounded calls` via `RomBound.bounded_descent_lt` on the `SpineChain`
     `HeapDescent` of `KernelTypes::collect_spine`.
4. **`whnfTransport`, `contKeyBridge`, and satisfiable `ScopedPosAugBridge`** (Section 4):
   - **Obstruction 1 (`PosAugRelHyps.whnfTransport`)**: `PosAugRelHyps.whnfTransport` universally
     quantifies over all `w_raw` with `rulesJ.whnf cS.env d_circ e_raw w_raw` (including
     `w_raw = e_raw` via `Red.refl` for `freeBridge` AND any reduced `w_raw` for the other four
     branches). Since `(oracleOps T).whnf cS.env dep e_nest` is deterministic, no single `w_nest`
     can satisfy `PosRel` against both an unreduced redex `e_raw` and a head-different reduct
     `w_raw`. We therefore instantiate `BridgePositivity.ScopedPosAugBridge` directly
     (`scopedPosAugBridge_discharged`), discharging `freeBridge` unconditionally from `caddrNotMem`
     + `hwhnfFree_nestOcc` (using `oracleOps_whnf_exists ⟨e_nest, .refl⟩`) and requiring WHNF
     transport only on observed `KernelWhnf::whnf` reducts where `e_raw` mentions the block.
   - **Obstruction 2 (`PosAugRelHyps.contKeyBridge` / `∀ fuel', ContKeyOk ... fuel' ...`)**:
     `PosAugSemantic.contApp`, `ScopedPosAugBridge.contAppBridge`, and `PosAugRelHyps.contKeyBridge`
     require `∀ fuel', ContKeyOk ... fuel' ...` including `fuel' = 0`. Since every constructor of
     `PosFieldOk` requires `fuel + 1`, `ContKeyOk ... 0 ...` is uninhabited for any container with
     a constructor having ≥ 1 field. We discharge `contKeyBridge` unconditionally in the flat
     (no-container) case and provide `contKeyOk_of_aux_discharged` at any sufficient `fuel'`.
5. **`blockNestCtx`** (Section 5): discharged **unconditionally** from
   `BlockIndsRunJ ops rulesJ env p₀ isRec env₁ cvTas p₁` and `p₀.memberNames.Nodup` via
   `front_blockIndsRunJ_formers`, `blockIndsRunJ_freshAt`, and `front_consBlockInds_find?_mem`.
6. **`classRead`, `hlen`, `hpref`, `hsuff`** (Section 6): discharged from the motive-first recursor
   prefix layout and `Declared.ReadsBlock` (`1 < es.length` + `OriginalPrefix` / `RecursorsPinned`).
7. **Fuel bound `d + 1 ≤ whnfWalkFuel crest` and `houtside` / `Level.isEquiv` 10k-fuel cap**
   (Section 7):
   - `d + 1 ≤ whnfWalkFuel crest` is discharged unconditionally whenever `d < fuelSlack` (`d < 1024`).
     For `d ≥ 1024` (a Pi-telescope manufactured by WHNF reduction beyond `crest.depth + 1024`),
     `whnfWalkFuel crest = crest.depth + 1024` is a genuine fuel cap in `IxCK`.
   - `Level.isEquiv sL ctx.sort = some true` in `houtside` (and `nestInstType`) is discharged
     unconditionally whenever `Level.simplify sL = Level.simplify ctx.sort`. For arbitrary
     semantically equivalent levels (`∀ φ, Level.eval φ sL = Level.eval φ ctx.sort`) with
     `Level.simplify sL ≠ Level.simplify ctx.sort`, `Level.isEquiv` calls `Level.leq` with
     `Level.defaultFuel = 10000`, so `houtside` IS blocked by the 10k fuel cap in `IxCK`.
-/

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement
open IxVM.Refinement.Core (KExpr KKey KLevel bmeta ixAddr addrTy kexprEnum kexprListEnum
  addrListEnum kciEnum iprjAddr)
open IxVM.Refinement.Obs
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 100000

/-! ## Section 1: `whnfGood` and `hinstBd` from `Core.CoreGood cS calls` -/

/-- Discharges `PosAugRelHyps.whnfGood` directly from `Core.CoreGood cS calls` on `ObservedIn calls`. -/
theorem whnfGood_of_coreGood_sub {cS : Core.ScopedCtx} {calls : List (Call F)} {rc : SV}
    (hgood : Core.CoreGood cS calls) :
    ∀ {dom types w h₁ h₂},
      ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂ →
      ObsCoreGood cS "KernelWhnf::whnf" [rc, dom, types] h₁ w h₂ := by
  intro dom types w h₁ h₂ hobs
  obtain ⟨cs, ev, _, hin⟩ := hobs
  exact ⟨cs, ev, hgood.sub hin⟩

/-- Discharges `hinstBd` for `positivity_and_classes_of_posRel` directly from `Core.CoreGood cS calls`
on `ObservedIn calls`. -/
theorem hinstBd_of_coreGood_sub {cS : Core.ScopedCtx} {calls : List (Call F)}
    (hgood : Core.CoreGood cS calls) :
    ∀ {b v b' : SV} {h h₁ : Heap F},
      ObservedIn calls "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁ →
      ∃ cs, ObsFn W "KernelSubst::expr_inst1" [b, v, .field 0] h b' h₁ cs ∧
        IxVM.Consistency.Bounded cs := by
  intro b v b' h h₁ hobs
  obtain ⟨cs, ev, _, hin⟩ := hobs
  exact ⟨cs, ev, (hgood.sub hin).bounded⟩

/-! ## Section 2: `caddr_is_peer`, `caddrNotMem`, `caddrIsMem`, `memBlockPos`, `memBlockNeg` -/

private theorem tableKeyed_ne_unresolved (cS : Core.ScopedCtx) [cS.TableKeyed]
    (a : _root_.Address) : cS.κ a ≠ Core.unresolvedKey := by
  rw [Core.ScopedCtx.κ_eq cS]
  unfold Core.keyOf
  split <;> exact nofun

private theorem tableKeyed_inj (cS : Core.ScopedCtx) [cS.TableKeyed]
    (hwf : cS.t.wf = true) {x y : _root_.Address}
    (hxy : cS.κ x = cS.κ y) : x = y := by
  rw [Core.ScopedCtx.κ_eq cS] at hxy
  exact Core.keyOf_inj hwf hxy

/-- Block-level metadata connecting `cS.E`, `cS.env`, and `ctx.names` for an ordinary inductive
block at address `b`. -/
structure BlockPeerMeta (cS : Core.ScopedCtx) (ctx : NestCtx .anon) (b : Bytes.Address) : Prop where
  /-- Every `recordAt` entry in `cS.E` decodes via `deConstantExact` from its stored raw bytes. -/
  recordAtBytes : ∀ {x : _root_.Address} {c : Ixon.Constant},
    Ix.Cert.recordAt cS.E x = some c →
    ∃ lc, cS.E.consts.get? x = some lc ∧ Ixon.deConstantExact lc.rawBytes = .ok c
  /-- The block record at `ixAddr b` is a `.muts xs` whose size equals `ctx.names.length`. -/
  blockRecord : ∃ (cb : Ixon.Constant) (xs : Array Ixon.MutConst),
    Ix.Cert.recordAt cS.E (ixAddr b) = some cb ∧
    cb.info = .muts xs ∧
    xs.size = ctx.names.length
  /-- Every member key in `ctx.names` resolves to an `.indInfo` in `cS.env` backed by a
  table-valid `.iPrj` record in `cS.E` pointing at block `b`. -/
  memRecord : ∀ n ∈ ctx.names,
    ∃ (a_m : _root_.Address) (cm : Ixon.Constant) (cv : ConstantVal .anon) (caps : IndCaps .anon)
      (m : UInt64),
      n = cS.κ a_m ∧
      cS.env.find? n = some (.indInfo cv caps) ∧
      Ix.Cert.recordAt cS.E a_m = some cm ∧
      cm.info = .iPrj ⟨m, ixAddr b⟩ ∧
      Ingress.ConstantTablesValid cm ∧
      m.toNat < ctx.names.length
  /-- Every in-bounds table-valid `.iPrj` record in `cS.E` pointing at block `b` is one of
  `ctx.names`, at its slot index `m`, with matching parameter/index counts and `nestArity`. -/
  blockProj : ∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
    m < ctx.names.length →
    Ix.Cert.recordAt cS.E (ixAddr a) = some cm →
    Ingress.ConstantTablesValid cm →
    cm.info = .iPrj ⟨m.toUInt64, ixAddr b⟩ →
    ∃ (hm : m < ctx.names.length) (cb : Ixon.Constant) (xs : Array Ixon.MutConst)
      (ind : Ixon.Inductive),
      ctx.names[m]'hm = cS.κ (ixAddr a) ∧
      Ix.Cert.recordAt cS.E (ixAddr b) = some cb ∧
      cb.info = .muts xs ∧
      xs[m]? = some (.indc ind) ∧
      ind.params.toNat = ctx.nP ∧
      ctx.nP + ind.indices.toNat = nestArity ctx (cS.κ (ixAddr a)) ∧
      ctx.nP + ind.indices.toNat < 18446744069414584321

private theorem get_ci_iprj_bound_and_tv {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {b a : Bytes.Address} {ca ptr : SV}
    {h h' : Heap F} {cs : List (Call F)} {cm : Ixon.Constant} {i : F}
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS cs)
    (hca : Bytes.RepAddressRef addrTy h a ca)
    (ev : ObsFn W "Ingress::get_ci" [ca] h ptr h' cs)
    (hrec : Ix.Cert.recordAt cS.E (ixAddr a) = some cm)
    (hinfo : cm.info = .iPrj ⟨(ZMod.val i).toUInt64, ixAddr b⟩) :
    ZMod.val i < ctx.names.length ∧ Ingress.ConstantTablesValid cm := by
  obtain ⟨_, rawBytes, c, _, hh, hk, deExact, _, htv, _, hraw⟩ :=
    Ingress.get_ci_spec hgood.bounded hca ev
  obtain ⟨lc, hget, hde⟩ := hmeta.recordAtBytes hrec
  have hbytesEq : rawBytes = lc.rawBytes := Core.load_escape hget hgood.noCollision rawBytes hh hk
  rw [hbytesEq, hde] at deExact
  have hcEq : c = cm := (Except.ok.inj deExact).symm
  subst hcEq
  refine ⟨?_, htv⟩
  simp only [Ingress.GetCIRawResult, hinfo] at hraw
  obtain ⟨-, pay, cB, msB, indB, _, hhB, hkB, deB, _, hmutsB, hmemB, _, _⟩ := hraw
  obtain ⟨cb, xs, hrecB, hmuts0, hsize⟩ := hmeta.blockRecord
  obtain ⟨lcB, hgetB, hdeB⟩ := hmeta.recordAtBytes hrecB
  have hpayEq : pay = lcB.rawBytes := Core.load_escape hgetB hgood.noCollision pay hhB hkB
  rw [hpayEq, hdeB] at deB
  have hcBEq : cB = cb := (Except.ok.inj deB).symm
  subst hcBEq
  have hmsEq : msB = xs := Ixon.ConstantInfo.muts.inj (hmutsB.symm.trans hmuts0)
  subst hmsEq
  rw [Array.getElem?_toList] at hmemB
  have hlt := (Array.getElem?_eq_some_iff.mp hmemB).1
  have hi_lt : ZMod.val i < 18446744069414584321 := ZMod.val_lt i
  have htoNat : (ZMod.val i).toUInt64.toNat = ZMod.val i := by
    simp only [Nat.toUInt64]
    exact Nat.mod_eq_of_lt (Nat.lt_trans hi_lt (by decide))
  rw [htoNat, hsize] at hlt
  exact hlt

/-- Multi-member `KernelCheck::caddr_is_peer` specification against singleton `blocks = [b]`:
returns `1` iff `cS.κ (ixAddr a) ∈ ctx.names`, and `0` iff `cS.κ (ixAddr a) ∉ ctx.names`. -/
theorem caddr_is_peer_block_spec {cS : Core.ScopedCtx} [cS.TableKeyed]
    {ctx : NestCtx .anon} {b a : Bytes.Address} {ca blocks r : SV} {h h' : Heap F}
    {cs : List (Call F)}
    (hwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS cs)
    (hca : Bytes.RepAddressRef addrTy h a ca)
    (hbas : RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b] blocks)
    (ev : ObsFn W "KernelCheck::caddr_is_peer" [ca, blocks] h r h' cs) :
    (r = .field 1 ∧ ctx.names.contains (cS.κ (ixAddr a)) = true) ∨
    (r = .field 0 ∧ ctx.names.contains (cS.κ (ixAddr a)) = false) := by
  have hne_unres : cS.κ (ixAddr a) ≠ Core.unresolvedKey := tableKeyed_ne_unresolved cS (ixAddr a)
  match Obs.«KernelCheck::caddr_is_peer».obs ev with
  | .Induct (m2 := m2) (p9 := p9) (cs15 := cs15) (x_ba := xba) (ev17 := ev_ci)
      (ld11 := ld) (ev94 := ev_in) (hc111 := hc) .. =>
    subst hc
    have hg1 : Core.CoreGood cS cs15 := hgood.sub (fun x hx => by simp [hx])
    have hall1 : cS.allowedTop "Ingress::get_ci" [ca] h := hgood.allowedTop (by simp)
    have hbas' := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      ev_ci.heap_extends hbas
    obtain ⟨cm, b', i, hrec, hb', _, hinfo⟩ :=
      hlf.inductRecord ca p9 h m2 cs15 a _ _ _ _ _ _ _ _ ev_ci hall1 hne_unres hg1.raw hca ld
    obtain ⟨_, hres_in⟩ := Decl.addr_list_contains_singleton_spec hbas' hb' ev_in
    rcases hres_in with ⟨rfl, hb_eq⟩ | ⟨rfl, hb_ne⟩
    · rw [hb_eq] at hinfo
      obtain ⟨hmLt, htv⟩ := get_ci_iprj_bound_and_tv hmeta hg1 hca ev_ci hrec hinfo
      obtain ⟨hm, _, _, _, hname, _, _, _, _, _, _⟩ := hmeta.blockProj a cm (ZMod.val i) hmLt hrec htv hinfo
      exact Or.inl ⟨rfl, List.contains_iff_mem.mpr (hname ▸ List.getElem_mem hm)⟩
    · refine Or.inr ⟨rfl, ?_⟩
      cases hmem : ctx.names.contains (cS.κ (ixAddr a)) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨a_m, cm_m, _, _, _, hkey, _, hrec_m, hinfo_m, _, _⟩ :=
          hmeta.memRecord _ (List.contains_iff_mem.mp hmem)
        have ha_eq : ixAddr a = a_m := tableKeyed_inj cS hwf hkey
        rw [ha_eq] at hrec
        have hcm_eq : cm = cm_m := Option.some.inj (hrec.symm.trans hrec_m)
        subst hcm_eq
        rw [hinfo_m] at hinfo
        injection hinfo with hprj
        exact hb_ne (Ixon.InductiveProj.mk.inj hprj).2.symm
  | .other (v1 := v1) (m2 := m2) (p9 := p9) (cs15 := cs15) (ev17 := ev_ci)
      (ld11 := ld) (hne112 := hne_ind) (he116 := hr) (hc118 := hc) .. =>
    subst hc
    have hg1 : Core.CoreGood cS cs15 := hgood.sub (fun x hx => by simp [hx])
    have hall1 : cS.allowedTop "Ingress::get_ci" [ca] h := hgood.allowedTop (by simp)
    refine Or.inr ⟨hr, ?_⟩
    cases hmem : ctx.names.contains (cS.κ (ixAddr a)) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨a_m, cm_m, _, _, m, hkey, _, hrec_m, hinfo_m, htv_m, hmLt_m⟩ :=
        hmeta.memRecord _ (List.contains_iff_mem.mp hmem)
      have ha_eq : ixAddr a = a_m := tableKeyed_inj cS hwf hkey
      rw [← ha_eq] at hrec_m
      have hm_eq : m.toNat.toUInt64 = m := UInt64.ofNat_toNat
      obtain ⟨_, cb, xs, ind, _, hcb, hxs, hind, _, _, _⟩ :=
        hmeta.blockProj a cm_m m.toNat hmLt_m hrec_m htv_m (by rw [hm_eq]; exact hinfo_m)
      obtain ⟨nl₂, ty₂, u₂, blk₂, b₂, ld_ind, _, _, _, _⟩ :=
        hlf.indRecord ca p9 h m2 cs15 a cm_m cb ⟨m, ixAddr b⟩ xs ind
          ev_ci hg1.raw hca hrec_m hinfo_m hcb hxs hind
      rw [ld] at ld_ind
      injection ld_ind with hv
      exact hne_ind [nl₂, ty₂, _, _, _, u₂, blk₂, _] rfl hv

/-- Discharges `PosAugRelHyps.caddrNotMem` from `Core.ScopedLoadFacts cS`, `BlockPeerMeta`,
and `Core.CoreGood cS` on `ObservedIn calls` `KernelCheck::caddr_is_peer` calls. -/
theorem caddrNotMem_of_scoped {cS : Core.ScopedCtx} [cS.TableKeyed]
    {ctx : NestCtx .anon} {b : Bytes.Address} {blocks : SV} {hStart : Heap F} {calls : List (Call F)}
    (hwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hbas : ∀ h₀, Heap.Extends hStart h₀ → RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b] blocks) :
    ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
      ctx.names.contains (cS.κ (ixAddr a)) = false := by
  intro a ca h₀ h₁ hext hca hobs
  obtain ⟨cs, ev, _, hin⟩ := hobs
  rcases caddr_is_peer_block_spec hwf hlf hmeta (hgood.sub hin) hca (hbas h₀ hext) ev with
    ⟨h01, _⟩ | ⟨_, hnotMem⟩
  · exact absurd (Aiur.Value.field.inj h01) zero_ne_one
  · exact hnotMem

/-- Discharges the converse (`caddr_is_peer ≠ 0 → ctx.names.contains (cS.κ (ixAddr a)) = true`)
from `Core.ScopedLoadFacts cS`, `BlockPeerMeta`, and `Core.CoreGood cS`. -/
theorem caddrIsMem_of_scoped {cS : Core.ScopedCtx} [cS.TableKeyed]
    {ctx : NestCtx .anon} {b : Bytes.Address} {blocks : SV} {hStart : Heap F} {calls : List (Call F)}
    (hwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hbas : ∀ h₀, Heap.Extends hStart h₀ → RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b] blocks) :
    ∀ {a : Bytes.Address} {ca v : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ v h₁ →
      v ≠ .field 0 →
      ctx.names.contains (cS.κ (ixAddr a)) = true := by
  intro a ca v h₀ h₁ hext hca hobs hne
  obtain ⟨cs, ev, _, hin⟩ := hobs
  rcases caddr_is_peer_block_spec hwf hlf hmeta (hgood.sub hin) hca (hbas h₀ hext) ev with
    ⟨_, hmem⟩ | ⟨h0, _⟩
  · exact hmem
  · exact absurd h0 hne

/-- Discharges `PosAugRelHyps.memBlockPos` from `Core.ScopedLoadFacts cS`, `BlockPeerMeta`,
and `Core.CoreGood cS` on `ObservedIn calls` `Ingress::get_ci` calls. -/
theorem memBlockPos_of_scoped {cS : Core.ScopedCtx} [cS.TableKeyed]
    {ctx : NestCtx .anon} {b : Bytes.Address} {blocks : SV} {hStart : Heap F} {calls : List (Call F)}
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hbas : ∀ h₁, Heap.Extends hStart h₁ → RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ [b] blocks) :
    ∀ {a : Bytes.Address} {caddr ptr cnl cty cnp cni cnc cuns cblk cidx : SV}
      {h₀ h₁ h₂ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a caddr →
      ObservedIn calls "Ingress::get_ci" [caddr] h₀ ptr h₁ →
      loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]) →
      ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₁ (.field 1) h₂ →
      ∃ (m nIdx : Nat) (hm : m < ctx.names.length),
        ctx.names[m]'hm = cS.κ (ixAddr a) ∧
        ctx.nP + nIdx = nestArity ctx (cS.κ (ixAddr a)) ∧
        ctx.nP + nIdx < 18446744069414584321 ∧
        (∀ {ptr' cnl' cty' cnp' cni' cnc' cuns' cblk' cidx' : SV} {h₃ h₄ : Heap F},
          Bytes.RepAddressRef addrTy h₃ a caddr →
          ObservedIn calls "Ingress::get_ci" [caddr] h₃ ptr' h₄ →
          loadValue h₄ ptr' = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
            [cnl', cty', cnp', cni', cnc', cuns', cblk', cidx']) →
          cnp' = .field (ctx.nP : F) ∧ cni' = .field (nIdx : F)) := by
  intro a caddr ptr cnl cty cnp cni cnc cuns cblk cidx h₀ h₁ h₂ hext hca hci hld hmem
  obtain ⟨cs_ci, ev_ci, hmem_ci, hin_ci⟩ := hci
  have hall_ci : cS.allowedTop "Ingress::get_ci" [caddr] h₀ := hgood.allowedTop hmem_ci
  have hne_unres := tableKeyed_ne_unresolved cS (ixAddr a)
  obtain ⟨cm, b', i, hrec, hb', _, hinfo⟩ :=
    hlf.inductRecord caddr ptr h₀ h₁ cs_ci a cnl cty cnp cni cnc cuns cblk cidx
      ev_ci hall_ci hne_unres (hgood.sub hin_ci).raw hca hld
  obtain ⟨_, ev_in, _, _⟩ := hmem
  obtain ⟨_, hres_in⟩ := Decl.addr_list_contains_singleton_spec (hbas h₁ (hext.trans ev_ci.heap_extends)) hb' ev_in
  rcases hres_in with ⟨_, hb_eq⟩ | ⟨h10, _⟩
  · rw [hb_eq] at hinfo
    obtain ⟨hmLt, htv⟩ := get_ci_iprj_bound_and_tv hmeta (hgood.sub hin_ci) hca ev_ci hrec hinfo
    obtain ⟨hm, cb, xs, ind, hname, hcb, hxs, hind, hnp_eq, harity, hsum_lt⟩ :=
      hmeta.blockProj a cm (ZMod.val i) hmLt hrec htv hinfo
    have hi_lt : ZMod.val i < 18446744069414584321 := ZMod.val_lt i
    have htoNat : (ZMod.val i).toUInt64.toNat = ZMod.val i := by
      simp only [Nat.toUInt64]
      exact Nat.mod_eq_of_lt (Nat.lt_trans hi_lt (by decide))
    refine ⟨ZMod.val i, ind.indices.toNat, hm, hname, harity, hsum_lt, ?_⟩
    intro ptr' cnl' cty' cnp' cni' cnc' cuns' cblk' cidx' h₃ h₄ hca' hci' hld'
    obtain ⟨cs', ev', _, hin'⟩ := hci'
    have hxs_at : xs[(⟨(ZMod.val i).toUInt64, ixAddr b⟩ : Ixon.InductiveProj).idx.toNat]? =
        some (.indc ind) := by
      simpa [htoNat] using hind
    obtain ⟨nl₂, ty₂, u₂, blk₂, b₂, hld₂, _, _, _, _⟩ :=
      hlf.indRecord caddr ptr' h₃ h₄ cs' a cm cb ⟨(ZMod.val i).toUInt64, ixAddr b⟩ xs ind
        ev' (hgood.sub hin').raw hca' hrec hinfo hcb hxs hxs_at
    rw [hld'] at hld₂
    simp only [Except.ok.injEq, Aiur.Value.construct.injEq, List.cons.injEq] at hld₂
    obtain ⟨-, -, -, -, hcnp', hcni', -⟩ := hld₂
    exact ⟨hcnp'.trans (by rw [hnp_eq]), hcni'⟩
  · exact absurd (Aiur.Value.field.inj h10) one_ne_zero

/-- Discharges `PosAugRelHyps.memBlockNeg` from `Core.ScopedLoadFacts cS`, `BlockPeerMeta`,
and `Core.CoreGood cS` on `ObservedIn calls` `Ingress::get_ci` calls. -/
theorem memBlockNeg_of_scoped {cS : Core.ScopedCtx} [cS.TableKeyed]
    {ctx : NestCtx .anon} {b : Bytes.Address} {blocks : SV} {hStart : Heap F} {calls : List (Call F)}
    (hwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hbas : ∀ h₁, Heap.Extends hStart h₁ → RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ [b] blocks) :
    ∀ {a : Bytes.Address} {caddr ptr cnl cty cnp cni cnc cuns cblk cidx vmem : SV}
      {h₀ h₁ h₂ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a caddr →
      ObservedIn calls "Ingress::get_ci" [caddr] h₀ ptr h₁ →
      loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]) →
      ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₁ vmem h₂ →
      vmem ≠ .field 1 →
      ctx.names.contains (cS.κ (ixAddr a)) = false ∧
        ∃ nPc : Nat, cnp = .field (nPc : F) ∧ nPc < 18446744069414584321 := by
  intro a caddr ptr cnl cty cnp cni cnc cuns cblk cidx vmem h₀ h₁ h₂ hext hca hci hld hnotMem hvmem
  obtain ⟨cs_ci, ev_ci, hmem_ci, hin_ci⟩ := hci
  have hall_ci : cS.allowedTop "Ingress::get_ci" [caddr] h₀ := hgood.allowedTop hmem_ci
  have hne_unres := tableKeyed_ne_unresolved cS (ixAddr a)
  have hg_ci := hgood.sub hin_ci
  obtain ⟨cm, b', i, hrec, hb', _, hinfo⟩ :=
    hlf.inductRecord caddr ptr h₀ h₁ cs_ci a cnl cty cnp cni cnc cuns cblk cidx
      ev_ci hall_ci hne_unres hg_ci.raw hca hld
  obtain ⟨_, ev_in, _, _⟩ := hnotMem
  obtain ⟨_, hres_in⟩ := Decl.addr_list_contains_singleton_spec (hbas h₁ (hext.trans ev_ci.heap_extends)) hb' ev_in
  have hb_ne : ixAddr b' ≠ ixAddr b := by
    rcases hres_in with ⟨h1, _⟩ | ⟨_, hne⟩
    · exact absurd h1 hvmem
    · exact hne
  have hnotMemKey : ctx.names.contains (cS.κ (ixAddr a)) = false := by
    cases hmem : ctx.names.contains (cS.κ (ixAddr a)) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨a_m, cm_m, _, _, _, hkey, _, hrec_m, hinfo_m, _, _⟩ :=
        hmeta.memRecord _ (List.contains_iff_mem.mp hmem)
      have ha_eq : ixAddr a = a_m := tableKeyed_inj cS hwf hkey
      rw [ha_eq] at hrec
      have hcm_eq : cm = cm_m := Option.some.inj (hrec.symm.trans hrec_m)
      subst hcm_eq
      rw [hinfo_m] at hinfo
      injection hinfo with hprj
      exact hb_ne (Ixon.InductiveProj.mk.inj hprj).2.symm
  obtain ⟨ci, _, v_ci, hld_ci, hrep_ci⟩ :=
    hlf.getCI caddr ptr h₀ h₁ cs_ci a ev_ci hall_ci hne_unres hg_ci hca
  rw [hld] at hld_ci
  injection hld_ci with hv
  have hrep' : Core.CIRep cS.κ h₁ (.construct kciEnum "Induct"
      [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]) ci := hv ▸ hrep_ci
  generalize hv_eq : Aiur.Value.construct kciEnum "Induct"
      [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx] = v_ci' at hrep'
  cases hrep' with
  | induct _ hcounts _ =>
    simp only [Aiur.Value.construct.injEq, List.cons.injEq] at hv_eq
    obtain ⟨-, -, -, -, hnp_eq, -⟩ := hv_eq
    obtain ⟨nP, _, _, hcnp, _, _, hnP_lt, _, _⟩ := hcounts
    exact ⟨hnotMemKey, nP, hnp_eq ▸ hcnp, Nat.lt_trans hnP_lt (by decide)⟩
  | axio _ | opaq _ | defn _ _ | thm _ _ | quot _ _ | ctor _ _ _ _ _ | recr _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [Aiur.Value.construct.injEq] at hv_eq
    exact absurd hv_eq.2.1 (by decide)

/-! ## Section 3: `mentionsOne` on `Let`-free terms and `argsBound` from `RomBound` -/

/-- Heap-level `Let`-freeness: no `KExprNode::Let` cell is reachable from `p` in heap `h`, and
every `Const` address pointer is already allocated in `h`. -/
inductive NoLetHeap (h : Heap F) : SV → Prop where
  | bvar {p v : SV} (ld : loadValue h p = .ok (.construct kexprEnum "BVar" [v])) : NoLetHeap h p
  | srt {p v : SV} (ld : loadValue h p = .ok (.construct kexprEnum "Srt" [v])) : NoLetHeap h p
  | lit {p v : SV} (ld : loadValue h p = .ok (.construct kexprEnum "Lit" [v])) : NoLetHeap h p
  | const {p ca us : SV} (ld : loadValue h p = .ok (.construct kexprEnum "Const" [ca, us]))
      (hca : ∃ v, loadValue h ca = .ok v) : NoLetHeap h p
  | app {p pf pa : SV} (ld : loadValue h p = .ok (.construct kexprEnum "App" [pf, pa]))
      (hf : NoLetHeap h pf) (ha : NoLetHeap h pa) : NoLetHeap h p
  | lam {p pt pb bi : SV} (ld : loadValue h p = .ok (.construct kexprEnum "Lam" [pt, pb, bi]))
      (ht : NoLetHeap h pt) (hb : NoLetHeap h pb) : NoLetHeap h p
  | forallE {p pt pb bi : SV}
      (ld : loadValue h p = .ok (.construct kexprEnum "Forall" [pt, pb, bi]))
      (ht : NoLetHeap h pt) (hb : NoLetHeap h pb) : NoLetHeap h p
  | proj {p s idx x : SV} (ld : loadValue h p = .ok (.construct kexprEnum "Proj" [s, idx, x]))
      (hx : NoLetHeap h x) : NoLetHeap h p

private theorem loadValue_mono_dis {h₁ h₂ : Heap F} {p v : SV}
    (ext : Heap.Extends h₁ h₂) (ld : loadValue h₁ p = .ok v) :
    loadValue h₂ p = .ok v := by
  cases p with
  | ptr t addr =>
    simp only [loadValue] at ld ⊢
    cases hget : h₁[addr]? with
    | none => rw [hget] at ld; cases ld
    | some val =>
      rw [hget] at ld
      rw [ext.getElem?_eq hget]
      exact ld
  | field _ | tuple _ | construct _ _ _ =>
    simp only [loadValue] at ld ⊢; exact ld

theorem NoLetHeap.mono {h₁ h₂ : Heap F} {p : SV} (ext : Heap.Extends h₁ h₂) (hnl : NoLetHeap h₁ p) :
    NoLetHeap h₂ p := by
  induction hnl with
  | bvar ld => exact .bvar (loadValue_mono_dis ext ld)
  | srt ld => exact .srt (loadValue_mono_dis ext ld)
  | lit ld => exact .lit (loadValue_mono_dis ext ld)
  | const ld hca =>
    obtain ⟨v, hv⟩ := hca
    exact .const (loadValue_mono_dis ext ld) ⟨v, loadValue_mono_dis ext hv⟩
  | app ld _ _ ihf iha => exact .app (loadValue_mono_dis ext ld) ihf iha
  | lam ld _ _ iht ihb => exact .lam (loadValue_mono_dis ext ld) iht ihb
  | forallE ld _ _ iht ihb => exact .forallE (loadValue_mono_dis ext ld) iht ihb
  | proj ld _ ihx => exact .proj (loadValue_mono_dis ext ld) ihx

private theorem repAddressRef_down {h₁ h₂ : Heap F} {a : Bytes.Address} {ca v : SV}
    (ext : Heap.Extends h₁ h₂) (hld : loadValue h₁ ca = .ok v)
    (href : Bytes.RepAddressRef addrTy h₂ a ca) :
    Bytes.RepAddressRef addrTy h₁ a ca := by
  obtain ⟨addr, val, rfl, hget₂, hrep⟩ := href
  simp only [loadValue] at hld
  cases hget₁ : h₁[addr]? with
  | none => rw [hget₁] at hld; cases hld
  | some val₁ =>
    rw [hget₁] at hld
    have hget₂' := ext.getElem?_eq hget₁
    rw [hget₂'] at hget₂
    injection hget₂ with hval
    subst hval
    exact ⟨addr, val₁, rfl, hget₁, hrep⟩

private theorem tm_const_of_load_dis {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p ap lsp : SV}
    (hE : Core.Tm κ d Γ h k E p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Const" [ap, lsp])) :
    ∃ a us ls, E = .const (κ (ixAddr a)) us ∧
      Bytes.RepAddressRef addrTy h a ap ∧
      KernelLevels.RepKLevelList h ls lsp ∧
      Core.LvEqList us ls := by
  cases hE with
  | const cell ra rls hus =>
    rw [Core.loadValue_enum_cell cell] at ld
    injection ld with hval
    injection hval with _ _ hargs
    injection hargs with ha hargs
    injection hargs with hl _
    subst ha hl
    exact ⟨_, _, _, rfl, ra, rls, hus⟩
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | app cell _ _
  | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
  | litStr cell _ _ | proj cell _ _ =>
    rw [Core.loadValue_enum_cell cell] at ld; simp at ld

private theorem tm_proj_of_load_dis {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p ap iv ep : SV}
    (hE : Core.Tm κ d Γ h k E p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Proj" [ap, iv, ep])) :
    ∃ c i Es, E = .proj c i Es ∧ Core.Tm κ d Γ h k Es ep := by
  cases hE with
  | proj cell _ re =>
    rw [Core.loadValue_enum_cell cell] at ld
    injection ld with hval
    injection hval with _ _ hargs
    injection hargs with _ hargs
    injection hargs with _ hargs
    injection hargs with he _
    subst he
    exact ⟨_, _, _, rfl, re⟩
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | litNat cell _ _ | litStr cell _ _ =>
    rw [Core.loadValue_enum_cell cell] at ld; simp at ld

private theorem noLetHeap_const_inv {h : Heap F} {p ca us : SV}
    (hnl : NoLetHeap h p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Const" [ca, us])) :
    ∃ v, loadValue h ca = .ok v := by
  cases hnl with
  | const ld' hca =>
    rw [ld'] at ld
    simp only [Except.ok.injEq, Aiur.Value.construct.injEq, List.cons.injEq] at ld
    obtain ⟨-, -, rfl, -, -⟩ := ld
    exact hca
  | bvar ld' | srt ld' | lit ld' | app ld' _ _ | lam ld' _ _ | forallE ld' _ _ | proj ld' _ =>
    rw [ld'] at ld; simp at ld

private theorem noLetHeap_not_let {h : Heap F} {p t v b : SV}
    (hnl : NoLetHeap h p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Let" [t, v, b])) : False := by
  cases hnl with
  | bvar ld' | srt ld' | lit ld' | const ld' | app ld' _ _ | lam ld' _ _
  | forallE ld' _ _ | proj ld' _ =>
    rw [ld'] at ld; simp at ld

private theorem noLetHeap_app_inv {h : Heap F} {p pf pa : SV}
    (hnl : NoLetHeap h p)
    (ld : loadValue h p = .ok (.construct kexprEnum "App" [pf, pa])) :
    NoLetHeap h pf ∧ NoLetHeap h pa := by
  cases hnl with
  | app ld' hf ha =>
    rw [ld'] at ld
    simp only [Except.ok.injEq, Aiur.Value.construct.injEq, List.cons.injEq] at ld
    obtain ⟨-, -, rfl, rfl, -⟩ := ld
    exact ⟨hf, ha⟩
  | bvar ld' | srt ld' | lit ld' | const ld' | lam ld' _ _ | forallE ld' _ _ | proj ld' _ =>
    rw [ld'] at ld; simp at ld

private theorem noLetHeap_lam_inv {h : Heap F} {p pt pb bi : SV}
    (hnl : NoLetHeap h p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Lam" [pt, pb, bi])) :
    NoLetHeap h pt ∧ NoLetHeap h pb := by
  cases hnl with
  | lam ld' ht hb =>
    rw [ld'] at ld
    simp only [Except.ok.injEq, Aiur.Value.construct.injEq, List.cons.injEq] at ld
    obtain ⟨-, -, rfl, rfl, -⟩ := ld
    exact ⟨ht, hb⟩
  | bvar ld' | srt ld' | lit ld' | const ld' | app ld' _ _ | forallE ld' _ _ | proj ld' _ =>
    rw [ld'] at ld; simp at ld

private theorem noLetHeap_forall_inv {h : Heap F} {p pt pb bi : SV}
    (hnl : NoLetHeap h p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Forall" [pt, pb, bi])) :
    NoLetHeap h pt ∧ NoLetHeap h pb := by
  cases hnl with
  | forallE ld' ht hb =>
    rw [ld'] at ld
    simp only [Except.ok.injEq, Aiur.Value.construct.injEq, List.cons.injEq] at ld
    obtain ⟨-, -, rfl, rfl, -⟩ := ld
    exact ⟨ht, hb⟩
  | bvar ld' | srt ld' | lit ld' | const ld' | app ld' _ _ | lam ld' _ _ | proj ld' _ =>
    rw [ld'] at ld; simp at ld

private theorem noLetHeap_proj_inv {h : Heap F} {p s idx x : SV}
    (hnl : NoLetHeap h p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Proj" [s, idx, x])) :
    NoLetHeap h x := by
  cases hnl with
  | proj ld' hx =>
    rw [ld'] at ld
    simp only [Except.ok.injEq, Aiur.Value.construct.injEq, List.cons.injEq] at ld
    obtain ⟨-, -, -, -, rfl, -⟩ := ld
    exact hx
  | bvar ld' | srt ld' | lit ld' | const ld' | app ld' _ _ | lam ld' _ _ | forallE ld' _ _ =>
    rw [ld'] at ld; simp at ld

private theorem expr_mentions_block_one_of_noLet_go {cS : Core.ScopedCtx}
    {names : List (Key .anon)} {calls : List (Call F)} {blocks : SV} {hStart : Heap F}
    (hcaddrIsMem : ∀ {a : Bytes.Address} {ca v : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ v h₁ →
      v ≠ .field 0 →
      names.contains (cS.κ (ixAddr a)) = true)
    {d k : Nat} {Γ : Nat → KExpr} {E : KExpr} {pe v : SV} {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hext : Heap.Extends hStart h)
    (hnl : NoLetHeap h pe)
    (hE : Core.Tm cS.κ d Γ h' k E pe)
    (ev : ObsFn W "KernelCheck::expr_mentions_block" [pe, blocks] h v h' cs)
    (hne : v ≠ .field 0) :
    exprMentionsAny names E = true := by
  have ext := ev.heap_extends
  match Obs.«KernelCheck::expr_mentions_block».obs ev with
  | .BVar (he26 := hr) .. | .Srt (he42 := hr) .. | .Lit (he486 := hr) .. =>
    exact absurd hr hne
  | .Const (ld12 := ld) (ev68 := ev_peer) (hc85 := hc) .. =>
    obtain ⟨a, _, _, rfl, ha', _, _⟩ := tm_const_of_load_dis hE (loadValue_mono_dis ext ld)
    obtain ⟨vca, hvca⟩ := noLetHeap_const_inv hnl ld
    have ha := repAddressRef_down ev_peer.heap_extends hvca ha'
    exact hcaddrIsMem hext ha
      ⟨_, ev_peer, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩ hne
  | .App_n1 (cs115 := cs1) (ld12 := ld) (ev117 := ev1) (he139 := hmEq) (hc140 := hc) .. =>
    subst hmEq
    obtain ⟨Ef, Ea, rfl, hf, _⟩ := hE.app_of_load (loadValue_mono_dis ext ld)
    obtain ⟨hnlf, _⟩ := noLetHeap_app_inv hnl ld
    have hmf := expr_mentions_block_one_of_noLet_go hcaddrIsMem
      (fun _ hx => hsub _ (by simp [hc, hx])) hext hnlf hf ev1
      (fun h0 => one_ne_zero (Aiur.Value.field.inj h0))
    simp [exprMentionsAny, hmf]
  | .App_other (cs115 := cs1) (cs148 := cs2) (ld12 := ld) (ev117 := ev1) (ev150 := ev2)
      (hc167 := hc) .. =>
    obtain ⟨Ef, Ea, rfl, _, ha⟩ := hE.app_of_load (loadValue_mono_dis ext ld)
    obtain ⟨_, hnla⟩ := noLetHeap_app_inv hnl ld
    have hma := expr_mentions_block_one_of_noLet_go hcaddrIsMem
      (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
      (hnla.mono ev1.heap_extends) ha ev2 hne
    simp [exprMentionsAny, hma]
  | .Lam_n1 (cs203 := cs1) (ld12 := ld) (ev205 := ev1) (he227 := hmEq) (hc228 := hc) .. =>
    subst hmEq
    obtain ⟨Et, Eb, _, rfl, ht, _, _⟩ := hE.lam_of_load (loadValue_mono_dis ext ld)
    obtain ⟨hnlt, _⟩ := noLetHeap_lam_inv hnl ld
    have hmt := expr_mentions_block_one_of_noLet_go hcaddrIsMem
      (fun _ hx => hsub _ (by simp [hc, hx])) hext hnlt ht ev1
      (fun h0 => one_ne_zero (Aiur.Value.field.inj h0))
    simp [exprMentionsAny, hmt]
  | .Lam_other (cs203 := cs1) (cs236 := cs2) (ld12 := ld) (ev205 := ev1) (ev238 := ev2)
      (hc255 := hc) .. =>
    obtain ⟨Et, Eb, _, rfl, _, hb, _⟩ := hE.lam_of_load (loadValue_mono_dis ext ld)
    obtain ⟨_, hnlb⟩ := noLetHeap_lam_inv hnl ld
    have hmb := expr_mentions_block_one_of_noLet_go hcaddrIsMem
      (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
      (hnlb.mono ev1.heap_extends) hb ev2 hne
    simp [exprMentionsAny, hmb]
  | .Forall_n1 (cs291 := cs1) (ld12 := ld) (ev293 := ev1) (he315 := hmEq) (hc316 := hc) .. =>
    subst hmEq
    obtain ⟨Et, Eb, _, rfl, ht, _, _⟩ := hE.forallE_of_load (loadValue_mono_dis ext ld)
    obtain ⟨hnlt, _⟩ := noLetHeap_forall_inv hnl ld
    have hmt := expr_mentions_block_one_of_noLet_go hcaddrIsMem
      (fun _ hx => hsub _ (by simp [hc, hx])) hext hnlt ht ev1
      (fun h0 => one_ne_zero (Aiur.Value.field.inj h0))
    simp [exprMentionsAny, hmt]
  | .Forall_other (cs291 := cs1) (cs324 := cs2) (ld12 := ld) (ev293 := ev1) (ev326 := ev2)
      (hc343 := hc) .. =>
    obtain ⟨Et, Eb, _, rfl, _, hb, _⟩ := hE.forallE_of_load (loadValue_mono_dis ext ld)
    obtain ⟨_, hnlb⟩ := noLetHeap_forall_inv hnl ld
    have hmb := expr_mentions_block_one_of_noLet_go hcaddrIsMem
      (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
      (hnlb.mono ev1.heap_extends) hb ev2 hne
    simp [exprMentionsAny, hmb]
  | .Let_n1 (ld12 := ld) .. | .Let_other_n1 (ld12 := ld) .. | .Let_other_other (ld12 := ld) .. =>
    exact absurd (noLetHeap_not_let hnl ld) id
  | .Proj (cs516 := cs1) (ld12 := ld) (ev518 := ev1) (hc535 := hc) .. =>
    obtain ⟨_, _, Es, rfl, hes⟩ := tm_proj_of_load_dis hE (loadValue_mono_dis ext ld)
    have hnlx := noLetHeap_proj_inv hnl ld
    simp only [exprMentionsAny]
    exact expr_mentions_block_one_of_noLet_go hcaddrIsMem
      (fun _ hx => hsub _ (by simp [hc, hx])) hext hnlx hes ev1 hne
termination_by cs.length
decreasing_by all_goals (subst hc; simp <;> omega)

/-- Discharges `mentionsOne` unconditionally on `Let`-free heap terms (`NoLetHeap`) given
`caddrIsMem` (matching `PosAugRelHyps.mentionsOne`'s exact end-heap `Core.Tm` signature). -/
theorem expr_mentions_block_one_of_noLet {cS : Core.ScopedCtx}
    {names : List (Key .anon)} {calls : List (Call F)} {blocks pe v : SV} {d k : Nat}
    {Γ : Nat → KExpr} {E : KExpr} {hStart h h' : Heap F}
    (hcaddrIsMem : ∀ {a : Bytes.Address} {ca v₀ : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ v₀ h₁ →
      v₀ ≠ .field 0 →
      names.contains (cS.κ (ixAddr a)) = true)
    (hext : Heap.Extends hStart h)
    (hnl : NoLetHeap h pe)
    (hE : Core.Tm cS.κ d Γ h' k E pe)
    (hobs : ObservedIn calls "KernelCheck::expr_mentions_block" [pe, blocks] h v h')
    (hne : v ≠ .field 0) :
    exprMentionsAny names E = true := by
  obtain ⟨cs, ev, _, hsub⟩ := hobs
  exact expr_mentions_block_one_of_noLet_go hcaddrIsMem hsub hext hnl hE ev hne

/-- Any `Core.Tm` pointer starts a `HeapDescent` of depth `0` on `KExprNode`. -/
private theorem tm_heapDescent_zero {κ : _root_.Address → KKey} {d k : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {E : KExpr} {p : SV} (hE : Core.Tm κ d Γ h k E p) :
    RomBound.HeapDescent h (.enum kexprEnum) p 0 := by
  cases hE with
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
    exact .here cell (by simp)

/-- A `Core.SpineChain` starting at a `Core.Tm` pointer gives a `HeapDescent` of depth
`ps.length` on `KExprNode`. -/
theorem spineChain_heapDescent {κ : _root_.Address → KKey} {d k : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {e hd : SV} {ps : List SV}
    (sc : Core.SpineChain h e hd ps) :
    ∀ {E : KExpr}, Core.Tm κ d Γ h k E e →
      RomBound.HeapDescent h (.enum kexprEnum) e ps.length := by
  induction sc with
  | head _ _ =>
    intro E hE
    exact tm_heapDescent_zero hE
  | @app e f a hd ps ld rest ih =>
    intro E hE
    cases hE with
    | app cell hf _ =>
      have hsame := Core.load_cell cell ld
      obtain ⟨-, hargs⟩ := hsame
      injection hargs with hf_eq _
      subst hf_eq
      have hdesc := ih hf
      simpa [List.length_append] using
        RomBound.HeapDescent.down cell (by simp) (by simp [RomBound.cellArgs]) hdesc
    | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
    | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
    | litStr cell _ _ | proj cell _ _ =>
      exact absurd (Core.load_cell cell ld).1 (by decide)

private theorem mkAppN_snoc_dis : ∀ (As : List KExpr) (H A : KExpr),
    Expr.mkAppN H (As ++ [A]) = .app (Expr.mkAppN H As) A
  | [], _, _ => rfl
  | B :: As, H, A => mkAppN_snoc_dis As (.app H B) A

private theorem forall₂_append_dis {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

private theorem spineChain_tm_dis {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {k : Nat} {h : Heap F} {e hd : SV} {ps : List SV}
    (sc : Core.SpineChain h e hd ps) :
    ∀ {E : KExpr}, Core.Tm κ d Γ h k E e →
      ∃ H As, Core.Tm κ d Γ h k H hd ∧
        List.Forall₂ (fun A p => Core.Tm κ d Γ h k A p) As ps ∧
        E = Expr.mkAppN H As := by
  induction sc with
  | head _ _ =>
    intro E hE
    exact ⟨E, [], hE, .nil, rfl⟩
  | app ld _ ih =>
    intro E hE
    obtain ⟨Ef, Ea, rfl, hf, ha⟩ := hE.app_of_load ld
    obtain ⟨H, As, hH, hAs, rfl⟩ := ih hf
    exact ⟨H, As ++ [Ea], hH, forall₂_append_dis hAs (.cons ha .nil), (mkAppN_snoc_dis As H Ea).symm⟩

/-- **Unconditional `argsBound`** from `IxVM.Consistency.Bounded calls`: any `KernelTypes::collect_spine`
call in `calls` on a `Core.Tm` produces a spine `As` with `As.length < 2 ^ 39 < 18446744069414584321`. -/
theorem collect_spine_tm_bounded {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {k : Nat}
    {calls : List (Call F)} {wv head args : SV} {h₀ h₁ : Heap F} {E : KExpr}
    (hbd : IxVM.Consistency.Bounded calls)
    (hobs : ObservedIn calls "KernelTypes::collect_spine" [wv] h₀ (.tuple [head, args]) h₁)
    (hE : Core.Tm κ d Γ h₀ k E wv) :
    ∃ H As, Core.Tm κ d Γ h₁ k H head ∧
      RepList kexprListEnum (fun h X p => Core.Tm κ d Γ h k X p) h₁ As args ∧
      E = Expr.mkAppN H As ∧
      As.length < 18446744069414584321 := by
  obtain ⟨cs, ev, hcall, _⟩ := hobs
  obtain ⟨ps, hch, -, hrep⟩ := Core.collect_spine_chain_tup ev
  have hdesc := spineChain_heapDescent hch hE
  have hps_lt : ps.length < 2 ^ 39 :=
    RomBound.bounded_descent_lt hbd hcall (by simp) hdesc
  obtain ⟨H, As, hH, hAs, hmk⟩ :=
    spineChain_tm_dis (hch.mono ev.heap_extends) (hE.mono ev.heap_extends)
  have hlen_eq : As.length = ps.length := hAs.length_eq
  refine ⟨H, As, hH, Core.repList_of_eq_forall₂ hrep hAs, hmk, ?_⟩
  omega

/-! ## Section 4: Satisfiable `ScopedPosAugBridge` instantiation & `contKeyOk` -/

/-- Discharges `ScopedPosAugBridge.freeBridge` unconditionally from `caddrNotMem` and
`hwhnfFree_nestOcc`, without calling `whnfTransport .refl` (avoiding the determinism conflict
with non-trivial WHNF reductions). -/
theorem freeBridge_of_whnfFree {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {calls : List (Call F)} {blocks : SV} {hStart : Heap F}
    (hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
      ctx.names.contains (cS.κ (ixAddr a)) = false)
    (hwhnfFree_nestOcc : ∀ d e w, (oracleOps T).whnf cS.env d e = .ok w →
      e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false →
      w.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false)
    {d_circ dep : Nat} {Γ : Nat → KExpr} {dom : SV} {h h' : Heap F} {e_raw e_nest : KExpr}
    (hext : Heap.Extends hStart h)
    (htm : Core.Tm cS.κ d_circ Γ h 0 e_raw dom)
    (hzero : ObservedIn calls "KernelCheck::expr_mentions_block" [dom, blocks] h (.field 0) h')
    (hrel : PosRel ctx d_circ dep e_raw e_nest) :
    ∃ w, (oracleOps T).whnf cS.env dep e_nest = .ok w ∧
      w.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
  obtain ⟨w, hw⟩ := oracleOps_whnf_exists (T := T) (env := cS.env) (d := dep) (e := e_nest)
    ⟨e_nest, .refl⟩
  have hfree_raw := expr_mentions_block_zero_any hcaddrNotMem hext htm hzero
  have hfree_nest : e_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
    rw [hrel.2.2.nestOcc_eq_mentionsAny, hfree_raw]
  exact ⟨w, hw, hwhnfFree_nestOcc dep e_nest w hw hfree_nest⟩

/-- Reduced residual hypotheses for instantiating `BridgePositivity.ScopedPosAugBridge` directly
with `PosRel ctx`, after discharging `whnfGood`, `freeBridge`, `caddrNotMem`, `mentionsOne` (on
`NoLetHeap`), `memBlockPos`, `memBlockNeg`, and `argsBound` from `Core.CoreGood`,
`Core.ScopedLoadFacts`, `BlockPeerMeta`, and `RomBound`. -/
structure PosAugDischargedHyps (eqLvl : Level → Level → CheckM .anon Bool)
    (T : OracleTables) (cS : Core.ScopedCtx) (ctx : NestCtx .anon)
    (blocks : SV) (calls : List (Call F)) : Prop where
  /-- `(oracleOps T).whnf` preserves `nestOcc = false` (used by `freeBridge` with no `Red.refl`
  conflict). -/
  whnfFreeNestOcc : ∀ d e w, (oracleOps T).whnf cS.env d e = .ok w →
    e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false →
    w.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false
  /-- WHNF transport across `PosRel ctx` ONLY for observed `KernelWhnf::whnf` reducts where
  `e_raw` mentions the block (`e_nest.nestOcc = true`, avoiding any conflict with `freeBridge`). -/
  whnfTransportMentioning : ∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
    exprMentionsAny ctx.names e_raw = true →
    rulesJ.whnf cS.env d_circ e_raw w_raw →
    PosRel ctx d_circ dep e_raw e_nest →
    ∃ w_nest, (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
      PosRel ctx d_circ dep w_raw w_nest
  /-- WHNF reducts inspected by `expr_mentions_block` in `pi`/`contApp` are `Let`-free. -/
  whnfNoLet : ∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
    ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
    v₂ ≠ .field 0 →
    NoLetHeap h₂ wv
  /-- Container auxiliary-class obligations for `contAppBridge`. -/
  contKeyBridge : ∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
    ctx.names.contains n = false →
    nPc ≤ args_nest.length →
    (args_nest.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true →
    (Expr.mkAppN (.const n usE) args_nest).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true →
    ∃ (nIdx : Nat) (ctyE : Expr .anon) (ctors : List (ConstantVal .anon × Nat)),
      nestContainer ctx n = some (nPc, ctors) ∧
      nestCtorsResolved ctx.find? n = true ∧
      n ≠ quotName ∧
      (args_nest.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) = true ∧
      nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt 0) ⟨n, usE, args_nest.take nPc⟩ =
        .ok (nIdx, ctyE) ∧
      args_nest.length = nPc + nIdx ∧
      ∃ fuel₀, ContKeyOk eqLvl (oracleOps T) cS.env ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE

private theorem forall₂_all_neg_nestOcc_dis {ctx : NestCtx .anon} :
    ∀ {xs ys : List KExpr},
      List.Forall₂ (PosRelExpr ctx) xs ys →
      (∀ x ∈ xs, exprMentionsAny ctx.names x = false) →
      ys.all (fun y => !y.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true
  | [], [], .nil, _ => rfl
  | x :: xs, y :: ys, .cons hxy hrest, hall => by
    have hx : exprMentionsAny ctx.names x = false := hall x (by simp)
    have hy : y.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
      rw [hxy.nestOcc_eq_mentionsAny, hx]
    have htl := forall₂_all_neg_nestOcc_dis hrest (fun z hz => hall z (by simp [hz]))
    simp [hy, htl]

private theorem forall₂_drop_dis {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → List.Forall₂ R (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], .nil => .nil
  | n + 1, _ :: _, _ :: _, .cons _ h => forall₂_drop_dis n h

private theorem klength_tm_dis {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {k : Nat}
    {xs : List KExpr} {l r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::length<&KernelTypes::KExprNode>» [l] h r h' cs)
    (hl : RepList kexprListEnum (fun h₀ X p₀ => Core.Tm κ d Γ h₀ k X p₀) h xs l) :
    r = .field (xs.length : F) ∧ h' = h := by
  have ev' : ObsFn W (Instance.mk "Lists::length" [(.ptr (.named "KernelTypes::KExprNode" []))]).symbol
      [l] h r h' cs := by
    rw [Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol]; exact ev
  have hl' : RepList (Instance.mk "Lists::Node" [(.ptr (.named "KernelTypes::KExprNode" []))]).symbol
      (fun h₀ X p₀ => Core.Tm κ d Γ h₀ k X p₀) h xs l := by
    rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hl
  exact Lib.Lists.length_spec ev' hl'

private theorem kdrop_tm_dis {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {k : Nat}
    {xs : List KExpr} {l r : SV} {cnt : Nat} {h h' : Heap F} {cs : List (Call F)}
    (hcnt : cnt < 18446744069414584321)
    (ev : ObsFn W Obs.Names.«Lists::drop<&KernelTypes::KExprNode>» [l, .field (cnt : F)] h r h' cs)
    (hl : RepList kexprListEnum (fun h₀ X p₀ => Core.Tm κ d Γ h₀ k X p₀) h xs l) :
    cnt ≤ xs.length ∧
      RepList kexprListEnum (fun h₀ X p₀ => Core.Tm κ d Γ h₀ k X p₀) h (xs.drop cnt) r ∧
      h' = h := by
  have hval : ZMod.val (cnt : F) = cnt := ZMod.val_natCast_of_lt hcnt
  have hres := Lib.Lists.drop_spec (t := .ptr (.named "KernelTypes::KExprNode" []))
    (R := fun h₀ X p₀ => Core.Tm κ d Γ h₀ k X p₀) cnt hval
    (by rw [Obs.Names.«Lists::drop<&KernelTypes::KExprNode>».symbol]; exact ev)
    (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hl)
  rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol, hval] at hres
  exact hres

private theorem mkAppN_fvar_ne_forallE_dis (i : Nat) (ty : KExpr) (args : List KExpr)
    (a b : KExpr) (bm : BinderMeta) :
    Expr.mkAppN (.fvar i ty) args ≠ .forallE a b bm := by
  cases args using List.reverseRecOn with
  | nil => simp [Expr.mkAppN]
  | append_singleton xs x =>
    rw [mkAppN_snoc_dis]
    intro h; cases h

private theorem mkAppN_const_ne_forallE_dis (c : KKey) (us : List Level) (ps : List KExpr)
    (a b : KExpr) (bm : BinderMeta) :
    Expr.mkAppN (.const c us) ps ≠ .forallE a b bm := by
  cases ps using List.reverseRecOn with
  | nil => simp [Expr.mkAppN]
  | append_singleton xs x =>
    rw [mkAppN_snoc_dis]
    intro h; cases h

/-- Direct, satisfiable instantiation of `BridgePositivity.ScopedPosAugBridge` with `PosRel ctx`,
discharging `whnfGood`, `freeBridge`, `caddrNotMem`, `mentionsOne`, `memBlockPos`, `memBlockNeg`,
and `argsBound` from `Core.CoreGood`, `Core.ScopedLoadFacts`, `BlockPeerMeta`, and `RomBound`. -/
theorem scopedPosAugBridge_discharged {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx} [cS.TableKeyed]
    {ctx : NestCtx .anon} {b : Bytes.Address} {rc blocks : SV} {hStart : Heap F} {calls : List (Call F)}
    (hwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hnd : ctx.names.Nodup)
    (hparamsLen : ctx.params.length = ctx.nP)
    (hbas : ∀ h, Heap.Extends hStart h → RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b] blocks)
    (hwhnfRed_pres_free : ∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
      rulesJ.whnf cS.env d_circ e_raw w_raw →
      exprMentionsAny ctx.names e_raw = false →
      PosRel ctx d_circ dep e_raw e_nest →
      ∃ w_nest, (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
        PosRel ctx d_circ dep w_raw w_nest)
    (hh : PosAugDischargedHyps eqLvl T cS ctx blocks calls) :
    ScopedPosAugBridge eqLvl T cS ctx [] [] calls rc blocks hStart (PosRel ctx) := by
  have hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
      ctx.names.contains (cS.κ (ixAddr a)) = false :=
    caddrNotMem_of_scoped hwf hlf hmeta hgood hbas
  have hcaddrIsMem : ∀ {a : Bytes.Address} {ca v : SV} {h₀ h₁ : Heap F},
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ v h₁ →
      v ≠ .field 0 →
      ctx.names.contains (cS.κ (ixAddr a)) = true :=
    caddrIsMem_of_scoped hwf hlf hmeta hgood hbas
  have hmemPos := @memBlockPos_of_scoped cS _ ctx b blocks hStart calls hlf hmeta hgood hbas
  have hmemNeg := @memBlockNeg_of_scoped cS _ ctx b blocks hStart calls hwf hlf hmeta hgood hbas
  have hwhnfTr : ∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
      rulesJ.whnf cS.env d_circ e_raw w_raw →
      PosRel ctx d_circ dep e_raw e_nest →
      ∃ w_nest, (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
        PosRel ctx d_circ dep w_raw w_nest := by
    intro d_circ dep e_raw w_raw e_nest hred hrel
    cases hm : exprMentionsAny ctx.names e_raw with
    | true => exact hh.whnfTransportMentioning hm hred hrel
    | false => exact hwhnfRed_pres_free hred hm hrel
  refine
    { whnfGood := whnfGood_of_coreGood_sub hgood
      freeBridge := fun hext htm hzero hrel =>
        freeBridge_of_whnfFree hcaddrNotMem hh.whnfFreeNestOcc hext htm hzero hrel
      whnfFreeBridge := by
        intro d_circ dep Γ wv h₂ h' e_raw w_raw e_nest hext hred hw_tm hw_zero hrel
        obtain ⟨w_nest, hwhnf, _, _, hre⟩ := hwhnfTr hred hrel
        have hfree_raw := expr_mentions_block_zero_any hcaddrNotMem hext hw_tm hw_zero
        exact ⟨w_nest, hwhnf, by simp only [List.length_nil]; rw [hre.nestOcc_eq_mentionsAny, hfree_raw]⟩
      piBridge := by
        intro d_circ dep Γ wv v₂ idom ibody bi h₂ h₃ h₄ e_raw a_raw b_raw e_nest ℓ
          hext hred hw hne₂ hload ha_tm hb_tm hidom hrel
        obtain ⟨w_nest, hwhnf, hnp, hdep, hre⟩ := hwhnfTr hred hrel
        obtain ⟨a_nest, b_nest, bm, rfl, ha_rel, hb_rel⟩ := hre.inv_forallE_left
        have ha_free_raw := expr_mentions_block_zero_any hcaddrNotMem (hext.trans hw.heap_extends) ha_tm hidom
        have ha_free_nest : a_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
          rw [ha_rel.nestOcc_eq_mentionsAny, ha_free_raw]
        have hnl := hh.whnfNoLet hw hne₂
        have hocc_raw : exprMentionsAny ctx.names (.forallE a_raw b_raw (bmeta ℓ)) = true := by
          obtain ⟨cs, ev, _, hsub⟩ := hw
          have e23 := ev.heap_extends
          match Obs.«KernelCheck::expr_mentions_block».obs ev with
          | .BVar (ld12 := ld) .. | .Srt (ld12 := ld) .. | .Lit (ld12 := ld) ..
          | .Const (ld12 := ld) .. | .App_n1 (ld12 := ld) .. | .App_other (ld12 := ld) ..
          | .Lam_n1 (ld12 := ld) .. | .Lam_other (ld12 := ld) ..
          | .Let_n1 (ld12 := ld) .. | .Let_other_n1 (ld12 := ld) .. | .Let_other_other (ld12 := ld) ..
          | .Proj (ld12 := ld) .. =>
            have ld' := loadValue_mono_dis e23 ld
            rw [ld'] at hload; simp at hload
          | .Forall_n1 (ld12 := ld) (ev293 := ev1) (he315 := hmEq) (hc316 := hc) .. =>
            subst hmEq
            have ld' := loadValue_mono_dis e23 ld
            rw [ld'] at hload
            injection hload with hval
            injection hval with _ _ hargs
            injection hargs with hdomEq _
            subst hdomEq
            obtain ⟨hnla, _⟩ := noLetHeap_forall_inv hnl ld
            have ha1 := expr_mentions_block_one_of_noLet hcaddrIsMem hext hnla ha_tm
              ⟨_, ev1, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
              (fun h0 => one_ne_zero (Aiur.Value.field.inj h0))
            simp [exprMentionsAny, ha1]
          | .Forall_other (ld12 := ld) (ev293 := ev1) (ev326 := ev2) (hc343 := hc) .. =>
            have ld' := loadValue_mono_dis e23 ld
            rw [ld'] at hload
            injection hload with hval
            injection hval with _ _ hargs
            injection hargs with hdomEq hargs
            injection hargs with hbodyEq _
            subst hdomEq hbodyEq
            obtain ⟨_, hnlb⟩ := noLetHeap_forall_inv hnl ld
            have hb1 := expr_mentions_block_one_of_noLet hcaddrIsMem (hext.trans ev1.heap_extends)
              (hnlb.mono ev1.heap_extends) hb_tm
              ⟨_, ev2, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩ hne₂
            simp [exprMentionsAny, hb1]
        have hocc_nest : (Expr.forallE a_nest b_nest bm).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true := by
          rw [hre.nestOcc_eq_mentionsAny, hocc_raw]
        have hrel_step := (PosRel.hrelForall ⟨hnp, hdep, hre⟩).2
        exact ⟨a_nest, b_nest, bm, hwhnf, by simpa using hocc_nest, by simpa using ha_free_nest, hrel_step⟩
      memberAppBridge := by
        intro d_circ dep Γ types wv v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx
          tlen r h₂ h₃ h₄ h₅ h₆ h₇ h' e_raw w_raw e_nest
          hext hred hw_tm hw hne₂ hloadW hnotPiV hspine hloadH hci hloadCi hmem hlen hvalid hrel
        obtain ⟨w_nest, hwhnf, _, _, hre⟩ := hwhnfTr hred hrel
        have e23 := hw.heap_extends
        obtain ⟨H, args_raw, hH_tm, hargs_rep, rfl, hargs_lt⟩ :=
          collect_spine_tm_bounded hgood.bounded hspine (hw_tm.mono e23)
        obtain ⟨a, us_raw, _, rfl, ha_ref, _, _⟩ := tm_const_of_load_dis hH_tm hloadH
        have hext4 : Heap.Extends hStart h₄ := hext.trans (e23.trans hspine.heap_extends)
        obtain ⟨m, nIdx, hm, hname, harity, hsum_lt, hgetCi⟩ :=
          hmemPos hext4 ha_ref hci hloadCi hmem
        obtain ⟨hge, ty, idx_args_nest, rfl, hfor_idx⟩ :=
          hre.inv_mkAppN_const_member hnd hm hname args_raw
        have e47 := hci.heap_extends.trans (hmem.heap_extends.trans hlen.heap_extends)
        have ha_ref7 := Bytes.repAddressRef_heapMono₂ addrTy e47 ha_ref
        have hargs_rep7 := hargs_rep.mono (fun _ _ _ _ ext r => r.mono ext) e47
        obtain ⟨hlenEq, hdropFree⟩ :=
          check_valid_ind_app_arity_and_idxFree hcaddrNotMem hgetCi (hext4.trans e47) ha_ref7 hargs_rep7
            hargs_lt hsum_lt hvalid
        have hhole : nestHoleAt ctx [] (ctx.nP + m) =
            some ⟨⟨ctx.names[m]'hm, ctx.lps.map .param, ctx.params⟩, ctx.nP⟩ := by
          simp [nestHoleAt, NestCtx.rootHoles, hm]
        have hocc : (Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest).nestOcc
            ctx.names ctx.nP (ctx.hiAt 0) = true := by
          rw [hre.nestOcc_eq_mentionsAny, exprMentionsAny_mkAppN, ← hname]
          simp [exprMentionsAny, List.getElem_mem hm]
        have hfn : (Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest).getAppFn =
            .fvar (ctx.nP + m) ty := by
          rw [Expr.getAppFn_mkAppN]; rfl
        have hargsNest : (Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest).getAppArgs =
            idx_args_nest := by
          rw [Expr.getAppArgs_mkAppN]; rfl
        have hidxFree : idx_args_nest.all
            (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true :=
          forall₂_all_neg_nestOcc_dis hfor_idx hdropFree
        have hlenIdx : idx_args_nest.length + ctx.params.length =
            nestArity ctx (ctx.names[m]'hm) := by
          have hlenDrop : idx_args_nest.length = (args_raw.drop ctx.nP).length :=
            hfor_idx.length_eq.symm
          rw [hlenDrop, List.length_drop, hparamsLen, hname, ← harity]
          omega
        refine ⟨ctx.nP + m, Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest, ty,
          ⟨⟨ctx.names[m]'hm, ctx.lps.map .param, ctx.params⟩, ctx.nP⟩,
          hwhnf, hocc, mkAppN_fvar_ne_forallE_dis _ _ _, hfn, hhole, ?_, ?_⟩
        · rw [hargsNest]; exact hidxFree
        · rw [hargsNest]; exact hlenIdx
      contAppBridge := by
        intro d_circ dep Γ wv v₂ wn head args caddr us ptr cnl cty cnp cni cnc cuns cblk cidx vmem
          alen dropped h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h' e_raw w_raw e_nest
          hext hred hw_tm hw hne₂ hloadW hnotPiV hspine hloadH hci hloadCi hnotMem hvmem
          halen hge hdrop hidxFreeV hrel
        obtain ⟨w_nest, hwhnf, _, _, hre⟩ := hwhnfTr hred hrel
        have e23 := hw.heap_extends
        obtain ⟨H, args_raw, hH_tm, hargs_rep, rfl, hargs_lt⟩ :=
          collect_spine_tm_bounded hgood.bounded hspine (hw_tm.mono e23)
        obtain ⟨a, us_raw, _, rfl, ha_ref, _, _⟩ := tm_const_of_load_dis hH_tm hloadH
        have hext4 : Heap.Extends hStart h₄ := hext.trans (e23.trans hspine.heap_extends)
        obtain ⟨hnotMemKey, nPc, hcnp, hnPc_lt⟩ := hmemNeg hext4 ha_ref hci hloadCi hnotMem hvmem
        subst hcnp
        obtain ⟨args_nest, rfl, hfor_args⟩ :=
          hre.inv_mkAppN_const_nonMember hnotMemKey args_raw
        have e46 := hci.heap_extends.trans hnotMem.heap_extends
        have hargs_rep6 := hargs_rep.mono (fun _ _ _ _ ext r => r.mono ext) e46
        obtain ⟨csLen, evLen, _, _⟩ := halen
        obtain ⟨hvalLen, hm67⟩ := klength_tm_dis evLen hargs_rep6
        subst hm67
        rw [hvalLen] at hge
        obtain ⟨csGe, evGe, _, _⟩ := hge
        obtain ⟨_, _, hltSpec, _, _⟩ := Lib.less_than_fields_field evGe
        have hnPc_le_raw : nPc ≤ args_raw.length := by
          have h1 : ZMod.val (args_raw.length : F) = args_raw.length :=
            ZMod.val_natCast_of_lt hargs_lt
          have h2 : ZMod.val (nPc : F) = nPc :=
            ZMod.val_natCast_of_lt hnPc_lt
          have hneLt : ¬ (ZMod.val (args_raw.length : F) < ZMod.val (nPc : F)) := by
            intro hlt
            have h10 := hltSpec.2 hlt
            cases h10
          omega
        have hnPc_le : nPc ≤ args_nest.length := by
          rw [← hfor_args.length_eq]; exact hnPc_le_raw
        have hargs_rep8 := hargs_rep6.mono (fun _ _ _ _ ext r => r.mono ext) evGe.heap_extends
        obtain ⟨csDrop, evDrop, _, _⟩ := hdrop
        obtain ⟨_, hdropRep, hm89⟩ := kdrop_tm_dis hnPc_lt evDrop hargs_rep8
        subst hm89
        have hext8 := hext4.trans (e46.trans evGe.heap_extends)
        have hdropFreeRaw := list_any_mentions_block_zero_any hcaddrNotMem hext8 hdropRep hidxFreeV
        have hdropFreeNest : (args_nest.drop nPc).all
            (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true :=
          forall₂_all_neg_nestOcc_dis (forall₂_drop_dis nPc hfor_args) hdropFreeRaw
        have hocc_raw : exprMentionsAny ctx.names (Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_raw) = true :=
          expr_mentions_block_one_of_noLet hcaddrIsMem hext (hh.whnfNoLet hw hne₂) (hw_tm.mono e23) hw hne₂
        have hocc_nest : (Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest).nestOcc
            ctx.names ctx.nP (ctx.hiAt 0) = true := by
          rw [hre.nestOcc_eq_mentionsAny, hocc_raw]
        obtain ⟨nIdx, ctyE, ctors, hcont, hres, hquot, hparamScope, hinst, hfull, hkey⟩ :=
          hh.contKeyBridge hnotMemKey hnPc_le hdropFreeNest hocc_nest
        have hfn : (Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest).getAppFn =
            .const (cS.κ (ixAddr a)) us_raw := by
          rw [Expr.getAppFn_mkAppN]; rfl
        have hga : (Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest).getAppArgs =
            args_nest := by
          rw [Expr.getAppArgs_mkAppN]; rfl
        refine ⟨nPc, nIdx, Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest, ctyE,
          cS.κ (ixAddr a), us_raw, ctors, hwhnf, hocc_nest, mkAppN_const_ne_forallE_dis _ _ _, hfn,
          hnotMemKey, hcont, hres, ?_, ?_, hquot, ?_, ?_, ?_, ?_⟩
        · rw [hga]; exact hnPc_le
        · rw [hga]; exact hdropFreeNest
        · rw [hga]; exact hparamScope
        · rw [hga]; exact hinst
        · rw [hga]; exact hfull
        · rw [hga]; exact hkey }

/-! ## Section 5: Unconditional `blockNestCtx` from `BlockIndsRunJ` -/

theorem stripPis_prefix :
    ∀ {m n : Nat} {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      e.stripPis (m + n) = some (bs, body) →
      ∃ bs₁ body₁, e.stripPis m = some (bs₁, body₁)
  | 0, _, e, _, _, _ => ⟨[], e, rfl⟩
  | m + 1, n, .forallE dom b bm, _, _, h => by
    rw [Nat.succ_add] at h
    simp only [Expr.stripPis] at h
    cases hs : b.stripPis (m + n) with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨bs₁, body₁, ih⟩ := stripPis_prefix hs
      exact ⟨(dom, bm) :: bs₁, body₁, by simp [Expr.stripPis, ih]⟩
  | _ + 1, _, .bvar _, _, _, h => by rw [Nat.succ_add] at h; simp [Expr.stripPis] at h
  | _ + 1, _, .fvar _ _, _, _, h => by rw [Nat.succ_add] at h; simp [Expr.stripPis] at h
  | _ + 1, _, .sort _, _, _, h => by rw [Nat.succ_add] at h; simp [Expr.stripPis] at h
  | _ + 1, _, .const _ _, _, _, h => by rw [Nat.succ_add] at h; simp [Expr.stripPis] at h
  | _ + 1, _, .app _ _, _, _, h => by rw [Nat.succ_add] at h; simp [Expr.stripPis] at h
  | _ + 1, _, .lam _ _ _, _, _, h => by rw [Nat.succ_add] at h; simp [Expr.stripPis] at h
  | _ + 1, _, .letE _ _ _ _, _, _, h => by rw [Nat.succ_add] at h; simp [Expr.stripPis] at h
  | _ + 1, _, .lit _, _, _, h => by rw [Nat.succ_add] at h; simp [Expr.stripPis] at h
  | _ + 1, _, .proj _ _ _, _, _, h => by rw [Nat.succ_add] at h; simp [Expr.stripPis] at h

/-- **Unconditional `blockNestCtx` discharge** from `BlockIndsRunJ` and `p₀.memberNames.Nodup`. -/
theorem blockNestCtx_of_blockIndsRunJ
    {env env₁ : Env .anon} {p₀ : BlockParts .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {p₁ : BlockShape .anon}
    (hInd : BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁)
    (hnd : p₀.memberNames.Nodup) :
    ∃ (cvTa0 : ConstantVal .anon) (pq : List (Expr .anon) × Expr .anon)
      (holes : List (Expr .anon)),
      cvTas.head? = some cvTa0 ∧
      openPisAtFvars p₁.nP cvTa0.type 0 = some pq ∧
      pq.1.length = p₁.nP ∧
      blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas env₁.find? =
        .ok ((p₀.complete p₁).toBlockShape.nestCtx pq.1 env₁.find?, holes) ∧
      nestHoles ((p₀.complete p₁).toBlockShape.nestCtx pq.1 env₁.find?) = some holes ∧
      holes.length = p₁.memberNames.length ∧
      ((p₀.complete p₁).toBlockShape.nestCtx pq.1 env₁.find?).names.Nodup ∧
      ((p₀.complete p₁).toBlockShape.nestCtx pq.1 env₁.find?).params.length =
        ((p₀.complete p₁).toBlockShape.nestCtx pq.1 env₁.find?).nP := by
  obtain ⟨henv₁, -, hnT, -⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hlenCv, hmem₁, hnP₁, _, hform⟩ := front_blockIndsRunJ_formers hInd
  have hcomplete_shape : (p₀.complete p₁).toBlockShape = p₁ := by
    cases p₀; cases p₁; simp_all [BlockParts.complete]
  have hmem_nonempty : 0 < p₀.members.length := by
    obtain ⟨ms0, rest, _, _, _, hm, _⟩ := hInd
    rw [hm]; simp
  obtain ⟨ms0, hms0⟩ : ∃ ms0, p₀.members[0]? = some ms0 :=
    ⟨p₀.members[0]'hmem_nonempty, List.getElem?_eq_getElem hmem_nonempty⟩
  obtain ⟨cvT0, cvTa0, s0, hcv0, _, _, _, _, bs0_full, hstrip0_full⟩ := hform 0 ms0 hms0
  have hhead : cvTas.head? = some cvTa0 := by
    cases cvTas with
    | nil => simp at hcv0
    | cons a as => simpa using hcv0
  obtain ⟨bs0, body0, hstrip0⟩ := stripPis_prefix hstrip0_full
  have hnd_cv : (cvTas.map (·.name)).Nodup := by
    rw [hnT]; exact hnd
  have hmem_all : ∀ mm < p₁.memberNames.length,
      ∃ cv caps bs body,
        env₁.find? (p₁.memberNames.getD mm default) = some (.indInfo cv caps) ∧
        cv.type.stripPis p₁.nP = some (bs, body) := by
    intro mm hmm
    have hmm0 : mm < p₀.members.length := by
      simpa [BlockShape.memberNames, hmem₁] using hmm
    obtain ⟨_, cvTa, _, hcvj, _, _, _, _, bs_full, hstrip_full⟩ :=
      hform mm (p₀.members[mm]'hmm0) (List.getElem?_eq_getElem hmm0)
    have hcv_mem : cvTa ∈ cvTas := List.mem_of_getElem? hcvj
    have hgetD : p₁.memberNames.getD mm default = cvTa.name := by
      have hmap_at : (cvTas.map (·.name))[mm]? = (p₀.members.map (·.cvT.name))[mm]? :=
        congrArg (fun l => l[mm]?) hnT
      rw [List.getElem?_map, hcvj, Option.map_some] at hmap_at
      have hp1 : p₁.memberNames[mm]? = some cvTa.name := by
        simpa [BlockShape.memberNames, hmem₁] using hmap_at.symm
      simp [List.getD, hp1]
    obtain ⟨caps, hfind⟩ := front_consBlockInds_find?_mem (p₁ := p₁) (isRec := isRec) (i := 0)
      (env := env) hnd_cv hcv_mem
    obtain ⟨bs, body, hstrip⟩ := stripPis_prefix hstrip_full
    refine ⟨cvTa, caps, bs, body, ?_, hnP₁ ▸ hstrip⟩
    rw [hgetD, henv₁]
    exact hfind
  obtain ⟨pq, holes, hopen, hpqLen, hctx, hholes, hholesLen⟩ :=
    extract_blockNestCtx_ok hhead (hnP₁ ▸ hstrip0) hmem_all
  rw [hcomplete_shape]
  have hnd₁ : p₁.memberNames.Nodup := by
    simpa [BlockShape.memberNames, hmem₁] using hnd
  exact ⟨cvTa0, pq, holes, hhead, hopen, hpqLen, hctx, hholes, hholesLen, hnd₁, hpqLen⟩

/-! ## Section 6: `classRead`, `hlen`, `hpref`, `hsuff` from motive-first recursor layout -/

theorem classOfMotiveVar_range {nP nMot c : Nat} (hc : c < nMot) :
    classOfMotiveVar nP (List.range nMot) (nP + c) = some c := by
  unfold classOfMotiveVar
  have hle : nP ≤ nP + c := Nat.le_add_right nP c
  rw [ite_eq_left hle, Nat.add_sub_cancel_left]
  rw [List.findIdx?_eq_some_iff_findIdx_eq]
  refine ⟨by simp [hc], ?_⟩
  rw [List.findIdx_eq (by simp [hc])]
  refine ⟨by simp, fun j hj => by
    simp only [List.getElem_range, beq_eq_false_iff_ne, ne_eq]
    omega⟩

/-- A minor-premise domain whose telescope opens to a conclusion headed by motive variable
`fvar (nP + c)` with last argument headed by constructor `.const C _`. -/
theorem classReadMinor_of_shape {nP : Nat} {motPos : List Nat} {d : Nat} {dom : Expr .anon}
    {fvs : List (Expr .anon)} {concl lastArg : Expr .anon} {p c : Nat} {tyP : Expr .anon}
    {C : Key .anon} {us : List Level}
    (hopen : openPisAtFvars dom.piBinders.1.length dom d = some (fvs, concl))
    (hfn : concl.getAppFn = .fvar p tyP)
    (hmot : classOfMotiveVar nP motPos p = some c)
    (hlast : concl.getAppArgs.getLast? = some lastArg)
    (hctor : lastArg.getAppFn = .const C us) :
    ∃ ihs, classReadMinor nP motPos d dom = some (.minor c C ihs) := by
  unfold classReadMinor
  simp only [hopen, hfn, hmot, hlast, hctor, bind, Option.bind, pure]
  exact ⟨_, rfl⟩

/-- Motive-slot specification for `classReadSlots`. -/
def MotiveSlotAt (nPc : Key .anon → Nat) (dom : Expr .anon) (k : ClassKey .anon) : Prop :=
  (∃ u, dom.piResult = .sort u) ∧
  ∃ (mdom : Expr .anon) (bm : BinderMeta),
    dom.piBinders.1.getLast? = some (mdom, bm) ∧
    mdom.getAppFn = .const k.ind k.lvls ∧
    mdom.getAppArgs.take (nPc k.ind) = k.ds

/-- Minor-slot specification for `classReadSlots`. -/
def MinorSlotAt (nP : Nat) (motPos : List Nat) (d : Nat) (dom : Expr .anon) : Prop :=
  (∀ u, dom.piResult ≠ .sort u) ∧
  ∃ s, classReadMinor nP motPos d dom = some s

private theorem classReadSlots_minors {nPc : Key .anon → Nat} {nP : Nat} {motPos : List Nat} :
    ∀ (nMin d : Nat) (body : Expr .anon),
      (∀ i < nMin, ∀ cur,
        (∃ fvs, openPisAtFvars i body d = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧ MinorSlotAt nP motPos (d + i) dom) →
      ∃ slots, classReadSlots nPc nP nMin motPos d body = some slots ∧
        slots.length = nMin ∧
        (∀ s ∈ slots, match s with | .motive _ => False | .minor _ _ _ => True)
  | 0, _, _, _ => ⟨[], rfl, rfl, fun _ hs => nomatch hs⟩
  | nMin + 1, d, body, hall => by
    obtain ⟨dom, rest, bm, rfl, hnotSort, s, hs⟩ :=
      hall 0 (Nat.zero_lt_succ _) body ⟨[], rfl⟩
    rw [Nat.add_zero] at hs
    have hs_minor : match s with | .motive _ => False | .minor _ _ _ => True := by
      unfold classReadMinor at hs
      dsimp only at hs
      cases h1 : openPisAtFvars dom.piBinders.1.length dom d with
      | none => rw [h1] at hs; cases hs
      | some fv_c =>
        rw [h1] at hs
        simp only [bind, Option.bind] at hs
        cases hfn : fv_c.2.getAppFn with
        | fvar p _ =>
          rw [hfn] at hs
          dsimp only at hs
          cases hm : classOfMotiveVar nP motPos p with
          | none => rw [hm] at hs; cases hs
          | some c =>
            rw [hm] at hs
            dsimp only at hs
            cases hl : fv_c.2.getAppArgs.getLast? with
            | none => rw [hl] at hs; cases hs
            | some la =>
              rw [hl] at hs
              dsimp only at hs
              cases hcf : la.getAppFn with
              | const C _ =>
                rw [hcf] at hs
                simp only [pure, Option.some.injEq] at hs
                subst hs; trivial
              | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
              | letE _ _ _ _ | lit _ | proj _ _ _ =>
                rw [hcf] at hs; cases hs
        | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ =>
          rw [hfn] at hs; cases hs
    obtain ⟨restSlots, hrest, hrestLen, hrestMin⟩ :=
      classReadSlots_minors (nPc := nPc) (nP := nP) (motPos := motPos) nMin (d + 1)
        (rest.instantiate1 (.fvar d dom)) fun i hi cur hopen => by
        obtain ⟨fvs, hopen⟩ := hopen
        have hopen' : openPisAtFvars (i + 1) (.forallE dom rest bm) d =
            some (.fvar d dom :: fvs, cur) := by
          simp [openPisAtFvars, hopen]
        have := hall (i + 1) (Nat.succ_lt_succ hi) cur ⟨_, hopen'⟩
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    refine ⟨s :: restSlots, ?_, by simp [hrestLen], ?_⟩
    · unfold classReadSlots
      simp only [bind, Option.bind]
      cases hres : dom.piResult with
      | sort u => exact absurd hres (hnotSort u)
      | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
      | lit _ | proj _ _ _ =>
        rw [hs]
        dsimp only
        cases s with
        | motive _ => exact False.elim hs_minor
        | minor _ _ _ =>
          dsimp only
          rw [hrest]
          rfl
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · cases x with
        | motive _ => exact False.elim hs_minor
        | minor _ _ _ => trivial
      · exact hrestMin x hx

private theorem classReadSlots_motives_then_minors {nPc : Key .anon → Nat} {nP : Nat} :
    ∀ (motiveKeys : List (ClassKey .anon)) (nMin k : Nat) (body : Expr .anon),
      (∀ i (hi : i < motiveKeys.length), ∀ cur,
        (∃ fvs, openPisAtFvars i body (nP + k) = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MotiveSlotAt nPc dom (motiveKeys[i]'hi)) →
      (∀ i < nMin, ∀ cur,
        (∃ fvs, openPisAtFvars (motiveKeys.length + i) body (nP + k) = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MinorSlotAt nP (List.range (k + motiveKeys.length)) (nP + k + motiveKeys.length + i) dom) →
      ∃ slots, classReadSlots nPc nP (motiveKeys.length + nMin) (List.range k) (nP + k) body =
          some slots ∧
        slots.length = motiveKeys.length + nMin ∧
        slots.take motiveKeys.length = motiveKeys.map ClassSlot.motive ∧
        (∀ s ∈ slots.drop motiveKeys.length,
          match s with | .motive _ => False | .minor _ _ _ => True)
  | [], nMin, k, body, _, hmin => by
    simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at hmin ⊢
    obtain ⟨slots, hslots, hlen, hminOnly⟩ := classReadSlots_minors nMin (nP + k) body hmin
    exact ⟨slots, hslots, hlen, rfl, hminOnly⟩
  | mk0 :: mks, nMin, k, body, hmot, hmin => by
    obtain ⟨dom, rest, bm, rfl, ⟨u, hsort⟩, mdom, mbm, hlast, hfn, hds⟩ :=
      hmot 0 (by simp) body ⟨[], rfl⟩
    have hrange_succ : List.range k ++ [nP + k - nP] = List.range (k + 1) := by
      rw [Nat.add_sub_cancel_left, List.range_succ]
    obtain ⟨restSlots, hrest, hrestLen, hrestTake, hrestDrop⟩ :=
      classReadSlots_motives_then_minors (nPc := nPc) (nP := nP) mks nMin (k + 1)
        (rest.instantiate1 (.fvar (nP + k) dom))
        (fun i hi cur hopen => by
          obtain ⟨fvs, hopen⟩ := hopen
          have hopen' : openPisAtFvars (i + 1) (.forallE dom rest bm) (nP + k) =
              some (.fvar (nP + k) dom :: fvs, cur) := by
            unfold openPisAtFvars
            dsimp only
            rw [← Nat.add_assoc] at hopen
            rw [hopen]
          exact hmot (i + 1) (by simp; omega) cur ⟨_, hopen'⟩)
        (fun i hi cur hopen => by
          obtain ⟨fvs, hopen⟩ := hopen
          have hopen' : openPisAtFvars ((mk0 :: mks).length + i) (.forallE dom rest bm) (nP + k) =
              some (.fvar (nP + k) dom :: fvs, cur) := by
            rw [List.length_cons, Nat.succ_add]
            unfold openPisAtFvars
            dsimp only
            rw [← Nat.add_assoc] at hopen
            rw [hopen]
          have h := hmin i hi cur ⟨_, hopen'⟩
          have heq1 : k + 1 + mks.length = k + (mk0 :: mks).length := by simp; omega
          have heq2 : nP + (k + 1) + mks.length + i = nP + k + (mk0 :: mks).length + i := by simp; omega
          rw [heq1, heq2]
          exact h)
    refine ⟨.motive mk0 :: restSlots, ?_, by simp [hrestLen]; omega, by simp [hrestTake], by simpa using hrestDrop⟩
    have hlen_eq : (mk0 :: mks).length + nMin = (mks.length + nMin) + 1 := by simp; omega
    rw [hlen_eq]
    unfold classReadSlots
    simp only [bind, Option.bind, hsort]
    cases hpb : dom.piBinders with
    | mk bs res =>
      rw [hpb] at hlast
      dsimp only
      rw [hlast]
      dsimp only
      rw [hfn]
      dsimp only
      rw [hds]
      simp only [List.getElem_cons_zero, pure]
      have hmk0 : (⟨mk0.ind, mk0.lvls, mk0.ds⟩ : ClassKey .anon) = mk0 := by cases mk0; rfl
      rw [hmk0, hrange_succ, Nat.add_assoc, hrest]

private theorem filter_range_motive_prefix (nMot : Nat) (slots : List (ClassSlot .anon))
    (hle : nMot ≤ slots.length)
    (htake : ∀ i (hi : i < nMot), ∃ k, slots[i]'(Nat.lt_of_lt_of_le hi hle) = .motive k)
    (hdrop : ∀ s ∈ slots.drop nMot, match s with | .motive _ => False | .minor _ _ _ => True) :
    ((List.range slots.length).filter fun s =>
      match slots[s]? with | some (.motive _) => true | _ => false) = List.range nMot := by
  have hsplit : List.range slots.length =
      List.range nMot ++ (List.range (slots.length - nMot)).map (· + nMot) := by
    have : slots.length = nMot + (slots.length - nMot) := by omega
    conv_lhs => rw [this, List.range_add]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp; omega
  rw [hsplit, List.filter_append]
  have h1 : (List.range nMot).filter (fun s =>
      match slots[s]? with | some (.motive _) => true | _ => false) = List.range nMot := by
    rw [List.filter_eq_self]
    intro s hs
    have hslt : s < nMot := List.mem_range.mp hs
    obtain ⟨k, hk⟩ := htake s hslt
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hslt hle), hk]
  have h2 : ((List.range (slots.length - nMot)).map (· + nMot)).filter (fun s =>
      match slots[s]? with | some (.motive _) => true | _ => false) = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    have hjlt : j < slots.length - nMot := List.mem_range.mp hj
    have hlt : j + nMot < slots.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    have hmem_drop : slots[j + nMot]'hlt ∈ slots.drop nMot := by
      have : slots[j + nMot]'hlt = (slots.drop nMot)[j]'(by simp; omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [this]
      exact List.getElem_mem (by simp; omega)
    have hnot := hdrop _ hmem_drop
    cases hslot : slots[j + nMot]'hlt with
    | motive _ => rw [hslot] at hnot; exact False.elim hnot
    | minor _ _ _ => simp
  rw [h1, h2, List.append_nil]

private theorem classes_of_motive_prefix (motiveKeys : List (ClassKey .anon))
    (slots : List (ClassSlot .anon))
    (htake : slots.take motiveKeys.length = motiveKeys.map ClassSlot.motive)
    (hdrop : ∀ s ∈ slots.drop motiveKeys.length,
      match s with | .motive _ => False | .minor _ _ _ => True) :
    (slots.filterMap fun | .motive k => some k | _ => none) = motiveKeys := by
  have hsplit : slots = slots.take motiveKeys.length ++ slots.drop motiveKeys.length :=
    (List.take_append_drop motiveKeys.length slots).symm
  rw [hsplit, List.filterMap_append, htake]
  have h1 : (motiveKeys.map ClassSlot.motive).filterMap (fun | .motive k => some k | _ => none) =
      motiveKeys := by
    induction motiveKeys with
    | nil => rfl
    | cons k ks _ => simp
  have h2 : (slots.drop motiveKeys.length).filterMap (fun | .motive k => some k | _ => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro s hs
    have hnot := hdrop s hs
    cases s with
    | motive _ => exact False.elim hnot
    | minor _ _ _ => rfl
  rw [h1, h2, List.append_nil]

/-- **Discharges `classRead`, `hlen`, `hpref`, and `hsuff`** from the motive-first recursor
prefix layout (`motiveKeys` followed by `nMin` minor premises, with the first `p.k` motives
matching `p.memberNames` and the rest outside `p.memberNames`). -/
theorem classRead_of_motive_first_layout {p : BlockShape .anon} {nPc : Key .anon → Nat}
    {rc0 : RecShape .anon} {motiveKeys : List (ClassKey .anon)} {nMin : Nat}
    {pvs : List (Expr .anon)} {body : Expr .anon}
    (hhead : p.recs.head? = some rc0)
    (hrp : rc0.rP - p.nP = motiveKeys.length + nMin)
    (hopen0 : openPisAtFvars p.nP rc0.cvR.type 0 = some (pvs, body))
    (hmot : ∀ i (hi : i < motiveKeys.length), ∀ cur,
      (∃ fvs, openPisAtFvars i body p.nP = some (fvs, cur)) →
      ∃ dom rest bm, cur = .forallE dom rest bm ∧
        MotiveSlotAt nPc dom (motiveKeys[i]'hi))
    (hmin : ∀ i < nMin, ∀ cur,
      (∃ fvs, openPisAtFvars (motiveKeys.length + i) body p.nP = some (fvs, cur)) →
      ∃ dom rest bm, cur = .forallE dom rest bm ∧
        MinorSlotAt p.nP (List.range motiveKeys.length) (p.nP + motiveKeys.length + i) dom)
    (hrecConcl : ∀ rc ∈ p.recs,
      ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
        openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
        concl.getAppFn = .fvar (p.nP + c) tyP ∧
        c < motiveKeys.length)
    (hlenK : p.k ≤ motiveKeys.length)
    (hprefK : ∀ (t : Nat) (k : ClassKey .anon), t < p.k → motiveKeys[t]? = some k →
      p.memberNames[t]? = some k.ind)
    (hsuffK : ∀ k ∈ motiveKeys.drop p.k, k.ind ∉ p.memberNames) :
    ∃ rd : ClassRead .anon,
      classRead p.nP nPc p.recs = some rd ∧
      rd.classes = motiveKeys ∧
      p.k ≤ rd.classes.length ∧
      (∀ (t : Nat) (k : ClassKey .anon), t < p.k → rd.classes[t]? = some k →
        p.memberNames[t]? = some k.ind) ∧
      (∀ k ∈ rd.classes.drop p.k, k.ind ∉ p.memberNames) := by
  obtain ⟨slots, hslots, hslotsLen, htake, hdrop⟩ :=
    classReadSlots_motives_then_minors (nPc := nPc) (nP := p.nP) motiveKeys nMin 0 body
      (by simpa using hmot) (by simpa using hmin)
  have hmotPos : ((List.range slots.length).filter fun s =>
      match slots[s]? with | some (.motive _) => true | _ => false) =
      List.range motiveKeys.length := by
    apply filter_range_motive_prefix motiveKeys.length slots (by omega)
    · intro i hi
      refine ⟨motiveKeys[i]'hi, ?_⟩
      have h1 : (slots.take motiveKeys.length)[i]'(by simp [htake, hi]) =
          .motive (motiveKeys[i]'hi) := by
        simp [htake]
      simpa [List.getElem_take] using h1
    · exact hdrop
  have hrecMap : ∃ recCls, p.recs.mapM (fun rc => do
      let (_, concl) ← openPisAtFvars (rc.mI + 1) rc.cvR.type 0
      let .fvar q _ := concl.getAppFn | none
      classOfMotiveVar p.nP (List.range motiveKeys.length) q) = some recCls := by
    have go : ∀ (rs : List (RecShape .anon)),
        (∀ rc ∈ rs, ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
          openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
          concl.getAppFn = .fvar (p.nP + c) tyP ∧ c < motiveKeys.length) →
        ∃ recCls, rs.mapM (fun rc => do
          let (_, concl) ← openPisAtFvars (rc.mI + 1) rc.cvR.type 0
          let .fvar q _ := concl.getAppFn | none
          classOfMotiveVar p.nP (List.range motiveKeys.length) q) = some recCls := by
      intro rs
      induction rs with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons r rs ih =>
        intro hr
        obtain ⟨fvs, concl, c, tyP, hopen, hfn, hclt⟩ := hr r List.mem_cons_self
        obtain ⟨rest, hrest⟩ := ih fun x hx => hr x (List.mem_cons_of_mem _ hx)
        refine ⟨c :: rest, ?_⟩
        rw [List.mapM_cons]
        have hstep : (do
            let (_, concl) ← openPisAtFvars (r.mI + 1) r.cvR.type 0
            let .fvar q _ := concl.getAppFn | none
            classOfMotiveVar p.nP (List.range motiveKeys.length) q) = some c := by
          simp only [hopen, hfn, classOfMotiveVar_range hclt, bind, Option.bind]
        rw [hstep, hrest]
        rfl
    exact go p.recs hrecConcl
  obtain ⟨recCls, hrecCls⟩ := hrecMap
  have hclsEq : (ClassRead.mk slots recCls).classes = motiveKeys := by
    unfold ClassRead.classes
    dsimp only
    convert classes_of_motive_prefix motiveKeys slots htake hdrop using 2
    rename_i x _; cases x <;> rfl
  refine ⟨⟨slots, recCls⟩, ?_, hclsEq, hclsEq ▸ hlenK, hclsEq ▸ hprefK, hclsEq ▸ hsuffK⟩
  unfold classRead
  simp only [hhead, hopen0, hrp, bind, Option.bind]
  rw [show classReadSlots nPc p.nP (motiveKeys.length + nMin) [] p.nP body = some slots from hslots]
  dsimp only
  have hbind : ∀ {α β : Type} {o : Option α} {a : α} {f : α → Option β},
      o = some a → (match o, f with | none, _ => none | some x, g => g x) = f a := by
    intro _ _ _ _ _ h; rw [h]
  apply hbind
  convert hrecCls using 2
  funext rc
  simp only [bind, Option.bind]
  congr 1
  funext __x
  cases __x.2.getAppFn <;> try rfl
  dsimp only
  congr 1
  convert hmotPos using 2
  funext s
  cases slots[s]? with
  | none => rfl
  | some sl => cases sl <;> rfl

/-- From `Declared.ReadsBlock` (`1 < rs.size`), the recursor list is nonempty (`recs.head? = some rc0`)
and `rc0.rP - nP = nMot + nMin`. -/
theorem readsBlock_recs_nonempty {calls : List (Call F)} {t : RoleTable} {env : Ixon.Env}
    {a b : ByteAddr} {ptr : SV} {data : List Declared.Member} {es : List Declared.Eliminator}
    (hreads : Declared.ReadsBlock calls t env a b ptr data es) :
    1 < es.length ∧ ∃ e0, es.head? = some e0 := by
  obtain ⟨_, _, _, _, _, rs, _, _, _, _, _, _, _, _, _, _, _, hmany, honly, _, _, _, _, _, _, _,
    hslots, _⟩ := hreads
  have hlen : es.length = rs.size := by
    have h1 := congrArg List.length hslots.1
    have h2 : (recordRows rs.toList).length = rs.toList.length := by
      have go : ∀ l : List Ixon.MutConst, (∀ m ∈ l, ∃ r, m = .recr r) →
          (recordRows l).length = l.length := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro h
          obtain ⟨r, rfl⟩ := h x List.mem_cons_self
          have htail := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
          simp only [recordRows, List.filterMap_cons, List.length_cons]
          exact congrArg Nat.succ htail
      exact go rs.toList honly
    rw [List.length_map, h2, Array.length_toList] at h1
    exact h1
  have hgt : 1 < es.length := hlen ▸ hmany
  cases es with
  | nil => simp at hgt
  | cons e0 _ => exact ⟨hgt, e0, rfl⟩

/-! ## Section 7: Fuel bound `d + 1 ≤ whnfWalkFuel crest`, `houtside`, and `Level.isEquiv` 10k-fuel cap -/

/-- `whnfWalkFuel e` is always at least `fuelSlack` (`1024`). -/
theorem fuelSlack_le_whnfWalkFuel (e : Expr .anon) : fuelSlack ≤ whnfWalkFuel e := by
  unfold whnfWalkFuel
  omega

/-- Discharges `d + 1 ≤ whnfWalkFuel crest` unconditionally whenever `d < fuelSlack` (`d < 1024`).
Note: for `d ≥ 1024` (a Pi-telescope manufactured by WHNF unfolding beyond `crest.depth + 1024`),
`whnfWalkFuel crest = crest.depth + 1024` is a genuine fuel cap in `IxCK`. -/
theorem posAug_fuel_of_lt_slack (crest : Expr .anon) {d : Nat} (hd : d < fuelSlack) :
    d + 1 ≤ whnfWalkFuel crest := by
  have := fuelSlack_le_whnfWalkFuel crest
  omega

/-- Discharges `Level.isEquiv l r = some true` unconditionally whenever `Level.simplify l = Level.simplify r`
(bypassing `Level.defaultFuel = 10000`).
Note: for arbitrary semantically equivalent levels (`∀ φ, Level.eval φ l = Level.eval φ r`) with
`Level.simplify l ≠ Level.simplify r`, `Level.isEquiv` invokes `Level.leq` with
`Level.defaultFuel = 10000`, so `houtside` (and `nestInstType`) IS blocked by the 10k fuel cap
in `IxCK` when simplified forms differ. -/
theorem level_isEquiv_of_simplify_eq_dis {l r : Level} (h : Level.simplify l = Level.simplify r) :
    Level.isEquiv l r = some true := by
  rw [Level.isEquiv_eq_withoutPtr, ite_eq_left h]
  rfl

/-- Discharges `houtside` (from `AuxClassesTrace` / `ContKeyOk` for outside target majors)
using semantic level equality (`semanticEqLvl`). -/
theorem houtside_of_semantic_eq {T : OracleTables} {cS : Core.ScopedCtx}
    {p : BlockParts .anon} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)} {rd : ClassRead .anon}
    (haux_out : ∀ (Ms : List (TargetMajor .anon)),
      checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv cS.env) cS.env p.toBlockShape ctx.params ctorsAs =
        .ok (rd, Ms) →
      ∀ M ∈ Ms, M.member = none →
        let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
        ∃ cvC capsC ty sL F,
          ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
          s.1.lvls.length = cvC.levelParams.length ∧
          (cvC.type.stripPis s.1.ds.length).isSome = true ∧
          instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
          ty.piBinders.2 = .sort sL ∧
          ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
          (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
          ContKeyOk semanticEqLvl (oracleOps T) cS.env ctx F
            [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) :
    ∀ (Ms : List (TargetMajor .anon)),
      checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv cS.env) cS.env p.toBlockShape ctx.params ctorsAs =
        .ok (rd, Ms) →
      ∀ M ∈ Ms, M.member = none →
        let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
        ∃ cvC capsC ty sL F,
          ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
          s.1.lvls.length = cvC.levelParams.length ∧
          (cvC.type.stripPis s.1.ds.length).isSome = true ∧
          instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
          ty.piBinders.2 = .sort sL ∧
          ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
          semanticEqLvl sL ctx.sort = .ok true ∧
          ContKeyOk semanticEqLvl (oracleOps T) cS.env ctx F
            [] [] s.1.cname s.1.lvls s.1.ds s.2 ty := by
  intro Ms hcls M hM hnone
  obtain ⟨cvC, capsC, ty, sL, F, h1, h2, h3, h4, h5, h6, hsem, h8⟩ := haux_out Ms hcls M hM hnone
  exact ⟨cvC, capsC, ty, sL, F, h1, h2, h3, h4, h5, h6, semanticEqLvl_ok_true hsem, h8⟩

/-! ## Section 8: Unified top-level assembly and axiom guards -/

/-- `blocks`-independent subset of `PosAugDischargedHyps`, shared across all constructors of a block.
Per-constructor `blocks`-indexed obligations (`whnfNoLet` and the singleton `[b]` list
representation) are combined with this via `PosAugSharedHyps.toDischarged`. -/
structure PosAugSharedHyps (eqLvl : Level → Level → CheckM .anon Bool)
    (T : OracleTables) (cS : Core.ScopedCtx) (ctx : NestCtx .anon) : Prop where
  /-- `(oracleOps T).whnf` preserves `nestOcc = false`. -/
  whnfFreeNestOcc : ∀ d e w, (oracleOps T).whnf cS.env d e = .ok w →
    e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false →
    w.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false
  /-- WHNF transport across `PosRel ctx` for observed `KernelWhnf::whnf` reducts where `e_raw`
  mentions the block. -/
  whnfTransportMentioning : ∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
    exprMentionsAny ctx.names e_raw = true →
    rulesJ.whnf cS.env d_circ e_raw w_raw →
    PosRel ctx d_circ dep e_raw e_nest →
    ∃ w_nest, (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
      PosRel ctx d_circ dep w_raw w_nest
  /-- Container auxiliary-class obligations for `contAppBridge`. -/
  contKeyBridge : ∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
    ctx.names.contains n = false →
    nPc ≤ args_nest.length →
    (args_nest.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true →
    (Expr.mkAppN (.const n usE) args_nest).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true →
    ∃ (nIdx : Nat) (ctyE : Expr .anon) (ctors : List (ConstantVal .anon × Nat)),
      nestContainer ctx n = some (nPc, ctors) ∧
      nestCtorsResolved ctx.find? n = true ∧
      n ≠ quotName ∧
      (args_nest.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) = true ∧
      nestInstTypeAt (m := CheckM .anon) eqLvl ctx (ctx.hiAt 0) ⟨n, usE, args_nest.take nPc⟩ =
        .ok (nIdx, ctyE) ∧
      args_nest.length = nPc + nIdx ∧
      ∃ fuel₀, ContKeyOk eqLvl (oracleOps T) cS.env ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE

theorem PosAugSharedHyps.toDischarged {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx} {ctx : NestCtx .anon}
    {blocks : SV} {calls : List (Call F)}
    (sh : PosAugSharedHyps eqLvl T cS ctx)
    (whnfNoLet : ∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
      ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
      v₂ ≠ .field 0 →
      NoLetHeap h₂ wv) :
    PosAugDischargedHyps eqLvl T cS ctx blocks calls where
  whnfFreeNestOcc := sh.whnfFreeNestOcc
  whnfTransportMentioning := sh.whnfTransportMentioning
  whnfNoLet := whnfNoLet
  contKeyBridge := sh.contKeyBridge

/-- Unified assembly of `checkBlockClassesAt`, `checkBlockPositivityAt`, `nestSeedsAt`, and
`Inductives.Gate.memberFree` over `oracleOps T` at `cS : Core.ScopedCtx` (with `cS.env = env₁`)
using semantic level equality (`semanticEqLvl`) and dynamically chosen `rootFuel` / `seedFuel`. -/
theorem positivity_and_classes_discharged {T : OracleTables} {cS : Core.ScopedCtx} [cS.TableKeyed]
    {env : Env .anon}
    {p₀ : BlockParts .anon} {isRec : Bool} {cvTas : List (ConstantVal .anon)}
    {p₁ : BlockShape .anon} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {b : Bytes.Address} {rc block paramsV blockLevelV entries members nl np : SV}
    {calls : List (Call F)} {hAux hAux' : Heap F}
    {rc0 : RecShape .anon} {motiveKeys : List (ClassKey .anon)} {nMin : Nat}
    {pvs : List (Expr .anon)} {bodyRec : Expr .anon}
    (hwf : cS.t.wf = true)
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.CoreGood cS calls)
    (hnd : p₀.memberNames.Nodup)
    (hInd : BlockIndsRunJ rulesJ env p₀ isRec cS.env cvTas p₁)
    (haux : AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux')
    (hheadRec : p₁.recs.head? = some rc0)
    (hrpRec : rc0.rP - p₁.nP = motiveKeys.length + nMin)
    (hopenRec : openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec))
    (hmot : ∀ i (hi : i < motiveKeys.length), ∀ cur,
      (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
      ∃ dom rest bm, cur = .forallE dom rest bm ∧
        MotiveSlotAt (classNPcOf p₁ (mkFEnv cS.env)) dom (motiveKeys[i]'hi))
    (hmin : ∀ i < nMin, ∀ cur,
      (∃ fvs, openPisAtFvars (motiveKeys.length + i) bodyRec p₁.nP = some (fvs, cur)) →
      ∃ dom rest bm, cur = .forallE dom rest bm ∧
        MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i) dom)
    (hrecConcl : ∀ rc ∈ p₁.recs,
      ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
        openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
        concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
        c < motiveKeys.length)
    (hlenK : p₁.k ≤ motiveKeys.length)
    (hprefK : ∀ (t : Nat) (k : ClassKey .anon), t < p₁.k → motiveKeys[t]? = some k →
      p₁.memberNames[t]? = some k.ind)
    (hsuffK : ∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames)
    (hwhnfFree : ∀ d e w, (oracleOps T).whnf cS.env d e = .ok w →
      e.occDeep (p₀.complete p₁).memberNames = false →
      w.occDeep (p₀.complete p₁).memberNames = false)
    (hctorsNoFv : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, c.1.type.hasFvar = false)
    (hctxData : ∀ (ctx : NestCtx .anon) (holes : List (Expr .anon)),
      blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas cS.env.find? =
        .ok (ctx, holes) →
      BlockPeerMeta cS ctx b ∧
      PosAugSharedHyps semanticEqLvl T cS ctx ∧
      (∀ {d_circ dep : Nat} {e_raw w_raw e_nest : KExpr},
        rulesJ.whnf cS.env d_circ e_raw w_raw →
        exprMentionsAny ctx.names e_raw = false →
        PosRel ctx d_circ dep e_raw e_nest →
        ∃ w_nest, (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
          PosRel ctx d_circ dep w_raw w_nest) ∧
      (∀ k ∈ motiveKeys,
        ((classKeyCanon ctx.params k).ds.all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true) ∧
      (∀ k ∈ motiveKeys, ∀ x ∈ (classKeyCanon ctx.params k).ds,
        ∃ x', rulesJ.annot cS.env p₁.nP x x') ∧
      (∀ k ∈ motiveKeys, ∀ ds' : List (Expr .anon),
        (classKeyCanon ctx.params k).ds.mapM ((oracleOps T).annotate cS.env p₁.nP) = .ok ds' →
        ClassMajorOk semanticEqLvl T cS.env p₁ ctorsAs ctx.params
          { classKeyCanon ctx.params k with ds := ds' }) ∧
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
        ∃ e args h h', UniformOccsTrace members nl np (.field 0) args e h h' ∧
          c.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
          (∃ bs body, c.1.type.stripPis ctx.nP = some (bs, body)) ∧
          (∀ crest, nestRootCanon ctx c.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) ∧
      (∀ cs ∈ ctorsAs, ∀ c ∈ cs,
        LevelParam.nodup c.1.levelParams = true ∧
        ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
          ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
            (∀ h₀, Heap.Extends h h₀ →
              RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b] blocks) ∧
            (∀ {wv v₂ : SV} {h₂ h₃ : Heap F},
              ObservedIn calls "KernelCheck::expr_mentions_block" [wv, blocks] h₂ v₂ h₃ →
              v₂ ≠ .field 0 →
              NoLetHeap h₂ wv) ∧
            nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
              (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
            (oracleOps T).inferType cS.env (ctx.hiAt 0) crest = .ok ty ∧
            (oracleOps T).ensureSort cS.env (ctx.hiAt 0) ty = .ok u ∧
            Core.RCRep cS.t cS.lim h rc ∧
            Core.TypesRep cS.κ Γ h d_circ types ∧
            Core.GhostScoped Γ d_circ ∧
            Core.Tm cS.κ d_circ Γ h 0 ty_raw tyV ∧
            PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
            crest.stripPis c.2 = some (bs, body) ∧
            ∀ fuel ks nds cur,
              FieldsPosOk semanticEqLvl (oracleOps T) cS.env ctx fuel [] [] (ctx.hiAt 0)
                c.2 0 crest ks nds cur →
              (((List.range c.2).any fun i =>
                ks.getD i .ordinary != .ordinary &&
                structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
              nestResHead cur = true ∧
              cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true) ∧
      (∀ (rootFuel : Expr .anon → Nat)
          (outss : List (List (List NestFieldKind × Expr .anon))),
        ctorsAs.length = outss.length →
        (∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)) (os : List (List NestFieldKind × Expr .anon)),
          ctorsAs[m]? = some cs → outss[m]? = some os →
          CtorsPosOk semanticEqLvl (oracleOps T) cS.env ctx rootFuel [] [] (ctx.hiAt 0)
            (ctx.lps.map .param) ctx.params ctx.names holes cs os) →
        ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
          ctorsAs[m]? = some cs →
          ∀ (os : List (List NestFieldKind × Expr .anon)),
            outss[m]? = some os →
            ∀ (i : Nat) (c : ConstantVal .anon × Nat), cs[i]? = some c →
            ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
              o.2.allLevelParamsDefined ctx.lps = true ∧
              ∃ xq : List (Expr .anon) × Expr .anon,
                openPisAtFvars c.2 o.2 (ctx.hiAt 0) = some xq ∧
                ∀ j < c.2, ∃ fv ty u,
                  xq.1[j]? = some fv ∧
                  (oracleOps T).inferType cS.env (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
                  (oracleOps T).ensureSort cS.env (ctx.hiAt 0 + j) ty = .ok u ∧
                  ((Level.isEquiv ctx.sort .zero == some true) = false →
                    ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) ∧
      (∀ (rd : ClassRead .anon) (Ms : List (TargetMajor .anon)),
        checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv cS.env) cS.env p₁ ctx.params ctorsAs =
          .ok (rd, Ms) →
        ∀ M ∈ Ms, M.member = none →
          let s := nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc
          ∃ cvC capsC ty sL F,
            ctx.find? s.1.cname = some (.indInfo cvC capsC) ∧
            s.1.lvls.length = cvC.levelParams.length ∧
            (cvC.type.stripPis s.1.ds.length).isSome = true ∧
            instPisWith s.1.ds (cvC.type.instantiateLevelParams cvC.levelParams s.1.lvls) = some ty ∧
            ty.piBinders.2 = .sort sL ∧
            ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
            (∀ φ : LevelParam → Nat, Level.eval φ sL = Level.eval φ ctx.sort) ∧
            ContKeyOk semanticEqLvl (oracleOps T) cS.env ctx F
              [] [] s.1.cname s.1.lvls s.1.ds s.2 ty) ∧
      (∀ x ∈ ctx.params, x.occDeep (p₀.complete p₁).memberNames = false) ∧
      (∀ x ∈ holes, x.occDeep (p₀.complete p₁).memberNames = false)) :
    ∃ (ctx : NestCtx .anon) (holes : List (Expr .anon)) (rd : ClassRead .anon)
      (Ms : List (TargetMajor .anon)) (rootFuel : Expr .anon → Nat)
      (seedFuel : NestKey .anon → Nat)
      (outss : List (List (List NestFieldKind × Expr .anon)))
      (pos st : NestState .anon),
      blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas cS.env.find? =
        .ok (ctx, holes) ∧
      checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv cS.env) cS.env (p₀.complete p₁).toBlockShape
        ctx.params ctorsAs = .ok (rd, Ms) ∧
      Ms.length = rd.classes.length ∧
      checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) cS.env cS.env.find? (p₀.complete p₁) cvTas ctorsAs =
        .ok (outss.map (·.map (·.1)), outss.map (·.map (·.2)), pos) ∧
      nestSeedsAt semanticEqLvl seedFuel (oracleOps T) cS.env ctx (classSeeds ctx holes Ms) pos = .ok st ∧
      Inductives.Gate.memberFree (p₀.complete p₁).memberNames
        (outss.map (·.map (·.2))).flatten = .ok ∧
      pos.active = [] ∧
      st.active = [] := by
  obtain ⟨_, pq, holes, _, _, _, hctx, _, _, hctxNd, hlenP⟩ :=
    blockNestCtx_of_blockIndsRunJ hInd hnd
  set ctx := (p₀.complete p₁).toBlockShape.nestCtx pq.1 cS.env.find?
  have hcomplete_shape : (p₀.complete p₁).toBlockShape = p₁ := by
    cases p₀; cases p₁; rfl
  have hndC : (p₀.complete p₁).memberNames.Nodup := by
    rw [hcomplete_shape]
    have hmem₁ := (front_blockIndsRunJ_formers hInd).2.1
    simpa [BlockShape.memberNames, hmem₁] using hnd
  obtain ⟨rd, hread, hrdCls, hlen, hpref, hsuff⟩ :=
    classRead_of_motive_first_layout hheadRec hrpRec hopenRec hmot hmin hrecConcl
      hlenK hprefK hsuffK
  obtain ⟨hmeta, hsh, hwhnfPres, hkeyScope, hkeyAnnot, hmajor, hunifTraces, hposTraces,
    hsorts, haux_out, hparamsFree, hholesFree⟩ := hctxData ctx holes hctx
  have hposTraces' : ∀ cs ∈ ctorsAs, ∀ c ∈ cs,
      LevelParam.nodup c.1.levelParams = true ∧
      ∃ blocks crest ty u types tyV h h' d_circ Γ ty_raw bs body,
        ∃ _ : PosFieldsTrace calls rc blocks types tyV h h',
          ScopedPosAugBridge semanticEqLvl T cS ctx [] [] calls rc blocks h (PosRel ctx) ∧
          nestCrest ctx.names (ctx.lps.map .param) ctx.params holes
            (c.1.type.instantiateLevelParams c.1.levelParams (ctx.lps.map .param)) = some crest ∧
          (oracleOps T).inferType cS.env (ctx.hiAt 0) crest = .ok ty ∧
          (oracleOps T).ensureSort cS.env (ctx.hiAt 0) ty = .ok u ∧
          Core.RCRep cS.t cS.lim h rc ∧
          Core.TypesRep cS.κ Γ h d_circ types ∧
          Core.GhostScoped Γ d_circ ∧
          Core.Tm cS.κ d_circ Γ h 0 ty_raw tyV ∧
          PosRel ctx d_circ (ctx.hiAt 0) ty_raw crest ∧
          crest.stripPis c.2 = some (bs, body) ∧
          ∀ fuel ks nds cur,
            FieldsPosOk semanticEqLvl (oracleOps T) cS.env ctx fuel [] [] (ctx.hiAt 0)
              c.2 0 crest ks nds cur →
            (((List.range c.2).any fun i =>
              ks.getD i .ordinary != .ordinary &&
              structUsedLater (closeTelescope nds (ctx.hiAt 0) cur) 0 i) = false) ∧
            nestResHead cur = true ∧
            cur.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true := by
    intro cs hcs c hc
    obtain ⟨hnodup, blocks, crest, ty, u, types, tyV, h, h', d_circ, Γ, ty_raw, bs, body, tr,
      hbasC, hnoLetC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hposTraces cs hcs c hc
    have hbridgeC := scopedPosAugBridge_discharged (rc := rc) hwf hlf hmeta hgood hctxNd hlenP
      hbasC hwhnfPres (hsh.toDischarged hnoLetC)
    exact ⟨hnodup, blocks, crest, ty, u, types, tyV, h, h', d_circ, Γ, ty_raw, bs, body, tr,
      hbridgeC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hread' : classRead (p₀.complete p₁).nP
      (classNPcOf (p₀.complete p₁).toBlockShape (mkFEnv cS.env)) (p₀.complete p₁).recs = some rd := by
    rw [hcomplete_shape]; exact hread
  have houtside := houtside_of_semantic_eq (p := p₀.complete p₁) (ctorsAs := ctorsAs)
    (ctx := ctx) (holes := holes) (rd := rd) (by rw [hcomplete_shape]; exact haux_out rd)
  obtain ⟨Ms, rootFuel, seedFuel, outss, pos, st, hcls, hMsLen, hpos, hseeds, hmemFree, hposAct, hstAct⟩ :=
    positivity_and_classes_of_scoped (eqLvl := semanticEqLvl) hef hlf hndC hctx haux hread'
      (by rw [hrdCls, hcomplete_shape]; exact hkeyScope)
      (by rw [hrdCls, hcomplete_shape]; exact hkeyAnnot)
      (by rw [hcomplete_shape]; exact hlen)
      (by rw [hcomplete_shape]; exact hpref)
      (by rw [hcomplete_shape]; exact hsuff)
      (by rw [hrdCls, hcomplete_shape]; exact hmajor)
      PosRel.hrelPi PosRel.hrelForall (posRel_hletTm (hinstBd_of_coreGood_sub hgood))
      hunifTraces hposTraces' hsorts houtside hwhnfFree hlenP hparamsFree hholesFree hctorsNoFv
  exact ⟨ctx, holes, rd, Ms, rootFuel, seedFuel, outss, pos, st,
    hctx, hcls, hMsLen, hpos, hseeds, hmemFree, hposAct, hstAct⟩

#guard_kernel_axioms IxVM_A.Ordinary.positivity_and_classes_discharged
  [propext, Classical.choice, Quot.sound]

/-! ## Axiom guards -/

#guard_kernel_axioms IxVM_A.Ordinary.whnfGood_of_coreGood_sub
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.hinstBd_of_coreGood_sub
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.caddr_is_peer_block_spec
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.caddrNotMem_of_scoped
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.caddrIsMem_of_scoped
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.memBlockPos_of_scoped
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.memBlockNeg_of_scoped
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.expr_mentions_block_one_of_noLet
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.spineChain_heapDescent
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.collect_spine_tm_bounded
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.freeBridge_of_whnfFree
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedPosAugBridge_discharged
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stripPis_prefix
  [propext]
#guard_kernel_axioms IxVM_A.Ordinary.blockNestCtx_of_blockIndsRunJ
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classOfMotiveVar_range
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classReadMinor_of_shape
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classRead_of_motive_first_layout
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.readsBlock_recs_nonempty
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.fuelSlack_le_whnfWalkFuel
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posAug_fuel_of_lt_slack
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.level_isEquiv_of_simplify_eq_dis
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.houtside_of_semantic_eq
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
