import IxVM_A_Refinement.Ordinary.OrdinaryStage3Final
import IxVM_A_Refinement.Ordinary.OrdinaryStageHooksClosed

/-! # Unconditional Stage 3 Closures (`Stage3Unconditional`)

Provides `Core.Ctx.stagedOver`-compatible Stage 3 closures without requiring `[cS₁.TableKeyed]`,
eliminating the `hdepBnd` / `hlvlsBnd` uniform-occurrence bounds, the `NoLetHeap` hypothesis, the
`Red.refl` vs `Red.betaGate` WHNF-transport contradiction, the `form = 2` (`wrap_rel`) recursor-slot
gap, and the `hsortUniq` sort-uniqueness hypothesis:

1. **Section 1 (`StagedKeying` & `stagedOver`-compatible peer/container lookups)**:
   generalizes `caddr_is_peer_block_spec`, `caddrNotMem`, `caddrIsMem`, `memBlockPos`,
   `memBlockNeg`, `expr_mentions_block_zero_any`, `list_any_mentions_block_zero_any`, and
   `BlockPeerMeta` from `[cS₁.TableKeyed]` to `StagedKeying cS₁` (which holds directly for
   `Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env`), reading `cS₁.κ (ixAddr a) ≠ Core.unresolvedKey`
   from `Core.Tm.const`'s `Resolved` witness.
2. **Section 2 (`UniformOccsTraceIn` & `stage3_uniformOccs_uncond`)**:
   tracks `ObservedIn calls` on `KernelCheck::assert_lvls_are_params` and discharges the depth
   bound `< 2^32` directly from `Bounded calls` (`HeapDescent < 2^39 < Goldilocks.modulus`) plus
   `UInt32::less_than_fields`, leaving only the single parameter-domain member-free hook
   `hdomainsFree`.
-/

universe u

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (KExpr KKey KLevel bmeta addrTy addrListEnum ixAddr iprjAddr ScopedCtx
  kexprEnum kexprListEnum kciEnum)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Obs
open IxVM.Refinement.Typing
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Declared (Member Eliminator FieldRow)

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000

/-! ## Section 1: `StagedKeying` and `stagedOver`-Compatible Peer/Container Specs -/

/-- Scoped-context keying properties satisfied by `Core.Ctx.stagedOver ⟨E₀, env₁, t, lim⟩ env`:
every call is permitted (`allowed = fun _ => True`), and every constant stored in `cS.env`
resolves to its table key (`Core.keyOf cS.t a`). Combined with `cS.key_spec`, every resolved
address resolves injectively under `cS.t.wf = true`. -/
structure StagedKeying (cS : Core.ScopedCtx) : Prop where
  allowed_all : cS.allowed = fun _ => True
  key_of_find : ∀ (a : _root_.Address) (ci : ConstantInfo .anon),
    cS.env.find? (Core.keyOf cS.t a) = some ci → cS.κ a = Core.keyOf cS.t a

/-- `Core.Ctx.stagedOver c pre` unconditionally satisfies `StagedKeying`. -/
theorem stagedKeying_of_stagedOver (c : Core.Ctx) (pre : Env .anon) :
    StagedKeying (c.stagedOver pre) where
  allowed_all := rfl
  key_of_find := fun _ _ h => Core.Ctx.stagedOver_key_of_find h

/-- Any `[cS.TableKeyed]` context with `cS.allowed = fun _ => True` satisfies `StagedKeying`. -/
theorem stagedKeying_of_tableKeyed (cS : Core.ScopedCtx) [cS.TableKeyed]
    (hall : cS.allowed = fun _ => True) :
    StagedKeying cS where
  allowed_all := hall
  key_of_find := fun a _ _ => congrFun (Core.ScopedCtx.κ_eq cS) a

theorem StagedKeying.key_eq_of_ne_unresolved {cS : Core.ScopedCtx} {a : _root_.Address}
    (hne : cS.κ a ≠ Core.unresolvedKey) :
    cS.κ a = Core.keyOf cS.t a :=
  cS.key_eq hne

theorem StagedKeying.inj_of_ne_unresolved {cS : Core.ScopedCtx}
    (hwf : cS.t.wf = true) {x y : _root_.Address}
    (hx : cS.κ x ≠ Core.unresolvedKey)
    (hy : cS.κ y ≠ Core.unresolvedKey)
    (hxy : cS.κ x = cS.κ y) :
    x = y := by
  rw [cS.key_eq hx, cS.key_eq hy] at hxy
  exact Core.keyOf_inj hwf hxy

theorem keyOf_ne_unresolved (t : RoleTable) (a : _root_.Address) :
    Core.keyOf t a ≠ Core.unresolvedKey := by
  unfold Core.keyOf
  split <;> exact nofun

private theorem get_ci_iprj_bound_and_tv_staged {cS : Core.ScopedCtx}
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

/-- `stagedOver`-compatible `KernelCheck::caddr_is_peer` specification against singleton
`blocks = [b]`, requiring only `cS.κ (ixAddr a) ≠ Core.unresolvedKey` (supplied by
`Core.Tm.const`'s `Resolved` witness) instead of `[cS.TableKeyed]`. -/
theorem caddr_is_peer_block_spec_staged {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {b a : Bytes.Address} {ca blocks r : SV} {h h' : Heap F}
    {cs : List (Call F)}
    (hwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS cs)
    (hne_unres : cS.κ (ixAddr a) ≠ Core.unresolvedKey)
    (hca : Bytes.RepAddressRef addrTy h a ca)
    (hbas : RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b] blocks)
    (ev : ObsFn W "KernelCheck::caddr_is_peer" [ca, blocks] h r h' cs) :
    (r = .field 1 ∧ ctx.names.contains (cS.κ (ixAddr a)) = true) ∨
    (r = .field 0 ∧ ctx.names.contains (cS.κ (ixAddr a)) = false) := by
  match Obs.«KernelCheck::caddr_is_peer».obs ev with
  | .Induct (m2 := m2) (p9 := p9) (cs15 := cs15) (ev17 := ev_ci)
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
      obtain ⟨hmLt, htv⟩ := get_ci_iprj_bound_and_tv_staged hmeta hg1 hca ev_ci hrec hinfo
      obtain ⟨hm, _, _, _, hname, _, _, _, _, _, _⟩ :=
        hmeta.blockProj a cm (ZMod.val i) hmLt hrec htv hinfo
      exact Or.inl ⟨rfl, List.contains_iff_mem.mpr (hname ▸ List.getElem_mem hm)⟩
    · refine Or.inr ⟨rfl, ?_⟩
      cases hmem : ctx.names.contains (cS.κ (ixAddr a)) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨a_m, cm_m, _, _, _, hkey, _, hrec_m, hinfo_m, _, _⟩ :=
          hmeta.memRecord _ (List.contains_iff_mem.mp hmem)
        have hne_m : cS.κ a_m ≠ Core.unresolvedKey := hkey ▸ hne_unres
        have ha_eq : ixAddr a = a_m :=
          StagedKeying.inj_of_ne_unresolved hwf hne_unres hne_m hkey
        rw [ha_eq] at hrec
        have hcm_eq : cm = cm_m := Option.some.inj (hrec.symm.trans hrec_m)
        subst hcm_eq
        rw [hinfo_m] at hinfo
        injection hinfo with hprj
        exact hb_ne (Ixon.InductiveProj.mk.inj hprj).2.symm
  | .other (m2 := m2) (p9 := p9) (cs15 := cs15) (ev17 := ev_ci)
      (ld11 := ld) (hne112 := hne_ind) (he116 := hr) (hc118 := hc) .. =>
    subst hc
    have hg1 : Core.CoreGood cS cs15 := hgood.sub (fun x hx => by simp [hx])
    refine Or.inr ⟨hr, ?_⟩
    cases hmem : ctx.names.contains (cS.κ (ixAddr a)) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨a_m, cm_m, _, _, m, hkey, _, hrec_m, hinfo_m, htv_m, hmLt_m⟩ :=
        hmeta.memRecord _ (List.contains_iff_mem.mp hmem)
      have hne_m : cS.κ a_m ≠ Core.unresolvedKey := hkey ▸ hne_unres
      have ha_eq : ixAddr a = a_m :=
        StagedKeying.inj_of_ne_unresolved hwf hne_unres hne_m hkey
      rw [← ha_eq] at hrec_m
      have hm_eq : m.toNat.toUInt64 = m := UInt64.ofNat_toNat
      obtain ⟨_, cb, xs, ind, _, hcb, hxs, hind, _, _, _⟩ :=
        hmeta.blockProj a cm_m m.toNat hmLt_m hrec_m htv_m (by rw [hm_eq]; exact hinfo_m)
      obtain ⟨nl₂, ty₂, u₂, blk₂, _, ld_ind, _, _, _, _⟩ :=
        hlf.indRecord ca p9 h m2 cs15 a cm_m cb ⟨m, ixAddr b⟩ xs ind
          ev_ci hg1.raw hca hrec_m hinfo_m hcb hxs hind
      rw [ld] at ld_ind
      injection ld_ind with hv
      exact hne_ind [nl₂, ty₂, _, _, _, u₂, blk₂, _] rfl hv

theorem caddrNotMem_staged {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {b : Bytes.Address} {blocks : SV} {hStart : Heap F} {calls : List (Call F)}
    (hwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hbas : ∀ h₀, Heap.Extends hStart h₀ → RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b] blocks) :
    ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      cS.κ (ixAddr a) ≠ Core.unresolvedKey →
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
      ctx.names.contains (cS.κ (ixAddr a)) = false := by
  intro a ca h₀ h₁ hne hext hca hobs
  obtain ⟨cs, ev, _, hin⟩ := hobs
  rcases caddr_is_peer_block_spec_staged hwf hlf hmeta (hgood.sub hin) hne hca (hbas h₀ hext) ev with
    ⟨h01, _⟩ | ⟨_, hnotMem⟩
  · exact absurd (Aiur.Value.field.inj h01) zero_ne_one
  · exact hnotMem

theorem memBlockPos_staged {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {b : Bytes.Address} {blocks : SV} {hStart : Heap F} {calls : List (Call F)}
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hbas : ∀ h₁, Heap.Extends hStart h₁ → RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ [b] blocks) :
    ∀ {a : Bytes.Address} {caddr ptr cnl cty cnp cni cnc cuns cblk cidx : SV}
      {h₀ h₁ h₂ : Heap F},
      cS.κ (ixAddr a) ≠ Core.unresolvedKey →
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
  intro a caddr ptr cnl cty cnp cni cnc cuns cblk cidx h₀ h₁ h₂ hne_unres hext hca hci hld hmem
  obtain ⟨cs_ci, ev_ci, hmem_ci, hin_ci⟩ := hci
  have hall_ci : cS.allowedTop "Ingress::get_ci" [caddr] h₀ := hgood.allowedTop hmem_ci
  obtain ⟨cm, b', i, hrec, hb', _, hinfo⟩ :=
    hlf.inductRecord caddr ptr h₀ h₁ cs_ci a cnl cty cnp cni cnc cuns cblk cidx
      ev_ci hall_ci hne_unres (hgood.sub hin_ci).raw hca hld
  obtain ⟨_, ev_in, _, _⟩ := hmem
  obtain ⟨_, hres_in⟩ :=
    Decl.addr_list_contains_singleton_spec (hbas h₁ (hext.trans ev_ci.heap_extends)) hb' ev_in
  rcases hres_in with ⟨_, hb_eq⟩ | ⟨h10, _⟩
  · rw [hb_eq] at hinfo
    obtain ⟨hmLt, htv⟩ := get_ci_iprj_bound_and_tv_staged hmeta (hgood.sub hin_ci) hca ev_ci hrec hinfo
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
    obtain ⟨_, _, _, _, _, hld₂, _, _, _, _⟩ :=
      hlf.indRecord caddr ptr' h₃ h₄ cs' a cm cb ⟨(ZMod.val i).toUInt64, ixAddr b⟩ xs ind
        ev' (hgood.sub hin').raw hca' hrec hinfo hcb hxs hxs_at
    rw [hld'] at hld₂
    simp only [Except.ok.injEq, Aiur.Value.construct.injEq, List.cons.injEq] at hld₂
    obtain ⟨-, -, -, -, hcnp', hcni', -⟩ := hld₂
    exact ⟨hcnp'.trans (by rw [hnp_eq]), hcni'⟩
  · exact absurd (Aiur.Value.field.inj h10) one_ne_zero

theorem memBlockNeg_staged {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {b : Bytes.Address} {blocks : SV} {hStart : Heap F} {calls : List (Call F)}
    (hwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hbas : ∀ h₁, Heap.Extends hStart h₁ → RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ [b] blocks) :
    ∀ {a : Bytes.Address} {caddr ptr cnl cty cnp cni cnc cuns cblk cidx vmem : SV}
      {h₀ h₁ h₂ : Heap F},
      cS.κ (ixAddr a) ≠ Core.unresolvedKey →
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a caddr →
      ObservedIn calls "Ingress::get_ci" [caddr] h₀ ptr h₁ →
      loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]) →
      ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₁ vmem h₂ →
      vmem ≠ .field 1 →
      ctx.names.contains (cS.κ (ixAddr a)) = false ∧
        ∃ nPc : Nat, cnp = .field (nPc : F) ∧ nPc < 18446744069414584321 := by
  intro a caddr ptr cnl cty cnp cni cnc cuns cblk cidx vmem h₀ h₁ h₂
    hne_unres hext hca hci hld hnotMem hvmem
  obtain ⟨cs_ci, ev_ci, hmem_ci, hin_ci⟩ := hci
  have hall_ci : cS.allowedTop "Ingress::get_ci" [caddr] h₀ := hgood.allowedTop hmem_ci
  have hg_ci := hgood.sub hin_ci
  obtain ⟨cm, b', i, hrec, hb', _, hinfo⟩ :=
    hlf.inductRecord caddr ptr h₀ h₁ cs_ci a cnl cty cnp cni cnc cuns cblk cidx
      ev_ci hall_ci hne_unres hg_ci.raw hca hld
  obtain ⟨_, ev_in, _, _⟩ := hnotMem
  obtain ⟨_, hres_in⟩ :=
    Decl.addr_list_contains_singleton_spec (hbas h₁ (hext.trans ev_ci.heap_extends)) hb' ev_in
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
      have hne_m : cS.κ a_m ≠ Core.unresolvedKey := hkey ▸ hne_unres
      have ha_eq : ixAddr a = a_m :=
        StagedKeying.inj_of_ne_unresolved hwf hne_unres hne_m hkey
      rw [ha_eq] at hrec
      have hcm_eq : cm = cm_m := Option.some.inj (hrec.symm.trans hrec_m)
      subst hcm_eq
      rw [hinfo_m] at hinfo
      injection hinfo with hprj
      exact hb_ne (Ixon.InductiveProj.mk.inj hprj).2.symm
  obtain ⟨ci, _, _, hld_ci, hrep_ci⟩ :=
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

private theorem tm_const_resolved_of_load {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p ap lsp : SV}
    (hE : Core.Tm κ d Γ h k E p)
    (ld : loadValue h p = .ok (.construct kexprEnum "Const" [ap, lsp])) :
    ∃ a us ls, E = .const (κ (ixAddr a)) us ∧
      κ (ixAddr a) ≠ Core.unresolvedKey ∧
      Bytes.RepAddressRef addrTy h a ap ∧
      RepKLevelList h ls lsp ∧
      Core.LvEqList us ls := by
  cases hE with
  | @const _ _ _ _ a _ _ res cell ra rls hus =>
    rw [Core.loadValue_enum_cell cell] at ld
    injection ld with hval
    injection hval with _ _ hargs
    injection hargs with ha hargs
    injection hargs with hl _
    subst ha hl
    exact ⟨a, _, _, rfl, res.ne, ra, rls, hus⟩
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | app cell _ _
  | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
  | litStr cell _ _ | proj cell _ _ =>
    rw [Core.loadValue_enum_cell cell] at ld
    simp at ld

private theorem exprMentionsAny_instShift_false_u (names : List (Key .anon)) (V : KExpr)
    (hV : exprMentionsAny names V = false) :
    ∀ (B : KExpr) (j : Nat),
      exprMentionsAny names B = false →
      exprMentionsAny names (Core.instShift V j B) = false := by
  have hlift : ∀ (n c : Nat) (e : KExpr),
      exprMentionsAny names (Expr.liftLooseBVars n c e) = exprMentionsAny names e := by
    intro n c e
    induction e generalizing c with
    | bvar i => simp only [Expr.liftLooseBVars]; split <;> rfl
    | fvar _ _ | sort _ | const _ _ | lit _ => rfl
    | app f a ihf iha => simp [Expr.liftLooseBVars, exprMentionsAny, ihf, iha]
    | lam t b _ iht ihb => simp [Expr.liftLooseBVars, exprMentionsAny, iht, ihb]
    | forallE t b _ iht ihb => simp [Expr.liftLooseBVars, exprMentionsAny, iht, ihb]
    | letE t v b _ iht ihv ihb => simp [Expr.liftLooseBVars, exprMentionsAny, iht, ihv, ihb]
    | proj _ _ s ihs => simp [Expr.liftLooseBVars, exprMentionsAny, ihs]
  intro B
  induction B with
  | bvar i =>
    intro j _
    simp only [Core.instShift, Expr.instantiate1Lift]
    split
    · rw [hlift]; exact hV
    · split <;> rfl
  | fvar _ _ | sort _ | lit _ => intro _ _; rfl
  | const _ _ => intro _ hB; exact hB
  | app f a ihf iha =>
    intro j hB
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hB
    simp only [Core.instShift, Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨ihf j hB.1, iha j hB.2⟩
  | lam t b _ iht ihb =>
    intro j hB
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hB
    simp only [Core.instShift, Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨iht j hB.1, ihb (j + 1) hB.2⟩
  | forallE t b _ iht ihb =>
    intro j hB
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hB
    simp only [Core.instShift, Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨iht j hB.1, ihb (j + 1) hB.2⟩
  | letE t v b _ iht ihv ihb =>
    intro j hB
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hB
    simp only [Core.instShift, Expr.instantiate1Lift, exprMentionsAny, Bool.or_eq_false_iff]
    exact ⟨⟨iht j hB.1.1, ihv j hB.1.2⟩, ihb (j + 1) hB.2⟩
  | proj _ _ s ihs =>
    intro j hB
    exact ihs j hB

private theorem expr_mentions_block_zero_any_staged_go {cS : Core.ScopedCtx} {names : List (Key .anon)}
    {calls : List (Call F)} {blocks : SV} {hStart : Heap F}
    (hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h h' : Heap F},
      cS.κ (ixAddr a) ≠ Core.unresolvedKey →
      Heap.Extends hStart h →
      Bytes.RepAddressRef addrTy h a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h (.field 0) h' →
      names.contains (cS.κ (ixAddr a)) = false)
    {d k : Nat} {Γ : Nat → KExpr} {E : KExpr} {pe : SV} {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hext : Heap.Extends hStart h)
    (hE : Core.Tm cS.κ d Γ h k E pe)
    (ev : ObsFn W "KernelCheck::expr_mentions_block" [pe, blocks] h (.field 0) h' cs) :
    exprMentionsAny names E = false := by
  match Obs.«KernelCheck::expr_mentions_block».obs ev with
  | .BVar (ld12 := ld) .. =>
    cases hE with
    | bvarLocal _ _ _ => rfl
    | bvarFree _ _ _ _ => rfl
    | sort cell _ _ | const cell _ _ _ | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _
    | letE cell _ _ _ | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
      rw [Core.loadValue_enum_cell cell] at ld; simp at ld
  | .Srt (ld12 := ld) .. =>
    cases hE with
    | sort _ _ _ => rfl
    | bvarLocal cell _ _ | bvarFree cell _ _ _ | const cell _ _ _ | app cell _ _
    | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | litNat cell _ _
    | litStr cell _ _ | proj cell _ _ =>
      rw [Core.loadValue_enum_cell cell] at ld; simp at ld
  | .Lit (ld12 := ld) .. =>
    cases hE with
    | litNat _ _ _ | litStr _ _ _ => rfl
    | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
    | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _ | proj cell _ _ =>
      rw [Core.loadValue_enum_cell cell] at ld; simp at ld
  | .Const (ld12 := ld) (ev68 := ev_peer) (hc85 := hc) .. =>
    obtain ⟨a, _, _, rfl, hne, ha, _, _⟩ := tm_const_resolved_of_load hE ld
    exact hcaddrNotMem hne hext ha
      ⟨_, ev_peer, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
  | .App_n1 (he138 := hr) .. | .Lam_n1 (he226 := hr) .. | .Forall_n1 (he314 := hr) ..
  | .Let_n1 (he401 := hr) .. | .Let_other_n1 (he443 := hr) .. =>
    exact nomatch hr
  | .App_other (ld12 := ld) (ev117 := ev1) (hne141 := hne1) (ev150 := ev2) (hc167 := hc) .. =>
    obtain ⟨Ef, Ea, rfl, hf, ha⟩ := hE.app_of_load ld
    rcases Decl.expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have h1 := expr_mentions_block_zero_any_staged_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) hext hf ev1
      have h2 := expr_mentions_block_zero_any_staged_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
        (ha.mono ev1.heap_extends) ev2
      simp [exprMentionsAny, h1, h2]
    · exact absurd hv1 hne1
  | .Lam_other (ld12 := ld) (ev205 := ev1) (hne229 := hne1) (ev238 := ev2) (hc255 := hc) .. =>
    obtain ⟨Et, Eb, _, rfl, ht, hb, _⟩ := hE.lam_of_load ld
    rcases Decl.expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have h1 := expr_mentions_block_zero_any_staged_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) hext ht ev1
      have h2 := expr_mentions_block_zero_any_staged_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
        (hb.mono ev1.heap_extends) ev2
      simp [exprMentionsAny, h1, h2]
    · exact absurd hv1 hne1
  | .Forall_other (ld12 := ld) (ev293 := ev1) (hne317 := hne1) (ev326 := ev2) (hc343 := hc) .. =>
    obtain ⟨Et, Eb, _, rfl, ht, hb, _⟩ := hE.forallE_of_load ld
    rcases Decl.expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have h1 := expr_mentions_block_zero_any_staged_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) hext ht ev1
      have h2 := expr_mentions_block_zero_any_staged_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
        (hb.mono ev1.heap_extends) ev2
      simp [exprMentionsAny, h1, h2]
    · exact absurd hv1 hne1
  | .Let_other_other (ld12 := ld) (ev380 := ev1) (ev422 := ev2) (hne446 := hne2)
      (ev455 := ev3) (hc472 := hc) .. =>
    obtain ⟨_, Ev, Eb, rfl, _, hv, hb⟩ := hE.letE_of_load ld
    rcases Decl.expr_mentions_block_ret_bit ev2 with hv2_0 | hv2_1
    · rw [hv2_0] at ev2
      have h2 := expr_mentions_block_zero_any_staged_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) (hext.trans ev1.heap_extends)
        (hv.mono ev1.heap_extends) ev2
      have h3 := expr_mentions_block_zero_any_staged_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx]))
        (hext.trans (ev1.heap_extends.trans ev2.heap_extends))
        (hb.mono (ev1.heap_extends.trans ev2.heap_extends)) ev3
      exact exprMentionsAny_instShift_false_u names Ev h2 Eb 0 h3
    · exact absurd hv2_1 hne2
  | .Proj (ld12 := ld) (ev518 := ev_x) (hc535 := hc) .. =>
    cases hE with
    | proj cell _ re =>
      rw [Core.loadValue_enum_cell cell] at ld
      injection ld with hval
      injection hval with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨-, -, rfl⟩ := hargs
      simp only [exprMentionsAny]
      exact expr_mentions_block_zero_any_staged_go hcaddrNotMem
        (fun _ hx => hsub _ (by simp [hc, hx])) hext re ev_x
    | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
    | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
    | litNat cell _ _ | litStr cell _ _ =>
      rw [Core.loadValue_enum_cell cell] at ld; simp at ld
termination_by cs.length
decreasing_by all_goals (subst hc; simp <;> omega)

/-- `stagedOver`-compatible `expr_mentions_block = 0 → exprMentionsAny = false` using
`Core.Tm.const`'s `Resolved` instance (no `[cS.TableKeyed]`). -/
theorem expr_mentions_block_zero_any_staged {cS : Core.ScopedCtx} {names : List (Key .anon)}
    {calls : List (Call F)} {blocks : SV} {hStart : Heap F}
    (hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h h' : Heap F},
      cS.κ (ixAddr a) ≠ Core.unresolvedKey →
      Heap.Extends hStart h →
      Bytes.RepAddressRef addrTy h a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h (.field 0) h' →
      names.contains (cS.κ (ixAddr a)) = false)
    {d k : Nat} {Γ : Nat → KExpr} {E : KExpr} {pe : SV} {h h' : Heap F}
    (hext : Heap.Extends hStart h)
    (hE : Core.Tm cS.κ d Γ h k E pe)
    (hobs : ObservedIn calls "KernelCheck::expr_mentions_block" [pe, blocks] h (.field 0) h') :
    exprMentionsAny names E = false := by
  obtain ⟨_, ev, _, hin⟩ := hobs
  exact expr_mentions_block_zero_any_staged_go hcaddrNotMem hin hext hE ev

private theorem list_any_mentions_block_zero_any_staged_go {cS : Core.ScopedCtx}
    {names : List (Key .anon)} {calls : List (Call F)} {blocks : SV} {hStart : Heap F}
    (hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h h' : Heap F},
      cS.κ (ixAddr a) ≠ Core.unresolvedKey →
      Heap.Extends hStart h →
      Bytes.RepAddressRef addrTy h a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h (.field 0) h' →
      names.contains (cS.κ (ixAddr a)) = false)
    {d k : Nat} {Γ : Nat → KExpr} {Es : List KExpr} {pes : SV} {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hext : Heap.Extends hStart h)
    (hEs : RepList kexprListEnum (fun h₀ X p₀ => Core.Tm cS.κ d Γ h₀ k X p₀) h Es pes)
    (ev : ObsFn W "KernelCheck::list_any_mentions_block" [pes, blocks] h (.field 0) h' cs) :
    ∀ E ∈ Es, exprMentionsAny names E = false := by
  match Obs.«KernelCheck::list_any_mentions_block».obs ev with
  | .Nil (ld12 := ld) .. =>
    cases hEs with
    | nil _ => intro _ hm; nomatch hm
    | cons cell _ _ => rw [Core.loadValue_enum_cell cell] at ld; simp at ld
  | .Cons_n1 (he75 := hr) .. => exact nomatch hr
  | .Cons_other (ld12 := ld) (ev54 := ev_x) (hne78 := hne1) (ev87 := ev_rest) (hc104 := hc) .. =>
    cases hEs with
    | nil cell => rw [Core.loadValue_enum_cell cell] at ld; simp at ld
    | cons cell hx hrest =>
      rw [Core.loadValue_enum_cell cell] at ld
      injection ld with hval
      injection hval with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl⟩ := hargs
      rcases Decl.expr_mentions_block_ret_bit ev_x with hv0 | hv1
      · rw [hv0] at ev_x
        have h1 := expr_mentions_block_zero_any_staged_go hcaddrNotMem
          (fun _ hx' => hsub _ (by simp [hc, hx'])) hext hx ev_x
        have h2 := list_any_mentions_block_zero_any_staged_go hcaddrNotMem
          (fun _ hx' => hsub _ (by simp [hc, hx'])) (hext.trans ev_x.heap_extends)
          (repList_heapMono₂ kexprListEnum (fun _ _ _ _ e t => t.mono e) ev_x.heap_extends hrest)
          ev_rest
        intro E hE
        rcases List.mem_cons.mp hE with rfl | hE'
        · exact h1
        · exact h2 E hE'
      · exact absurd hv1 hne1
termination_by cs.length
decreasing_by subst hc; simp; omega

/-- `stagedOver`-compatible `list_any_mentions_block = 0` soundness (no `[cS.TableKeyed]`). -/
theorem list_any_mentions_block_zero_any_staged {cS : Core.ScopedCtx} {names : List (Key .anon)}
    {calls : List (Call F)} {blocks : SV} {hStart : Heap F}
    (hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h h' : Heap F},
      cS.κ (ixAddr a) ≠ Core.unresolvedKey →
      Heap.Extends hStart h →
      Bytes.RepAddressRef addrTy h a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h (.field 0) h' →
      names.contains (cS.κ (ixAddr a)) = false)
    {d k : Nat} {Γ : Nat → KExpr} {Es : List KExpr} {pes : SV} {h h' : Heap F}
    (hext : Heap.Extends hStart h)
    (hEs : RepList kexprListEnum (fun h₀ X p₀ => Core.Tm cS.κ d Γ h₀ k X p₀) h Es pes)
    (hobs : ObservedIn calls "KernelCheck::list_any_mentions_block" [pes, blocks] h (.field 0) h') :
    ∀ E ∈ Es, exprMentionsAny names E = false := by
  obtain ⟨_, ev, _, hin⟩ := hobs
  exact list_any_mentions_block_zero_any_staged_go hcaddrNotMem hin hext hEs ev

/-- `stagedOver`-compatible `BlockPeerMeta` constructor (no `[cS₁.TableKeyed]`). -/
theorem blockPeerMeta_staged
    {cS₁ : Core.ScopedCtx} {env : Env .anon}
    {calls : List (Call F)} {b₀ bRec : Bytes.Address} {ptr : SV}
    {data : List Declared.Member} {es : List Declared.Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (hkey : StagedKeying cS₁)
    (hInd : BlockIndsRunJ rulesJ env p₀ isRec cS₁.env cvTas p₁)
    (hreads : Declared.ReadsBlock calls cS₁.t cS₁.E b₀ bRec ptr data es)
    (hstore : LoadedReads.RunStore calls cS₁.E)
    (hnd : p₀.memberNames.Nodup)
    (hctx : blockNestCtx (m := CheckM .anon) p₁ cvTas cS₁.env.find? = .ok (ctx, holes))
    (hdataMem : data.map Declared.Member.key = p₁.memberNames)
    (hdataRaw : ∀ j (hj : j < data.length),
      (data[j]'hj).raw.params = p₁.nP ∧
      ∀ ms, p₁.members[j]? = some ms → (data[j]'hj).raw.indices = ms.nIdx)
    (hsmall : ∀ ms ∈ p₁.members, p₁.nP + ms.nIdx < 18446744069414584321)
    (hprojRec : ∀ j < p₁.memberNames.length,
      ∃ cm : Ixon.Constant, Ix.Cert.recordAt cS₁.E (iprjAddr (ixAddr b₀) j) = some cm ∧
        cm.info = .iPrj ⟨j.toUInt64, ixAddr b₀⟩ ∧
        Ingress.ConstantTablesValid cm)
    (hmemLt : p₁.memberNames.length < UInt64.size)
    (hprojUnique : ∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
      m < p₁.memberNames.length →
      Ix.Cert.recordAt cS₁.E (ixAddr a) = some cm →
      Ingress.ConstantTablesValid cm →
      cm.info = .iPrj ⟨m.toUInt64, ixAddr b₀⟩ →
      ixAddr a = iprjAddr (ixAddr b₀) m) :
    BlockPeerMeta cS₁ ctx b₀ := by
  obtain ⟨hctxNames, hctxNP, _, _, hctxFind⟩ := blockNestCtx_fields hctx
  obtain ⟨henv₁, -, hnT, -⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨hlenCv, hmem₁, hnP₁, _, hform⟩ := front_blockIndsRunJ_formers hInd
  obtain ⟨source, members, first, inds, _, _, _, _, _, _, rows,
    howner, hmuts, _, horder, _, _, _, _, _, _, _, _, _, _, hdeclMem, _, _, _, _, _⟩ := hreads
  have hndCv : (cvTas.map (·.name)).Nodup := by rw [hnT]; exact hnd
  have hlenMembers : p₁.members.length = p₀.members.length := by
    have := congrArg List.length hmem₁; simpa using this
  have hlenNames : p₁.memberNames.length = p₁.members.length := by
    simp [BlockShape.memberNames]
  have hlenData : data.length = p₁.memberNames.length := by
    have := congrArg List.length hdataMem; simpa using this
  have hlenInds : inds.length = data.length := by
    have hraw := hdeclMem.rawRows.1
    have := congrArg List.length hraw
    simpa using this.symm
  have hlenMuts : members.size = inds.length := by
    have := congrArg List.length horder
    simpa [Array.length_toList] using this
  have hmemKeyAt : ∀ j (hj : j < p₁.memberNames.length),
      p₁.memberNames[j]'hj = Core.keyOf cS₁.t (iprjAddr (ixAddr b₀) j) ∧
      ∃ ind : Ixon.Inductive,
        members[j]? = some (.indc ind) ∧
        ind.params.toNat = p₁.nP ∧
        ∀ ms, p₁.members[j]? = some ms → ind.indices.toNat = ms.nIdx := by
    intro j hj
    have hjInds : j < inds.length := by omega
    obtain ⟨ind, hind⟩ : ∃ ind, inds[j]? = some ind :=
      ⟨inds[j]'hjInds, List.getElem?_eq_getElem hjInds⟩
    obtain ⟨ty, xs, hdataJ, _, _⟩ := hdeclMem.atMember hind
    simp only [Nat.zero_add] at hdataJ
    have hkeyAt : p₁.memberNames[j]? = some (data[j]'(by omega)).key := by
      have := congrArg (fun l => l[j]?) hdataMem
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some] at this
      exact this.symm
    have hdataEq : data[j]'(by omega) = Declared.fromRecord cS₁.t (ixAddr b₀) j ind ty xs := by
      rw [List.getElem?_eq_getElem (by omega)] at hdataJ
      exact Option.some.inj hdataJ
    have hkeyEq : p₁.memberNames[j]'hj = Core.keyOf cS₁.t (iprjAddr (ixAddr b₀) j) := by
      rw [List.getElem?_eq_getElem hj] at hkeyAt
      have h1 := Option.some.inj hkeyAt
      rw [h1, hdataEq, Declared.fromRecord]
      rfl
    have hmutAt : members[j]? = some (.indc ind) := by
      rw [← Array.getElem?_toList, horder, List.getElem?_map, hind, Option.map_some]
    have hrawAt := hdataRaw j (by omega)
    rw [hdataEq, Declared.fromRecord, Ix.Kernel.Reader.indRecordOf] at hrawAt
    exact ⟨hkeyEq, ind, hmutAt, hrawAt.1, fun ms hms => hrawAt.2 ms hms⟩
  have hfindMemAt : ∀ j (hj : j < p₁.memberNames.length),
      ∃ cv caps,
        cS₁.env.find? (p₁.memberNames[j]'hj) = some (.indInfo cv caps) ∧
        cS₁.κ (iprjAddr (ixAddr b₀) j) = p₁.memberNames[j]'hj ∧
        cv.type.piBinders.1.length = p₁.nP + (p₁.members[j]'(by omega)).nIdx := by
    intro j hj
    have hj0 : j < p₀.members.length := by omega
    obtain ⟨_, cvTa, s, hcvj, _, _, _, _, bs, hstrip⟩ :=
      hform j (p₀.members[j]'hj0) (List.getElem?_eq_getElem hj0)
    have hcvMem : cvTa ∈ cvTas := List.mem_of_getElem? hcvj
    obtain ⟨caps, hfind⟩ := front_consBlockInds_find?_mem (p₁ := p₁) (isRec := isRec) (i := 0)
      (env := env) hndCv hcvMem
    have hnameEq : p₁.memberNames[j]'hj = cvTa.name := by
      have hmapAt := congrArg (fun l => l[j]?) hnT
      rw [List.getElem?_map, hcvj, Option.map_some] at hmapAt
      have hp1 : p₁.memberNames[j]? = some cvTa.name := by
        simpa [BlockShape.memberNames, hmem₁] using hmapAt.symm
      rw [List.getElem?_eq_getElem hj] at hp1
      exact Option.some.inj hp1
    have hnIdxEq : (p₀.members[j]'hj0).nIdx = (p₁.members[j]'(by omega)).nIdx := by
      have h1 := congrArg (fun l => l[j]?) hmem₁
      simp only [List.getElem?_eq_getElem hj0,
        List.getElem?_eq_getElem (by omega : j < p₁.members.length), Option.some.injEq] at h1
      exact congrArg MemberShape.nIdx h1.symm
    have hfind' : cS₁.env.find? (p₁.memberNames[j]'hj) = some (.indInfo cvTa caps) := by
      rw [hnameEq, henv₁]; exact hfind
    obtain ⟨hkeyEq, _⟩ := hmemKeyAt j hj
    have hκAt : cS₁.κ (iprjAddr (ixAddr b₀) j) = p₁.memberNames[j]'hj := by
      rw [hkeyEq]
      exact hkey.key_of_find (iprjAddr (ixAddr b₀) j) (.indInfo cvTa caps) (hkeyEq ▸ hfind')
    exact ⟨cvTa, caps, hfind', hκAt, by rw [piBinders_length_of_stripPis_sort hstrip, hnP₁, hnIdxEq]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a cm hrec
    have hro := (hstore.recordOf_eq_recordAt a).trans hrec
    unfold IxVM.Consistency.recordOf at hro
    cases hget : cS₁.E.consts.get? a with
    | none => rw [hget] at hro; cases hro
    | some lc =>
      rw [hget] at hro
      simp only [Option.bind_some] at hro
      cases hde : Ixon.deConstantExact lc.rawBytes with
      | error _ => rw [hde] at hro; cases hro
      | ok c' =>
        rw [hde] at hro
        cases Option.some.inj hro
        exact ⟨lc, rfl, hde⟩
  · have hrecB : Ix.Cert.recordAt cS₁.E (ixAddr b₀) = some source := by
      rw [← hstore.recordOf_eq_recordAt]; exact howner
    exact ⟨source, members, hrecB, hmuts, by rw [hctxNames]; omega⟩
  · intro n hn
    rw [hctxNames] at hn
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hn
    obtain ⟨cv, caps, hfind, hκAt, _⟩ := hfindMemAt j hj
    obtain ⟨cm, hrec, hinfo, htv⟩ := hprojRec j hj
    have hj64 : j.toUInt64.toNat = j := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.lt_trans hj hmemLt)
    exact ⟨iprjAddr (ixAddr b₀) j, cm, cv, caps, j.toUInt64, hκAt.symm, hfind, hrec, hinfo, htv,
      by rw [hctxNames, hj64]; exact hj⟩
  · intro a cm m hmCtx hrec htv hinfo
    have hm : m < p₁.memberNames.length := by rw [← hctxNames]; exact hmCtx
    have haEq := hprojUnique a cm m hm hrec htv hinfo
    obtain ⟨_, ind, hmutAt, hnpEq, hnIdxEq⟩ := hmemKeyAt m hm
    obtain ⟨cv, caps, hfind, hκAt, hpiLen⟩ := hfindMemAt m hm
    have hrecB : Ix.Cert.recordAt cS₁.E (ixAddr b₀) = some source := by
      rw [← hstore.recordOf_eq_recordAt]; exact howner
    have hmsAt : p₁.members[m]? = some (p₁.members[m]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    have hnameAt : ctx.names[m]'hmCtx = cS₁.κ (ixAddr a) := by
      have : ctx.names[m]'hmCtx = p₁.memberNames[m]'hm := by simp [hctxNames]
      rw [this, haEq, hκAt]
    have harity : ctx.nP + ind.indices.toNat = nestArity ctx (cS₁.κ (ixAddr a)) := by
      unfold nestArity
      rw [hctxFind, ← hnameAt, show ctx.names[m]'hmCtx = p₁.memberNames[m]'hm by simp [hctxNames],
        hfind]
      dsimp only
      rw [hpiLen, hctxNP, hnIdxEq _ hmsAt]
    have hlt : ctx.nP + ind.indices.toNat < 18446744069414584321 := by
      rw [hctxNP, hnIdxEq _ hmsAt]
      exact hsmall (p₁.members[m]'(by omega)) (List.getElem_mem _)
    exact ⟨hmCtx, source, members, ind, hnameAt, hrecB, hmuts, hmutAt, hctxNP ▸ hnpEq, harity, hlt⟩

/-! ## Section 2: Unconditional `UniformOccs` Closure (No `hdepBnd`, No `hlvlsBnd`) -/

/-- Call-tracking trace of `KernelModeled::check_uniform_occs`: records `ObservedIn calls` on
`KernelCheck::assert_lvls_are_params` so `Bounded calls` discharges level-parameter boundedness
directly, while `UInt32::less_than_fields` plus `Bounded calls` (`HeapDescent < 2^39`) discharges
`depth < 2^32` without any external `hdepBnd` hypothesis. -/
inductive UniformOccsTraceIn (calls : List (Call F)) (members nl np : SV) :
    SV → SV → SV → Heap F → Heap F → Prop where
  | bvar {depth args e v h}
      (hload : loadValue h e = .ok (.construct kexprEnum "BVar" [v])) :
      UniformOccsTraceIn calls members nl np depth args e h h
  | srt {depth args e v h}
      (hload : loadValue h e = .ok (.construct kexprEnum "Srt" [v])) :
      UniformOccsTraceIn calls members nl np depth args e h h
  | lit {depth args e v h}
      (hload : loadValue h e = .ok (.construct kexprEnum "Lit" [v])) :
      UniformOccsTraceIn calls members nl np depth args e h h
  | constOther {depth args e addr us h h'}
      (hload : loadValue h e = .ok (.construct kexprEnum "Const" [addr, us]))
      (hnotMem : Observed "KernelCheck::addr_list_contains" [members, addr] h (.field 0) h') :
      UniformOccsTraceIn calls members nl np depth args e h h'
  | constMember {depth args e addr us vmem r₁ r₂ h h₁ h₂ h₃ h'}
      (hload : loadValue h e = .ok (.construct kexprEnum "Const" [addr, us]))
      (hmem : Observed "KernelCheck::addr_list_contains" [members, addr] h vmem h₁)
      (hvmem : vmem ≠ .field 0)
      (hge : Observed "UInt32::less_than_fields" [depth, np] h₁ (.field 0) h₂)
      (hlvls : ObservedIn calls "KernelCheck::assert_lvls_are_params" [us, nl, .field 0] h₂ r₁ h₃)
      (hbvars : Observed "KernelCheck::assert_occ_param_bvars" [args, np, depth, .field 0] h₃ r₂ h') :
      UniformOccsTraceIn calls members nl np depth args e h h'
  | app {depth args e f a h h₁ h₂ h₃ h'}
      (hload : loadValue h e = .ok (.construct kexprEnum "App" [f, a]))
      (hcons : h₁ = h ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Cons" [a, args]])
      (hf : UniformOccsTraceIn calls members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h.length) f h₁ h₂)
      (hnil : h₃ = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (ha : UniformOccsTraceIn calls members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length) a h₃ h') :
      UniformOccsTraceIn calls members nl np depth args e h h'
  | lam {depth args e t b bi depth' h h₁ h₂ h₃ h'}
      (hload : loadValue h e = .ok (.construct kexprEnum "Lam" [t, b, bi]))
      (hnil₁ : h₁ = h ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (ht : UniformOccsTraceIn calls members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h.length) t h₁ h₂)
      (hinc : Aiur.evalBinOp .add depth (.field 1) = .ok depth')
      (hnil₂ : h₃ = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (hb : UniformOccsTraceIn calls members nl np depth'
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length) b h₃ h') :
      UniformOccsTraceIn calls members nl np depth args e h h'
  | forallE {depth args e t b bi depth' h h₁ h₂ h₃ h'}
      (hload : loadValue h e = .ok (.construct kexprEnum "Forall" [t, b, bi]))
      (hnil₁ : h₁ = h ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (ht : UniformOccsTraceIn calls members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h.length) t h₁ h₂)
      (hinc : Aiur.evalBinOp .add depth (.field 1) = .ok depth')
      (hnil₂ : h₃ = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (hb : UniformOccsTraceIn calls members nl np depth'
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length) b h₃ h') :
      UniformOccsTraceIn calls members nl np depth args e h h'
  | letE {depth args e t v b depth' h h₁ h₂ h₃ h₄ h₅ h'}
      (hload : loadValue h e = .ok (.construct kexprEnum "Let" [t, v, b]))
      (hnil₁ : h₁ = h ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (ht : UniformOccsTraceIn calls members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h.length) t h₁ h₂)
      (hnil₂ : h₃ = h₂ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (hv : UniformOccsTraceIn calls members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₂.length) v h₃ h₄)
      (hinc : Aiur.evalBinOp .add depth (.field 1) = .ok depth')
      (hnil₃ : h₅ = h₄ ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (hb : UniformOccsTraceIn calls members nl np depth'
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h₄.length) b h₅ h') :
      UniformOccsTraceIn calls members nl np depth args e h h'
  | proj {depth args e s idx x h h₁ h'}
      (hload : loadValue h e = .ok (.construct kexprEnum "Proj" [s, idx, x]))
      (hnil : h₁ = h ++ [.construct Names.«Lists::Node<&KernelTypes::KExprNode>» "Nil" []])
      (hx : UniformOccsTraceIn calls members nl np depth
        (.ptr (.enum Names.«Lists::Node<&KernelTypes::KExprNode>») h.length) x h₁ h') :
      UniformOccsTraceIn calls members nl np depth args e h h'

theorem UniformOccsTraceIn.heap_extends {calls : List (Call F)} {members nl np depth args e : SV}
    {h h' : Heap F} (tr : UniformOccsTraceIn calls members nl np depth args e h h') :
    Heap.Extends h h' := by
  induction tr with
  | bvar _ | srt _ | lit _ => exact Heap.Extends.refl _
  | constOther _ hnotMem => exact hnotMem.heap_extends
  | constMember _ hmem _ hge hlvls hbvars =>
    exact hmem.heap_extends.trans (hge.heap_extends.trans (hlvls.heap_extends.trans hbvars.heap_extends))
  | app _ hcons _ hnil _ ihf iha =>
    exact (hcons ▸ Heap.Extends.snoc _ _).trans (ihf.trans ((hnil ▸ Heap.Extends.snoc _ _).trans iha))
  | lam _ hnil₁ _ _ hnil₂ _ iht ihb =>
    exact (hnil₁ ▸ Heap.Extends.snoc _ _).trans (iht.trans ((hnil₂ ▸ Heap.Extends.snoc _ _).trans ihb))
  | forallE _ hnil₁ _ _ hnil₂ _ iht ihb =>
    exact (hnil₁ ▸ Heap.Extends.snoc _ _).trans (iht.trans ((hnil₂ ▸ Heap.Extends.snoc _ _).trans ihb))
  | letE _ hnil₁ _ hnil₂ _ _ hnil₃ _ iht ihv ihb =>
    exact (hnil₁ ▸ Heap.Extends.snoc _ _).trans (iht.trans
      ((hnil₂ ▸ Heap.Extends.snoc _ _).trans (ihv.trans ((hnil₃ ▸ Heap.Extends.snoc _ _).trans ihb))))
  | proj _ hnil _ ihx =>
    exact (hnil ▸ Heap.Extends.snoc _ _).trans ihx

theorem UniformOccsTraceIn.toUniformOccsTrace {calls : List (Call F)} {members nl np depth args e : SV}
    {h h' : Heap F} (tr : UniformOccsTraceIn calls members nl np depth args e h h') :
    UniformOccsTrace members nl np depth args e h h' := by
  induction tr with
  | bvar hload => exact .bvar hload
  | srt hload => exact .srt hload
  | lit hload => exact .lit hload
  | constOther hload hnotMem => exact .constOther hload hnotMem
  | constMember hload hmem hvmem hge hlvls hbvars =>
    exact .constMember hload hmem hvmem hge hlvls.toObserved hbvars
  | app hload hcons _ hnil _ ihf iha => exact .app hload hcons ihf hnil iha
  | lam hload hnil₁ _ hinc hnil₂ _ iht ihb => exact .lam hload hnil₁ iht hinc hnil₂ ihb
  | forallE hload hnil₁ _ hinc hnil₂ _ iht ihb => exact .forallE hload hnil₁ iht hinc hnil₂ ihb
  | letE hload hnil₁ _ hnil₂ _ hinc hnil₃ _ iht ihv ihb =>
    exact .letE hload hnil₁ iht hnil₂ ihv hinc hnil₃ ihb
  | proj hload hnil _ ihx => exact .proj hload hnil ihx

theorem extract_check_uniform_occs_in {calls : List (Call F)} {e members nl np depth args r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (ev : ObsFn W "KernelModeled::check_uniform_occs" [e, members, nl, np, depth, args] h r h' cs) :
    UniformOccsTraceIn calls members nl np depth args e h h' := by
  match Obs.«KernelModeled::check_uniform_occs».obs ev with
  | .BVar _ hload _ hh' _ => subst hh'; exact .bvar hload
  | .Srt _ hload _ hh' _ => subst hh'; exact .srt hload
  | .Lit _ hload _ hh' _ => subst hh'; exact .lit hload
  | .Const_n0 _ _ _ _ hload hnotMem _ hh' _ => subst hh'; exact .constOther hload ⟨_, hnotMem⟩
  | .Const_other _ _ _ _ _ _ _ _ _ _ _ _ hload hmem hvmem hlt hlt0 hlvls hbvars hc =>
    rw [hlt0] at hlt
    exact .constMember hload ⟨_, hmem⟩ hvmem ⟨_, hlt⟩
      ⟨_, hlvls, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩
      ⟨_, hbvars⟩
  | .App _ _ _ _ _ _ _ _ hload hcons hf hnil ha hc =>
    exact .app hload hcons
      (extract_check_uniform_occs_in (fun _ hx => hsub _ (by simp [hc, hx])) hf)
      hnil
      (extract_check_uniform_occs_in (fun _ hx => hsub _ (by simp [hc, hx])) ha)
  | .Lam _ _ _ _ _ _ _ _ _ _ hload hnil₁ ht hinc hnil₂ hb hc =>
    exact .lam hload hnil₁
      (extract_check_uniform_occs_in (fun _ hx => hsub _ (by simp [hc, hx])) ht)
      hinc hnil₂
      (extract_check_uniform_occs_in (fun _ hx => hsub _ (by simp [hc, hx])) hb)
  | .Forall _ _ _ _ _ _ _ _ _ _ hload hnil₁ ht hinc hnil₂ hb hc =>
    exact .forallE hload hnil₁
      (extract_check_uniform_occs_in (fun _ hx => hsub _ (by simp [hc, hx])) ht)
      hinc hnil₂
      (extract_check_uniform_occs_in (fun _ hx => hsub _ (by simp [hc, hx])) hb)
  | .Let _ _ _ _ _ _ _ _ _ _ _ _ _ _ hload hnil₁ ht hnil₂ hv hinc hnil₃ hb hc =>
    exact .letE hload hnil₁
      (extract_check_uniform_occs_in (fun _ hx => hsub _ (by simp [hc, hx])) ht)
      hnil₂
      (extract_check_uniform_occs_in (fun _ hx => hsub _ (by simp [hc, hx])) hv)
      hinc hnil₃
      (extract_check_uniform_occs_in (fun _ hx => hsub _ (by simp [hc, hx])) hb)
  | .Proj _ _ _ _ _ hload hnil hx hc =>
    exact .proj hload hnil
      (extract_check_uniform_occs_in (fun _ hx' => hsub _ (by simp [hc, hx'])) hx)
termination_by cs.length
decreasing_by
  all_goals (subst hc; simp only [List.length_cons, List.length_append]; omega)

private theorem instListAt_bvar_closed_u (vs : List (Expr .anon))
    (hclosed : ∀ v ∈ vs, v.looseBVarsBounded 0 = true) :
    ∀ (k j : Nat) (hj : j < vs.length),
      instListAt vs k (.bvar (vs.length + k - 1 - j)) = vs[j]'hj := by
  have hinstClosed : ∀ (e val : Expr .anon) (d : Nat),
      e.looseBVarsBounded d = true → e.instantiate1 val d = e := by
    intro e val
    induction e with
    | bvar i =>
      intro d h
      simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
      simp only [Expr.instantiate1]
      split
      · omega
      · split <;> [omega; rfl]
    | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
    | app f a ihf iha =>
      intro d h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
      simp [Expr.instantiate1, ihf d h.1, iha d h.2]
    | lam t b _ iht ihb =>
      intro d h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
      simp [Expr.instantiate1, iht d h.1, ihb (d + 1) h.2]
    | forallE t b _ iht ihb =>
      intro d h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
      simp [Expr.instantiate1, iht d h.1, ihb (d + 1) h.2]
    | letE t v b _ iht ihv ihb =>
      intro d h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
      simp [Expr.instantiate1, iht d h.1.1, ihv d h.1.2, ihb (d + 1) h.2]
    | proj _ _ s ihs => intro d h; simp [Expr.instantiate1, ihs d h]
  have hmono : ∀ (e : Expr .anon) {d₁ d₂ : Nat}, d₁ ≤ d₂ →
      e.looseBVarsBounded d₁ = true → e.looseBVarsBounded d₂ = true := by
    intro e
    induction e with
    | bvar i => intro d₁ d₂ hle h; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h ⊢; omega
    | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _ _; rfl
    | app f a ihf iha =>
      intro d₁ d₂ hle h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
      exact ⟨ihf hle h.1, iha hle h.2⟩
    | lam t b _ iht ihb =>
      intro d₁ d₂ hle h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
      exact ⟨iht hle h.1, ihb (by omega) h.2⟩
    | forallE t b _ iht ihb =>
      intro d₁ d₂ hle h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
      exact ⟨iht hle h.1, ihb (by omega) h.2⟩
    | letE t v b _ iht ihv ihb =>
      intro d₁ d₂ hle h; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h ⊢
      exact ⟨⟨iht hle h.1.1, ihv hle h.1.2⟩, ihb (by omega) h.2⟩
    | proj _ _ s ihs => intro d₁ d₂ hle h; exact ihs hle h
  have hinstListClosed : ∀ (xs : List (Expr .anon)) (k : Nat) (e : Expr .anon),
      e.looseBVarsBounded k = true → instListAt xs k e = e := by
    intro xs
    induction xs with
    | nil => intro _ _ _; rfl
    | cons x xs ih =>
      intro k e he
      simp only [instListAt, hinstClosed e x (k + xs.length) (hmono e (Nat.le_add_right _ _) he)]
      exact ih k e he
  induction vs with
  | nil => intro _ _ hj; cases hj
  | cons v vs ih =>
    intro k j hj
    cases j with
    | zero =>
      simp only [List.length_cons, instListAt, Expr.instantiate1, List.getElem_cons_zero]
      have heq : vs.length + 1 + k - 1 - 0 = k + vs.length := by omega
      rw [heq, ite_eq_left rfl]
      exact hinstListClosed vs k v (hmono v (Nat.zero_le k) (hclosed v List.mem_cons_self))
    | succ j' =>
      simp only [List.length_cons] at hj
      simp only [List.length_cons, instListAt, Expr.instantiate1, List.getElem_cons_succ]
      have hne : vs.length + 1 + k - 1 - (j' + 1) ≠ k + vs.length := by omega
      have hlt : ¬ (vs.length + 1 + k - 1 - (j' + 1) > k + vs.length) := by omega
      rw [ite_eq_right hne, ite_eq_right hlt]
      have hidx : vs.length + 1 + k - 1 - (j' + 1) = vs.length + k - 1 - j' := by omega
      rw [hidx]
      exact ih (fun w hw => hclosed w (List.mem_cons_of_mem _ hw)) k j' (by omega)

private theorem mkAppN_append_u : ∀ (f : Expr .anon) (xs ys : List (Expr .anon)),
    Expr.mkAppN f (xs ++ ys) = Expr.mkAppN (Expr.mkAppN f xs) ys
  | _, [], _ => rfl
  | f, x :: xs, ys => mkAppN_append_u (.app f x) xs ys

private theorem instListAt_const_u (vs : List (Expr .anon)) (k : Nat) (c : Key .anon) (us : List Level) :
    instListAt vs k (.const c us) = .const c us := by
  induction vs with | nil => rfl | cons _ _ ih => exact ih

private theorem instListAt_sort_u (vs : List (Expr .anon)) (k : Nat) (u : Level) :
    instListAt vs k (.sort u) = .sort u := by
  induction vs with | nil => rfl | cons _ _ ih => exact ih

private theorem instListAt_lit_u (vs : List (Expr .anon)) (k : Nat) (l : Literal) :
    instListAt vs k (.lit l) = .lit l := by
  induction vs with | nil => rfl | cons _ _ ih => exact ih

private theorem instListAt_fvar_u (vs : List (Expr .anon)) (k : Nat) (i : Nat) (t : Expr .anon) :
    instListAt vs k (.fvar i t) = .fvar i t := by
  induction vs with | nil => rfl | cons _ _ ih => exact ih

private theorem instListAt_app_u (vs : List (Expr .anon)) (k : Nat) (f a : Expr .anon) :
    instListAt vs k (.app f a) = .app (instListAt vs k f) (instListAt vs k a) := by
  induction vs generalizing f a with
  | nil => rfl
  | cons _ _ ih => simp only [instListAt, Expr.instantiate1, ih]

private theorem instListAt_lam_u (vs : List (Expr .anon)) (k : Nat) (t b : Expr .anon) (bm : BinderMeta) :
    instListAt vs k (.lam t b bm) = .lam (instListAt vs k t) (instListAt vs (k + 1) b) bm := by
  induction vs generalizing t b with
  | nil => rfl
  | cons _ _ ih => simp only [instListAt, Expr.instantiate1, ih, Nat.add_right_comm]

private theorem instListAt_forallE_u (vs : List (Expr .anon)) (k : Nat) (t b : Expr .anon) (bm : BinderMeta) :
    instListAt vs k (.forallE t b bm) = .forallE (instListAt vs k t) (instListAt vs (k + 1) b) bm := by
  induction vs generalizing t b with
  | nil => rfl
  | cons _ _ ih => simp only [instListAt, Expr.instantiate1, ih, Nat.add_right_comm]

private theorem instListAt_proj_u (vs : List (Expr .anon)) (k : Nat) (s : Key .anon) (i : Nat) (x : Expr .anon) :
    instListAt vs k (.proj s i x) = .proj s i (instListAt vs k x) := by
  induction vs generalizing x with
  | nil => rfl
  | cons _ _ ih => simp only [instListAt, Expr.instantiate1, ih]

private theorem nestOcc_zero_replaceApps_mkAppN_u {names : List (Key .anon)} {us : List Level} {nP : Nat} :
    ∀ {f : Expr .anon} {args : List (Expr .anon)},
      (f.replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false →
      (∀ a ∈ args, (a.replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false) →
      ((Expr.mkAppN f args).replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false
  | _, [], hf, _ => hf
  | f, a :: as, hf, hargs => by
    apply nestOcc_zero_replaceApps_mkAppN_u (f := .app f a) (args := as)
    · rw [Expr.replaceApps_app]
      cases hh : (Expr.app f a).appHole? (nestCanonSub names us nP) 0 nP with
      | some h =>
        obtain ⟨c', vs', hfc⟩ := Expr.appHole?_some hh
        unfold nestCanonSub at hfc
        split at hfc
        · obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hfc; rfl
        · cases hfc
      | none =>
        simp only [Expr.nestOcc, Bool.or_eq_false_iff]
        exact ⟨hf, hargs a List.mem_cons_self⟩
    · exact fun x hx => hargs x (List.mem_cons_of_mem _ hx)

private theorem phApp?_mkAppN_nestPhs_u (c : Key .anon) (us : List Level) :
    ∀ (n : Nat), (Expr.mkAppN (.const c us) (nestPhs n)).phApp? 0 n = some (c, us)
  | 0 => rfl
  | n + 1 => by
    have hsnoc : nestPhs (md := .anon) (n + 1) = nestPhs n ++ [.fvar n (.sort .zero)] := by
      simp [nestPhs, List.range_succ]
    rw [hsnoc, mkAppN_append_u]
    simp only [Expr.mkAppN, Expr.phApp?, Nat.zero_add, ↓reduceIte]
    exact phApp?_mkAppN_nestPhs_u c us n

private theorem replaceApps_mkAppN_member_hit_u {names : List (Key .anon)} {us : List Level}
    {nP : Nat} {c : Key .anon} (hc : c ∈ names) :
    ∃ m, ((Expr.mkAppN (.const c us) (nestPhs nP)).replaceApps (nestCanonSub names us nP) 0 nP) =
      .fvar (nP + m) (.sort .zero) := by
  obtain ⟨m, hm⟩ : ∃ m, names.findIdx? (· == c) = some m := by
    cases hf : names.findIdx? (· == c) with
    | some m => exact ⟨m, rfl⟩
    | none =>
      exfalso; have := List.findIdx?_eq_none_iff.mp hf c hc; simp at this
  refine ⟨m, ?_⟩
  have hhit : (Expr.mkAppN (.const c us) (nestPhs nP)).appHole? (nestCanonSub names us nP) 0 nP =
      some (.fvar (nP + m) (.sort .zero)) := by
    unfold Expr.appHole?; rw [phApp?_mkAppN_nestPhs_u]; simp [nestCanonSub, hm]
  cases nP with
  | zero =>
    simp only [nestPhs, List.range_zero, List.map_nil, Expr.mkAppN] at hhit ⊢
    rw [Expr.replaceApps_const, hhit]
  | succ k =>
    have hsnoc : nestPhs (md := .anon) (k + 1) = nestPhs k ++ [.fvar k (.sort .zero)] := by
      simp [nestPhs, List.range_succ]
    rw [hsnoc, mkAppN_append_u] at hhit ⊢
    simp only [Expr.mkAppN] at hhit ⊢
    rw [Expr.replaceApps_app, hhit]

private theorem assert_occ_param_bvars_spec_u {κ : _root_.Address → KKey} {Γ : Nat → KExpr}
    {nP depth : Nat} (hnP_lt : nP < 144115188075855872) (hnP_le : nP ≤ depth)
    (hdepth_lt : depth < 9223372036854775808) :
    ∀ (m i : Nat) {args : List KExpr} {pargs r : SV} {h h' : Heap F} {cs : List (Call F)},
      m + i = nP →
      RepList kexprListEnum (Decl.TmExact κ 0 Γ · depth) h args pargs →
      ObsFn Obs.W "KernelCheck::assert_occ_param_bvars"
        [pargs, .field (nP : F), .field (depth : F), .field (i : F)] h r h' cs →
      args.take m = (List.range m).map (fun t => .bvar (depth - 1 - (i + t)))
  | 0, i, _, _, _, _, _, _, hmi, _, ev => by
    match Obs.«KernelCheck::assert_occ_param_bvars».obs ev with
    | .n0 .. => simp
    | .other (op17 := op) (hne29 := hne) .. =>
      have hi : i = nP := by omega
      subst hi
      rw [Decl.evalBinOp_sub_nat (Nat.le_refl _) op, Nat.sub_self] at hne
      exact absurd rfl hne
  | m + 1, i, args, pargs, r, h, h', cs, hmi, hargs, ev => by
    match Obs.«KernelCheck::assert_occ_param_bvars».obs ev with
    | .n0 (op17 := op) .. =>
      have hsub : (.field ((0 : Nat) : F) : SV) = .field (((nP - i : Nat) : F)) := by
        simpa using Decl.evalBinOp_sub_nat (by omega : i ≤ nP) op
      have hval := congrArg (fun v => match v with | .field x => ZMod.val x | _ => 0) hsub
      dsimp only at hval
      rw [ZMod.val_natCast_of_lt (by decide : 0 < 18446744069414584321),
        ZMod.val_natCast_of_lt (by omega : nP - i < 18446744069414584321)] at hval
      omega
    | .other (ld44 := ld_cons) (ld73 := ld_bvar) (op127 := op_d1)
        (op119 := op_sub) (heq130 := hxj_eq) (op175 := op_add) (ev136 := ev_rec) .. =>
      cases hargs with
      | nil hnil => rw [Core.loadValue_enum_cell hnil] at ld_cons; simp at ld_cons
      | cons hcons ha hrest =>
        rw [Core.loadValue_enum_cell hcons] at ld_cons
        injection ld_cons with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨h1, h2⟩ := hxs
        rw [← h1] at ld_bvar; rw [← h2] at ev_rec
        obtain ⟨jf, rfl, hjf_lt, hcases⟩ := ha.bvar_of_load ld_bvar
        rcases hcases with ⟨_, rfl⟩ | ⟨_, hd, _⟩
        · rw [Decl.evalBinOp_sub_nat (by omega : 1 ≤ depth) op_d1] at op_sub
          rw [Decl.evalBinOp_sub_nat (by omega : i ≤ depth - 1) op_sub] at hxj_eq
          injection hxj_eq with hjf_eq
          have hmod : Aiur.Library.U32.Goldilocks.modulus = 18446744069414584321 := rfl
          have hj_val : ZMod.val jf = depth - 1 - i := by
            rw [hjf_eq]; exact ZMod.val_natCast_of_lt (by omega)
          rw [Decl.evalBinOp_add_one i op_add] at ev_rec
          have hrec := assert_occ_param_bvars_spec_u hnP_lt hnP_le hdepth_lt m (i + 1)
            (by omega) hrest ev_rec
          rw [hj_val, List.take_succ_cons, hrec, List.range_succ_eq_map]
          simp only [Nat.add_zero, List.cons.injEq, true_and, List.map_cons, List.map_map]
          refine List.map_congr_left fun t _ => ?_
          congr 1; omega
        · omega

private theorem inst_range_levelParams_u {lps : List LevelParam} {us : List Level}
    (hlps : lps = List.range lps.length) (hlen : us.length = lps.length) :
    ((List.range lps.length).map Level.param).map (Level.subst lps us) = us := by
  have hgo : ∀ (xs : List LevelParam) (ys : List Level) (k i : Nat),
      xs = (List.range xs.length).map (· + k) → (hyl : ys.length = xs.length) → (hi : i < xs.length) →
      Level.subst xs ys (.param (i + k)) = ys[i]'(by omega) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _ hi; cases hi
    | cons p ps ih =>
      intro ys k i hxs hyl hi
      cases ys with
      | nil => simp at hyl
      | cons y ys' =>
        have hlen' : ys'.length = ps.length := by simpa using hyl
        have hp : p = k := by
          have := congrArg List.head? hxs
          simp only [List.head?_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
            Nat.zero_add, Option.some.injEq] at this
          exact this
        have hps : ps = (List.range ps.length).map (· + (k + 1)) := by
          have := congrArg List.tail hxs
          simp only [List.tail_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
            List.map_map] at this
          calc ps = (List.range ps.length).map ((· + k) ∘ Nat.succ) := this
            _ = (List.range ps.length).map (· + (k + 1)) :=
              List.map_congr_left fun t _ => by simp only [Function.comp_apply]; omega
        subst hp
        cases i with
        | zero => simp only [Nat.zero_add, Level.subst, Level.subst.go, ↓reduceIte, List.getElem_cons_zero]
        | succ i' =>
          have hne : p ≠ i' + 1 + p := Nat.ne_of_lt (Nat.lt_add_of_pos_left (Nat.succ_pos i'))
          simp only [Level.subst, Level.subst.go, ite_eq_right hne, List.getElem_cons_succ]
          have hrec := ih ys' (p + 1) i' hps hlen' (Nat.lt_of_succ_lt_succ hi)
          have heq : i' + 1 + p = i' + (p + 1) := by omega
          rw [heq]; simpa [Level.subst] using hrec
  apply List.ext_getElem (by simp [hlen])
  intro i hi₁ hi₂
  simp only [List.getElem_map, List.getElem_range]
  simp only [List.length_map, List.length_range] at hi₁
  simpa using hgo lps us 0 i (by simpa using hlps) hlen hi₁

private theorem tmExact_load_cell_u {κ : _root_.Address → KKey} {d k : Nat} {Γ : Nat → KExpr}
    {h₀ h : Heap F} {E : KExpr} {p : SV} {ctor : String} {xs : List SV}
    (ext : Heap.Extends h₀ h)
    (hE₀ : Decl.TmExact κ d Γ h₀ k E p)
    (hld : loadValue h p = .ok (.construct kexprEnum ctor xs)) :
    ∃ loc, p = .ptr (.enum kexprEnum) loc ∧
      h₀[loc]? = some (.construct kexprEnum ctor xs) := by
  cases hE₀ with
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
    have hcell := ext.getElem?_eq cell
    have hld' := Core.loadValue_enum_cell hcell
    rw [hld'] at hld; injection hld with hv
    exact ⟨_, rfl, by rw [cell, hv]⟩

private theorem tmExact_heapDescent_zero_u {κ : _root_.Address → KKey} {d k : Nat} {Γ : Nat → KExpr}
    {h₀ : Heap F} {E : KExpr} {p : SV}
    (hE₀ : Decl.TmExact κ d Γ h₀ k E p) :
    RomBound.HeapDescent h₀ (.enum kexprEnum) p 0 := by
  cases hE₀ with
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
    exact .here cell (by simp)

private theorem tmExact_heapDescent_child_u {κ : _root_.Address → KKey} {d k : Nat} {Γ : Nat → KExpr}
    {h₀ h : Heap F} {E : KExpr} {p child : SV} {ctor : String} {xs : List SV} {n : Nat}
    (ext : Heap.Extends h₀ h)
    (hE₀ : Decl.TmExact κ d Γ h₀ k E p)
    (hld : loadValue h p = .ok (.construct kexprEnum ctor xs))
    (hmem : child ∈ xs)
    (hdesc : RomBound.HeapDescent h₀ (.enum kexprEnum) child n) :
    RomBound.HeapDescent h₀ (.enum kexprEnum) p (n + 1) := by
  obtain ⟨loc, rfl, hcell⟩ := tmExact_load_cell_u ext hE₀ hld
  exact .down hcell (by simp) (by simpa [RomBound.cellArgs] using hmem) hdesc

private theorem tmExact_load_down_u {κ : _root_.Address → KKey} {d k : Nat} {Γ : Nat → KExpr}
    {h₀ h : Heap F} {E : KExpr} {p : SV} {ctor : String} {xs : List SV}
    (ext : Heap.Extends h₀ h)
    (hE₀ : Decl.TmExact κ d Γ h₀ k E p)
    (hld : loadValue h p = .ok (.construct kexprEnum ctor xs)) :
    loadValue h₀ p = .ok (.construct kexprEnum ctor xs) := by
  obtain ⟨loc, rfl, hcell⟩ := tmExact_load_cell_u ext hE₀ hld
  exact Core.loadValue_enum_cell hcell

private theorem nestOcc_zero_replaceApps_instantiate1Lift_u {names : List (Key .anon)}
    {us : List Level} {nP : Nat} {v : Expr .anon}
    (hv : (v.replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false) :
    ∀ (e : Expr .anon) (k : Nat),
      (e.replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false →
      ((e.instantiate1Lift v k).replaceApps (nestCanonSub names us nP) 0 nP).nestOcc names 0 0 = false := by
  have hphLift : ∀ (n c : Nat) (e : Expr .anon) (k' m' : Nat),
      (e.liftLooseBVars n c).phApp? k' m' = e.phApp? k' m' := by
    intro n c e
    induction e with
    | bvar _ =>
      intro k' m'
      simp only [Expr.liftLooseBVars]
      split <;> cases m' <;> rfl
    | fvar _ _ | sort _ | lit _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | proj _ _ _ =>
      intro k' m'; cases m' <;> rfl
    | const _ _ => intro k' m'; cases m' <;> rfl
    | app f a ihf _ =>
      intro k' m'
      cases m' with
      | zero => simp [Expr.liftLooseBVars, Expr.phApp?]
      | succ m'' =>
        cases a with
        | fvar i _ => simp only [Expr.liftLooseBVars, Expr.phApp?]; split <;> [exact ihf k' m''; rfl]
        | bvar _ =>
          simp only [Expr.liftLooseBVars]; split <;> rfl
        | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ => rfl
  have hrepLift : ∀ (n c : Nat) (e : Expr .anon),
      (e.liftLooseBVars n c).replaceApps (nestCanonSub names us nP) 0 nP =
        (e.replaceApps (nestCanonSub names us nP) 0 nP).liftLooseBVars n c := by
    intro n c e
    induction e generalizing c with
    | bvar i => simp only [Expr.liftLooseBVars, Expr.replaceApps]; split <;> rfl
    | fvar _ _ | sort _ | lit _ => rfl
    | const k0 us0 =>
      rw [Expr.liftLooseBVars, Expr.replaceApps_const]
      unfold Expr.appHole?
      cases hp : (Expr.const k0 us0).phApp? 0 nP with
      | none => rfl
      | some q =>
        simp only [Option.bind_some]
        cases hf : nestCanonSub names us nP q.1 q.2 with
        | none => rfl
        | some h =>
          unfold nestCanonSub at hf
          split at hf
          · obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hf; rfl
          · cases hf
    | app f a ihf iha =>
      rw [Expr.liftLooseBVars, Expr.replaceApps_app, Expr.replaceApps_app]
      have hph : ((Expr.app f a).liftLooseBVars n c).appHole? (nestCanonSub names us nP) 0 nP =
          (Expr.app f a).appHole? (nestCanonSub names us nP) 0 nP := by
        unfold Expr.appHole?; rw [hphLift]
      rw [Expr.liftLooseBVars] at hph
      rw [hph]
      cases hh : (Expr.app f a).appHole? (nestCanonSub names us nP) 0 nP with
      | none => simp only [Expr.liftLooseBVars, ihf c, iha c]
      | some h =>
        obtain ⟨c', vs', hfc⟩ := Expr.appHole?_some hh
        unfold nestCanonSub at hfc
        split at hfc
        · obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hfc; rfl
        · cases hfc
    | lam t b _ iht ihb => simp [Expr.liftLooseBVars, Expr.replaceApps, iht, ihb]
    | forallE t b _ iht ihb => simp [Expr.liftLooseBVars, Expr.replaceApps, iht, ihb]
    | letE t u b _ iht ihu ihb => simp [Expr.liftLooseBVars, Expr.replaceApps, iht, ihu, ihb]
    | proj _ _ s ihs => simp [Expr.liftLooseBVars, Expr.replaceApps, ihs]
  have hnestLift : ∀ (n c : Nat) (e : Expr .anon),
      (e.liftLooseBVars n c).nestOcc names 0 0 = e.nestOcc names 0 0 := by
    intro n c e
    induction e generalizing c with
    | bvar _ => simp only [Expr.liftLooseBVars]; split <;> rfl
    | fvar _ _ | sort _ | const _ _ | lit _ => rfl
    | app f a ihf iha => simp [Expr.liftLooseBVars, Expr.nestOcc, ihf, iha]
    | lam t b _ iht ihb => simp [Expr.liftLooseBVars, Expr.nestOcc, iht, ihb]
    | forallE t b _ iht ihb => simp [Expr.liftLooseBVars, Expr.nestOcc, iht, ihb]
    | letE t u b _ iht ihu ihb => simp [Expr.liftLooseBVars, Expr.nestOcc, iht, ihu, ihb]
    | proj _ _ s ihs => simp [Expr.liftLooseBVars, Expr.nestOcc, ihs]
  have hphInst : ∀ (e : Expr .anon) (k k' m' : Nat) (q : Key .anon × List Level),
      e.phApp? k' m' = some q → (e.instantiate1Lift v k).phApp? k' m' = some q := by
    intro e k k' m' q
    induction e generalizing m' with
    | const _ _ => cases m' <;> intro h <;> exact h
    | app f a ihf _ =>
      cases m' with
      | zero => intro h; simp [Expr.phApp?] at h
      | succ m'' =>
        cases a with
        | fvar i ty =>
          intro h; simp only [Expr.phApp?] at h
          split at h
          · next hj =>
            simp only [Expr.instantiate1Lift, Expr.phApp?, hj, ↓reduceIte]
            exact ihf m'' h
          · cases h
        | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ => intro h; cases h
    | bvar _ | fvar _ _ | sort _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      cases m' <;> intro h <;> simp [Expr.phApp?] at h
  intro e
  induction e with
  | bvar i =>
    intro k _
    simp only [Expr.instantiate1Lift]
    split
    · rw [hrepLift, hnestLift]; exact hv
    · split <;> rfl
  | fvar _ _ | sort _ | lit _ => intro _ _; rfl
  | const _ _ => intro _ he; exact he
  | app f a ihf iha =>
    intro k he
    rw [Expr.replaceApps_app] at he
    rw [Expr.instantiate1Lift, Expr.replaceApps_app]
    cases hh : (Expr.app f a).appHole? (nestCanonSub names us nP) 0 nP with
    | some h =>
      have hh' : (Expr.app (f.instantiate1Lift v k) (a.instantiate1Lift v k)).appHole?
          (nestCanonSub names us nP) 0 nP = some h := by
        unfold Expr.appHole? at hh ⊢
        cases hp : (Expr.app f a).phApp? 0 nP with
        | none => rw [hp] at hh; cases hh
        | some p =>
          rw [hp] at hh
          have hp' := hphInst (Expr.app f a) k 0 nP p hp
          rw [Expr.instantiate1Lift] at hp'
          rw [hp']
          exact hh
      rw [hh']
      obtain ⟨c', vs', hfc⟩ := Expr.appHole?_some hh
      unfold nestCanonSub at hfc
      split at hfc
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hfc; rfl
      · cases hfc
    | none =>
      rw [hh] at he
      simp only [Expr.nestOcc, Bool.or_eq_false_iff] at he
      cases hh' : (Expr.app (f.instantiate1Lift v k) (a.instantiate1Lift v k)).appHole?
          (nestCanonSub names us nP) 0 nP with
      | some h =>
        obtain ⟨c', vs', hfc⟩ := Expr.appHole?_some hh'
        unfold nestCanonSub at hfc
        split at hfc
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hfc; rfl
        · cases hfc
      | none =>
        simp only [Expr.nestOcc, Bool.or_eq_false_iff]
        exact ⟨ihf k he.1, iha k he.2⟩
  | lam t b _ iht ihb =>
    intro k he
    simp only [Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff] at he
    simp only [Expr.instantiate1Lift, Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨iht k he.1, ihb (k + 1) he.2⟩
  | forallE t b _ iht ihb =>
    intro k he
    simp only [Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff] at he
    simp only [Expr.instantiate1Lift, Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨iht k he.1, ihb (k + 1) he.2⟩
  | letE t u b _ iht ihu ihb =>
    intro k he
    simp only [Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff] at he
    simp only [Expr.instantiate1Lift, Expr.replaceApps, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨⟨iht k he.1.1, ihu k he.1.2⟩, ihb (k + 1) he.2⟩
  | proj _ _ s ihs => intro k he; exact ihs k he

/-- Core induction on `UniformOccsTraceIn calls` at depth `nP + k`, using only the Goldilocks
bound `ctx.nP + k + n < 18446744069414584321` (from `Bounded calls`) and `UInt32::less_than_fields`
at `constMember` to derive `ctx.nP + k < 4294967296` unconditionally. -/
private theorem uniformOccsIn_body_replaceApps_occ_false
    {calls : List (Call F)} {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {Γ : Nat → KExpr}
    {memberAddrs : List Bytes.Address} {members : SV} {hStart h₀ : Heap F}
    {lps : List LevelParam}
    (hbound : Bounded calls)
    (hlps : lps = List.range lps.length)
    (hlpsLen : ctx.lps.length = lps.length)
    (hnl_lt : lps.length < 4294967296)
    (hnP_lt : ctx.nP < 72057594037927936)
    (hcover : ∀ a : Bytes.Address, cS.κ (ixAddr a) ∈ ctx.names →
      ∃ b ∈ memberAddrs, ixAddr b = ixAddr a)
    (hmembers : ∀ h₁, Heap.Extends hStart h₁ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs members)
    {depthV argsV eV : SV} {h h' : Heap F}
    (tr : UniformOccsTraceIn calls members (.field (lps.length : F)) (.field (ctx.nP : F))
      depthV argsV eV h h') :
    ∀ {k : Nat} {E : KExpr} {As : List KExpr},
      depthV = .field ((ctx.nP + k : Nat) : F) →
      (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) eV n →
        ctx.nP + k + n < 18446744069414584321) →
      Heap.Extends hStart h →
      Heap.Extends h₀ h →
      Decl.TmExact cS.κ 0 Γ h₀ (ctx.nP + k) E eV →
      RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h As argsV →
      (∀ A ∈ As,
        ((instListAt (nestPhs ctx.nP) k (A.instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
          (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false) →
      ((Expr.mkAppN
          (instListAt (nestPhs ctx.nP) k (E.instantiateLevelParams lps (ctx.lps.map .param)))
          (As.map fun A => instListAt (nestPhs ctx.nP) k
            (A.instantiateLevelParams lps (ctx.lps.map .param)))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
  have hclosedPhs : ∀ v ∈ (nestPhs (md := .anon) ctx.nP), v.looseBVarsBounded 0 = true := by
    intro v hv; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; rfl
  induction tr with
  | bvar hload =>
    intro k E As _ _ _ ext₀ hE₀ _ hAs
    obtain ⟨jf, rfl, _, hcases⟩ := (hE₀.mono ext₀).bvar_of_load hload
    have hhead : ((instListAt (nestPhs ctx.nP) k
        (E.instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      rcases hcases with ⟨_, rfl⟩ | ⟨_, hd, _⟩
      · have hgo : ∀ (vs : List (Expr .anon)) (i : Nat),
            (∀ v ∈ vs, ∃ j t, v = .fvar j t) →
            ((instListAt vs k (.bvar i)).replaceApps
              (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
          intro vs
          induction vs with
          | nil => intro _ _; rfl
          | cons v vs ih =>
            intro i hvs
            simp only [instListAt, Expr.instantiate1]
            split
            · obtain ⟨j, t, rfl⟩ := hvs v List.mem_cons_self
              rw [instListAt_fvar_u]; rfl
            · split <;> exact ih _ (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
        exact hgo (nestPhs ctx.nP) (ZMod.val jf) (fun v hv => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv; exact ⟨j, _, rfl⟩)
      · omega
    exact nestOcc_zero_replaceApps_mkAppN_u hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | srt hload =>
    intro k E As _ _ _ ext₀ hE₀ _ hAs
    obtain ⟨u, rfl, _⟩ := (hE₀.mono ext₀).sort_of_load hload
    exact nestOcc_zero_replaceApps_mkAppN_u (by rw [Expr.instantiateLevelParams, instListAt_sort_u]; rfl)
      fun x hx => by obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | lit hload =>
    intro k E As _ _ _ ext₀ hE₀ _ hAs
    obtain ⟨l, rfl⟩ : ∃ l, E = .lit l := by
      cases hE₀.mono ext₀ with
      | litNat _ _ _ => exact ⟨_, rfl⟩
      | litStr _ _ _ => exact ⟨_, rfl⟩
      | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
      | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
      | proj cell _ _ =>
        rw [Core.loadValue_enum_cell cell] at hload; simp at hload
    exact nestOcc_zero_replaceApps_mkAppN_u (by rw [Expr.instantiateLevelParams, instListAt_lit_u]; rfl)
      fun x hx => by obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | constOther hload hnotMem =>
    intro k E As _ _ hext ext₀ hE₀ _ hAs
    obtain ⟨a, ls, rfl, hnotIn⟩ :=
      uniformOccs_constOther_not_mem hcover (hmembers _ hext) (hE₀.mono ext₀) hload hnotMem
    have hhead : ((instListAt (nestPhs ctx.nP) k
        ((Expr.const (cS.κ (ixAddr a)) ls).instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      rw [Expr.instantiateLevelParams, instListAt_const_u, Expr.replaceApps_const]
      cases hh : (Expr.const (cS.κ (ixAddr a)) (ls.map (Level.subst lps (ctx.lps.map .param)))).appHole?
          (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP with
      | some h =>
        obtain ⟨c', vs', hfc⟩ := Expr.appHole?_some hh
        unfold nestCanonSub at hfc
        split at hfc
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hfc; rfl
        · cases hfc
      | none =>
        simp only [Expr.nestOcc]
        cases hc : ctx.names.contains (cS.κ (ixAddr a)) with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) hnotIn
    exact nestOcc_zero_replaceApps_mkAppN_u hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | constMember hload hmem _ hge hlvls hbvars =>
    intro k E As hdep hdepBnd _ ext₀ hE₀ hAsRep hAs
    subst hdep
    have hgold : ctx.nP + k < 18446744069414584321 := by
      simpa using hdepBnd 0 (tmExact_heapDescent_zero_u hE₀)
    obtain ⟨_, evGe⟩ := hge
    have hdepLt : ctx.nP + k < 4294967296 :=
      (depth_lt_u32_of_less_than_fields hgold evGe).1
    obtain ⟨a, ls, rfl, _, hlsRep⟩ := (hE₀.mono ext₀).const_of_load hload
    have e1 := hmem.heap_extends
    have e2 := evGe.heap_extends
    have e3 := hlvls.heap_extends
    obtain ⟨csL, evL, hbdL⟩ := assert_lvls_are_params_bounded_of_observedIn hbound hlvls
    obtain ⟨_, hlsEq⟩ := uniformOccs_constMember_spec hnl_lt (by omega) hdepLt ⟨_, evGe⟩ hbdL
      (hlsRep.mono (e1.trans e2)) evL
    obtain ⟨_, evB⟩ := hbvars
    have htake := assert_occ_param_bvars_spec_u (by omega) (Nat.le_add_right ctx.nP k) (by omega)
      ctx.nP 0 (Nat.add_zero _)
      (hAsRep.mono (fun _ _ _ _ ext r => r.mono ext) (e1.trans (e2.trans e3))) evB
    have hlsTarget : ls.map (Level.subst lps (ctx.lps.map .param)) = ctx.lps.map .param := by
      rw [hlsEq]; exact inst_range_levelParams_u hlps (by simp [hlpsLen])
    have htakeMapped : (As.take ctx.nP).map (fun A =>
        instListAt (nestPhs ctx.nP) k (A.instantiateLevelParams lps (ctx.lps.map .param))) =
        nestPhs ctx.nP := by
      rw [htake, List.map_map]
      apply List.ext_getElem (by simp [nestPhs])
      intro t ht₁ ht₂
      simp only [List.getElem_map, List.getElem_range, Function.comp, Nat.zero_add]
      change instListAt (nestPhs ctx.nP) k (.bvar (ctx.nP + k - 1 - t)) = _
      have htLt : t < (nestPhs (md := .anon) ctx.nP).length := by simp [nestPhs] at ht₂ ⊢; exact ht₂
      have hinst := instListAt_bvar_closed_u (nestPhs ctx.nP) hclosedPhs k t htLt
      have hlenPhs : (nestPhs (md := .anon) ctx.nP).length = ctx.nP := by simp [nestPhs]
      rw [hlenPhs] at hinst
      exact hinst
    have hsplit : As.map (fun A =>
        instListAt (nestPhs ctx.nP) k (A.instantiateLevelParams lps (ctx.lps.map .param))) =
        nestPhs ctx.nP ++ (As.drop ctx.nP).map (fun A =>
          instListAt (nestPhs ctx.nP) k (A.instantiateLevelParams lps (ctx.lps.map .param))) := by
      conv_lhs => rw [← List.take_append_drop ctx.nP As]
      rw [List.map_append, htakeMapped]
    rw [Expr.instantiateLevelParams, hlsTarget, instListAt_const_u, hsplit, mkAppN_append_u]
    by_cases hmemKey : cS.κ (ixAddr a) ∈ ctx.names
    · obtain ⟨m, hhit⟩ := replaceApps_mkAppN_member_hit_u (us := ctx.lps.map .param) (nP := ctx.nP) hmemKey
      apply nestOcc_zero_replaceApps_mkAppN_u (by rw [hhit]; rfl)
      intro x hx
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
      exact hAs A (List.mem_of_mem_drop hA)
    · have hhead : ((Expr.const (cS.κ (ixAddr a)) (ctx.lps.map .param)).replaceApps
          (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
        rw [Expr.replaceApps_const]
        cases hh : (Expr.const (cS.κ (ixAddr a)) (ctx.lps.map .param)).appHole?
            (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP with
        | some h =>
          obtain ⟨c', vs', hfc⟩ := Expr.appHole?_some hh
          unfold nestCanonSub at hfc
          split at hfc
          · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hfc; rfl
          · cases hfc
        | none =>
          simp only [Expr.nestOcc]
          cases hc : ctx.names.contains (cS.κ (ixAddr a)) with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc) hmemKey
      rw [← mkAppN_append_u, ← hsplit]
      exact nestOcc_zero_replaceApps_mkAppN_u hhead fun x hx => by
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | @app _ _ _ _ _ h h₁ h₂ h₃ _ hload hcons hf hnil ha ihf iha =>
    intro k E As hdep hdepBnd hext ext₀ hE₀ hAsRep hAs
    have hload₀ := tmExact_load_down_u ext₀ hE₀ hload
    obtain ⟨Ef, Ea, rfl, hfTm₀, haTm₀⟩ := hE₀.app_of_load hload₀
    have e1 : Heap.Extends h h₁ := hcons ▸ Heap.Extends.snoc _ _
    have e2 := hf.heap_extends
    have e3 : Heap.Extends h₂ h₃ := hnil ▸ Heap.Extends.snoc _ _
    have hdownF : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n →
        ctx.nP + k + n < 18446744069414584321 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child_u ext₀ hE₀ hload List.mem_cons_self hdn)
        omega
    have hdownA : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n →
        ctx.nP + k + n < 18446744069414584321 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child_u ext₀ hE₀ hload
          (List.mem_cons_of_mem _ List.mem_cons_self) hdn)
        omega
    have haRes : ((instListAt (nestPhs ctx.nP) k
        (Ea.instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      have hnilRep : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₃ []
          (.ptr (.enum kexprListEnum) h₂.length) := .nil (by rw [hnil]; simp [kexprListEnum])
      simpa [Expr.mkAppN] using iha hdep hdownA (hext.trans (e1.trans (e2.trans e3)))
        (ext₀.trans (e1.trans (e2.trans e3))) haTm₀ hnilRep (fun _ hx => nomatch hx)
    have hconsRep : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₁ (Ea :: As)
        (.ptr (.enum kexprListEnum) h.length) :=
      .cons (by rw [hcons]; simp [kexprListEnum]) (haTm₀.mono (ext₀.trans e1))
        (hAsRep.mono (fun _ _ _ _ ext r => r.mono ext) e1)
    have hfRes := ihf hdep hdownF (hext.trans e1) (ext₀.trans e1) hfTm₀ hconsRep fun A hA => by
      rcases List.mem_cons.mp hA with rfl | hA'
      · exact haRes
      · exact hAs A hA'
    simpa [Expr.instantiateLevelParams, instListAt_app_u, Expr.mkAppN] using hfRes
  | @lam _ _ _ _ _ _ _ h h₁ h₂ h₃ _ hload hnil₁ ht hinc hnil₂ hb iht ihb =>
    intro k E As hdep hdepBnd hext ext₀ hE₀ _ hAs
    have hload₀ := tmExact_load_down_u ext₀ hE₀ hload
    obtain ⟨Et, Eb, ℓ, rfl, htTm₀, hbTm₀, _⟩ := hE₀.lam_of_load hload₀
    have e1 : Heap.Extends h h₁ := hnil₁ ▸ Heap.Extends.snoc _ _
    have e2 := ht.heap_extends
    have e3 : Heap.Extends h₂ h₃ := hnil₂ ▸ Heap.Extends.snoc _ _
    have hdownT : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n →
        ctx.nP + k + n < 18446744069414584321 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child_u ext₀ hE₀ hload List.mem_cons_self hdn)
        omega
    have hdownB : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n →
        ctx.nP + (k + 1) + n < 18446744069414584321 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child_u ext₀ hE₀ hload
          (List.mem_cons_of_mem _ List.mem_cons_self) hdn)
        omega
    have hnil1 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₁ []
        (.ptr (.enum kexprListEnum) h.length) := .nil (by rw [hnil₁]; simp [kexprListEnum])
    have htRes := iht hdep hdownT (hext.trans e1) (ext₀.trans e1) htTm₀ hnil1 (fun _ hx => nomatch hx)
    rw [hdep] at hinc
    have hdep' := Decl.evalBinOp_add_one (ctx.nP + k) hinc
    have hnil2 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + (k + 1))) h₃ []
        (.ptr (.enum kexprListEnum) h₂.length) := .nil (by rw [hnil₂]; simp [kexprListEnum])
    have hbRes := ihb (by simpa [Nat.add_assoc] using hdep') hdownB
      (hext.trans (e1.trans (e2.trans e3))) (ext₀.trans (e1.trans (e2.trans e3)))
      (by simpa [Nat.add_assoc] using hbTm₀) hnil2 (fun _ hx => nomatch hx)
    have hhead : ((instListAt (nestPhs ctx.nP) k
        ((Expr.lam Et Eb (bmeta ℓ)).instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      simp only [Expr.instantiateLevelParams, instListAt_lam_u, Expr.replaceApps, Expr.nestOcc,
        Bool.or_eq_false_iff]
      exact ⟨by simpa [Expr.mkAppN] using htRes, by simpa [Expr.mkAppN] using hbRes⟩
    exact nestOcc_zero_replaceApps_mkAppN_u hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | @forallE _ _ _ _ _ _ _ h h₁ h₂ h₃ _ hload hnil₁ ht hinc hnil₂ hb iht ihb =>
    intro k E As hdep hdepBnd hext ext₀ hE₀ _ hAs
    have hload₀ := tmExact_load_down_u ext₀ hE₀ hload
    obtain ⟨Et, Eb, ℓ, rfl, htTm₀, hbTm₀, _⟩ := hE₀.forallE_of_load hload₀
    have e1 : Heap.Extends h h₁ := hnil₁ ▸ Heap.Extends.snoc _ _
    have e2 := ht.heap_extends
    have e3 : Heap.Extends h₂ h₃ := hnil₂ ▸ Heap.Extends.snoc _ _
    have hdownT : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n →
        ctx.nP + k + n < 18446744069414584321 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child_u ext₀ hE₀ hload List.mem_cons_self hdn)
        omega
    have hdownB : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n →
        ctx.nP + (k + 1) + n < 18446744069414584321 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child_u ext₀ hE₀ hload
          (List.mem_cons_of_mem _ List.mem_cons_self) hdn)
        omega
    have hnil1 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₁ []
        (.ptr (.enum kexprListEnum) h.length) := .nil (by rw [hnil₁]; simp [kexprListEnum])
    have htRes := iht hdep hdownT (hext.trans e1) (ext₀.trans e1) htTm₀ hnil1 (fun _ hx => nomatch hx)
    rw [hdep] at hinc
    have hdep' := Decl.evalBinOp_add_one (ctx.nP + k) hinc
    have hnil2 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + (k + 1))) h₃ []
        (.ptr (.enum kexprListEnum) h₂.length) := .nil (by rw [hnil₂]; simp [kexprListEnum])
    have hbRes := ihb (by simpa [Nat.add_assoc] using hdep') hdownB
      (hext.trans (e1.trans (e2.trans e3))) (ext₀.trans (e1.trans (e2.trans e3)))
      (by simpa [Nat.add_assoc] using hbTm₀) hnil2 (fun _ hx => nomatch hx)
    have hhead : ((instListAt (nestPhs ctx.nP) k
        ((Expr.forallE Et Eb (bmeta ℓ)).instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      simp only [Expr.instantiateLevelParams, instListAt_forallE_u, Expr.replaceApps, Expr.nestOcc,
        Bool.or_eq_false_iff]
      exact ⟨by simpa [Expr.mkAppN] using htRes, by simpa [Expr.mkAppN] using hbRes⟩
    exact nestOcc_zero_replaceApps_mkAppN_u hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | @letE _ _ _ _ _ _ _ h h₁ h₂ h₃ h₄ h₅ _ hload hnil₁ ht hnil₂ hv hinc hnil₃ hb _ ihv ihb =>
    intro k E As hdep hdepBnd hext ext₀ hE₀ _ hAs
    have hload₀ := tmExact_load_down_u ext₀ hE₀ hload
    obtain ⟨_, Ev, Eb, rfl, _, hvTm₀, hbTm₀⟩ := hE₀.letE_of_load hload₀
    have e1 : Heap.Extends h h₁ := hnil₁ ▸ Heap.Extends.snoc _ _
    have e2 := ht.heap_extends
    have e3 : Heap.Extends h₂ h₃ := hnil₂ ▸ Heap.Extends.snoc _ _
    have e4 := hv.heap_extends
    have e5 : Heap.Extends h₄ h₅ := hnil₃ ▸ Heap.Extends.snoc _ _
    have hdownV : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n →
        ctx.nP + k + n < 18446744069414584321 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child_u ext₀ hE₀ hload
          (List.mem_cons_of_mem _ List.mem_cons_self) hdn)
        omega
    have hdownB : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n →
        ctx.nP + (k + 1) + n < 18446744069414584321 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child_u ext₀ hE₀ hload
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdn)
        omega
    have hnil2 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₃ []
        (.ptr (.enum kexprListEnum) h₂.length) := .nil (by rw [hnil₂]; simp [kexprListEnum])
    have hvRes := ihv hdep hdownV (hext.trans (e1.trans (e2.trans e3)))
      (ext₀.trans (e1.trans (e2.trans e3))) hvTm₀ hnil2 (fun _ hx => nomatch hx)
    rw [hdep] at hinc
    have hdep' := Decl.evalBinOp_add_one (ctx.nP + k) hinc
    have hnil3 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + (k + 1))) h₅ []
        (.ptr (.enum kexprListEnum) h₄.length) := .nil (by rw [hnil₃]; simp [kexprListEnum])
    have hbRes := ihb (by simpa [Nat.add_assoc] using hdep') hdownB
      (hext.trans (e1.trans (e2.trans (e3.trans (e4.trans e5)))))
      (ext₀.trans (e1.trans (e2.trans (e3.trans (e4.trans e5)))))
      (by simpa [Nat.add_assoc] using hbTm₀) hnil3 (fun _ hx => nomatch hx)
    have hhead : ((instListAt (nestPhs ctx.nP) k
        ((Core.instShift Ev 0 Eb).instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      have hlift : ∀ (x : KExpr) (n c : Nat),
          (x.liftLooseBVars n c).instantiateLevelParams lps (ctx.lps.map .param) =
            (x.instantiateLevelParams lps (ctx.lps.map .param)).liftLooseBVars n c := by
        intro x
        induction x with
        | bvar _ => intro n c; simp only [Expr.liftLooseBVars, Expr.instantiateLevelParams]; split <;> rfl
        | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
        | app f a ihf iha => intro n c; simp [Expr.liftLooseBVars, Expr.instantiateLevelParams, ihf, iha]
        | lam t b _ iht ihb => intro n c; simp [Expr.liftLooseBVars, Expr.instantiateLevelParams, iht, ihb]
        | forallE t b _ iht ihb => intro n c; simp [Expr.liftLooseBVars, Expr.instantiateLevelParams, iht, ihb]
        | letE t u b _ iht ihu ihb => intro n c; simp [Expr.liftLooseBVars, Expr.instantiateLevelParams, iht, ihu, ihb]
        | proj _ _ s ihs => intro n c; simp [Expr.liftLooseBVars, Expr.instantiateLevelParams, ihs]
      have hinstL : ∀ (x v : KExpr) (c : Nat),
          (x.instantiate1Lift v c).instantiateLevelParams lps (ctx.lps.map .param) =
            (x.instantiateLevelParams lps (ctx.lps.map .param)).instantiate1Lift
              (v.instantiateLevelParams lps (ctx.lps.map .param)) c := by
        intro x v
        induction x with
        | bvar _ =>
          intro c; simp only [Expr.instantiate1Lift, Expr.instantiateLevelParams]
          split
          · exact hlift v c 0
          · split <;> rfl
        | fvar _ _ | sort _ | const _ _ | lit _ => intro _; rfl
        | app f a ihf iha => intro c; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, ihf, iha]
        | lam t b _ iht ihb => intro c; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, iht, ihb]
        | forallE t b _ iht ihb => intro c; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, iht, ihb]
        | letE t u b _ iht ihu ihb => intro c; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, iht, ihu, ihb]
        | proj _ _ s ihs => intro c; simp [Expr.instantiate1Lift, Expr.instantiateLevelParams, ihs]
      have hinstDist : ∀ (vs : List (Expr .anon)), (∀ w ∈ vs, w.looseBVarsBounded 0 = true) →
          ∀ (k₀ : Nat) (x v : Expr .anon),
            instListAt vs k₀ (x.instantiate1Lift v 0) =
              (instListAt vs (k₀ + 1) x).instantiate1Lift (instListAt vs k₀ v) 0 := by
        intro vs hvs
        induction vs with
        | nil => intro _ _ _; rfl
        | cons w ws ih =>
          intro k₀ x v
          simp only [instListAt]
          have hw0 : w.looseBVarsBounded 0 = true := hvs w List.mem_cons_self
          have hliftW : ∀ (n m : Nat), w.liftLooseBVars n m = w := by
            have hgo : ∀ (e : Expr .anon) (n m d : Nat), d ≤ m →
                e.looseBVarsBounded d = true → e.liftLooseBVars n m = e := by
              intro e
              induction e with
              | bvar i =>
                intro n m d hdm hb
                simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hb
                simp only [Expr.liftLooseBVars]; split <;> [omega; rfl]
              | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _ _ _; rfl
              | app f a ihf iha =>
                intro n m d hdm hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
                simp [Expr.liftLooseBVars, ihf n m d hdm hb.1, iha n m d hdm hb.2]
              | lam t b _ iht ihb =>
                intro n m d hdm hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
                simp [Expr.liftLooseBVars, iht n m d hdm hb.1, ihb n (m + 1) (d + 1) (by omega) hb.2]
              | forallE t b _ iht ihb =>
                intro n m d hdm hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
                simp [Expr.liftLooseBVars, iht n m d hdm hb.1, ihb n (m + 1) (d + 1) (by omega) hb.2]
              | letE t u b _ iht ihu ihb =>
                intro n m d hdm hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
                simp [Expr.liftLooseBVars, iht n m d hdm hb.1.1, ihu n m d hdm hb.1.2,
                  ihb n (m + 1) (d + 1) (by omega) hb.2]
              | proj _ _ s ihs => intro n m d hdm hb; simp [Expr.liftLooseBVars, ihs n m d hdm hb]
            intro n m; exact hgo w n m 0 (Nat.zero_le m) hw0
          have hliftInst : ∀ (z : Expr .anon) (n m j : Nat), m ≤ j →
              (z.liftLooseBVars n m).instantiate1 w (j + n) =
                (z.instantiate1 w j).liftLooseBVars n m := by
            intro z
            induction z with
            | bvar t =>
              intro n m j hmj
              simp only [Expr.liftLooseBVars, Expr.instantiate1]
              by_cases htm : t ≥ m
              · rw [ite_eq_left htm]
                simp only [Expr.instantiate1]
                by_cases htj : t = j
                · subst htj
                  rw [ite_eq_left rfl, ite_eq_left rfl, hliftW]
                · rw [ite_eq_right (by omega), ite_eq_right htj]
                  by_cases hlt' : t > j
                  · rw [ite_eq_left (by omega), ite_eq_left hlt']
                    simp only [Expr.liftLooseBVars]
                    rw [ite_eq_left (by omega)]
                    congr 1; omega
                  · rw [ite_eq_right (by omega), ite_eq_right hlt']
                    simp only [Expr.liftLooseBVars, ite_eq_left htm]
              · rw [ite_eq_right htm]
                simp only [Expr.instantiate1]
                rw [ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega)]
                simp only [Expr.liftLooseBVars, ite_eq_right htm]
            | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _ _; rfl
            | app f a ihf iha =>
              intro n m j hmj
              simp [Expr.liftLooseBVars, Expr.instantiate1, ihf n m j hmj, iha n m j hmj]
            | lam t b _ iht ihb =>
              intro n m j hmj
              simp only [Expr.liftLooseBVars, Expr.instantiate1, iht n m j hmj]
              have := ihb n (m + 1) (j + 1) (by omega)
              simpa [Nat.add_right_comm] using this
            | forallE t b _ iht ihb =>
              intro n m j hmj
              simp only [Expr.liftLooseBVars, Expr.instantiate1, iht n m j hmj]
              have := ihb n (m + 1) (j + 1) (by omega)
              simpa [Nat.add_right_comm] using this
            | letE t v b _ iht ihv ihb =>
              intro n m j hmj
              simp only [Expr.liftLooseBVars, Expr.instantiate1, iht n m j hmj, ihv n m j hmj]
              have := ihb n (m + 1) (j + 1) (by omega)
              simpa [Nat.add_right_comm] using this
            | proj _ _ s ihs =>
              intro n m j hmj; simp [Expr.liftLooseBVars, Expr.instantiate1, ihs n m j hmj]
          have hcomm : ∀ (e u : Expr .anon) (a b : Nat),
              (e.instantiate1Lift u a).instantiate1 w (b + a) =
                (e.instantiate1 w (b + a + 1)).instantiate1Lift (u.instantiate1 w b) a := by
            intro e
            induction e with
            | bvar i =>
              intro u a b
              simp only [Expr.instantiate1Lift, Expr.instantiate1]
              by_cases hia : i = a
              · subst hia
                simp only [↓reduceIte]
                have hne : i ≠ b + i + 1 := by omega
                have hlt : ¬ (i > b + i + 1) := by omega
                rw [ite_eq_right hne, ite_eq_right hlt]
                simp only [Expr.instantiate1Lift, ↓reduceIte]
                exact hliftInst u i 0 b (Nat.zero_le _)
              · rw [ite_eq_right hia]
                by_cases hgt : i > a
                · rw [ite_eq_left hgt]
                  simp only [Expr.instantiate1]
                  by_cases hib : i = b + a + 1
                  · subst hib
                    have heq : b + a + 1 - 1 = b + a := by omega
                    rw [heq, ite_eq_left rfl, ite_eq_left rfl]
                    have hinstW : ∀ (e₀ : Expr .anon) (d : Nat),
                        e₀.looseBVarsBounded d = true →
                        e₀.instantiate1Lift (u.instantiate1 w b) d = e₀ := by
                      intro e₀
                      induction e₀ with
                      | bvar t =>
                        intro d ht'
                        simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at ht'
                        simp only [Expr.instantiate1Lift]
                        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
                      | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _; rfl
                      | app f a ihf iha =>
                        intro d ht'; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at ht'
                        simp [Expr.instantiate1Lift, ihf d ht'.1, iha d ht'.2]
                      | lam t b _ iht ihb =>
                        intro d ht'; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at ht'
                        simp [Expr.instantiate1Lift, iht d ht'.1, ihb (d + 1) ht'.2]
                      | forallE t b _ iht ihb =>
                        intro d ht'; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at ht'
                        simp [Expr.instantiate1Lift, iht d ht'.1, ihb (d + 1) ht'.2]
                      | letE t v b _ iht ihv ihb =>
                        intro d ht'; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at ht'
                        simp [Expr.instantiate1Lift, iht d ht'.1.1, ihv d ht'.1.2, ihb (d + 1) ht'.2]
                      | proj _ _ s ihs =>
                        intro d ht'; simp [Expr.instantiate1Lift, ihs d ht']
                    have hmono0 : ∀ (e₀ : Expr .anon) {d₁ d₂ : Nat}, d₁ ≤ d₂ →
                        e₀.looseBVarsBounded d₁ = true → e₀.looseBVarsBounded d₂ = true := by
                      intro e₀
                      induction e₀ with
                      | bvar t => intro d₁ d₂ hle ht'; simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at ht' ⊢; omega
                      | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _ _; rfl
                      | app f a ihf iha =>
                        intro d₁ d₂ hle ht'; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at ht' ⊢
                        exact ⟨ihf hle ht'.1, iha hle ht'.2⟩
                      | lam t b _ iht ihb =>
                        intro d₁ d₂ hle ht'; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at ht' ⊢
                        exact ⟨iht hle ht'.1, ihb (by omega) ht'.2⟩
                      | forallE t b _ iht ihb =>
                        intro d₁ d₂ hle ht'; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at ht' ⊢
                        exact ⟨iht hle ht'.1, ihb (by omega) ht'.2⟩
                      | letE t v b _ iht ihv ihb =>
                        intro d₁ d₂ hle ht'; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at ht' ⊢
                        exact ⟨⟨iht hle ht'.1.1, ihv hle ht'.1.2⟩, ihb (by omega) ht'.2⟩
                      | proj _ _ s ihs => intro d₁ d₂ hle ht'; exact ihs hle ht'
                    exact (hinstW w a (hmono0 w (Nat.zero_le a) hw0)).symm
                  · rw [ite_eq_right (by omega), ite_eq_right hib]
                    by_cases hgtb : i > b + a + 1
                    · rw [ite_eq_left (by omega), ite_eq_left hgtb]
                      simp only [Expr.instantiate1Lift]
                      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
                    · rw [ite_eq_right (by omega), ite_eq_right hgtb]
                      simp only [Expr.instantiate1Lift, ite_eq_right hia, ite_eq_left hgt]
                · rw [ite_eq_right hgt]
                  simp only [Expr.instantiate1]
                  have hne0 : i ≠ b + a := by omega
                  have hgt0 : ¬ (i > b + a) := by omega
                  have hne1 : i ≠ b + a + 1 := by omega
                  have hgt1 : ¬ (i > b + a + 1) := by omega
                  rw [ite_eq_right hne0, ite_eq_right hgt0, ite_eq_right hne1, ite_eq_right hgt1]
                  simp only [Expr.instantiate1Lift, ite_eq_right hia, ite_eq_right hgt]
            | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _; rfl
            | app f a ihf iha =>
              intro u a' b'
              simp [Expr.instantiate1Lift, Expr.instantiate1, ihf u a' b', iha u a' b']
            | lam t b _ iht ihb =>
              intro u a' b'
              simp only [Expr.instantiate1Lift, Expr.instantiate1, iht u a' b']
              have := ihb u (a' + 1) b'
              simpa [Nat.add_assoc] using this
            | forallE t b _ iht ihb =>
              intro u a' b'
              simp only [Expr.instantiate1Lift, Expr.instantiate1, iht u a' b']
              have := ihb u (a' + 1) b'
              simpa [Nat.add_assoc] using this
            | letE t v b _ iht ihv ihb =>
              intro u a' b'
              simp only [Expr.instantiate1Lift, Expr.instantiate1, iht u a' b', ihv u a' b']
              have := ihb u (a' + 1) b'
              simpa [Nat.add_assoc] using this
            | proj _ _ s ihs =>
              intro u a' b'
              simp [Expr.instantiate1Lift, Expr.instantiate1, ihs u a' b']
          have h0 := hcomm x v 0 (k₀ + ws.length)
          simp only [Nat.add_zero] at h0
          rw [h0]
          have h1 := ih (fun z hz => hvs z (List.mem_cons_of_mem _ hz)) k₀
            (x.instantiate1 w (k₀ + ws.length + 1)) (v.instantiate1 w (k₀ + ws.length))
          simpa [Nat.add_right_comm] using h1
      rw [Core.instShift, hinstL, hinstDist (nestPhs ctx.nP) hclosedPhs k _ _]
      exact nestOcc_zero_replaceApps_instantiate1Lift_u (by simpa [Expr.mkAppN] using hvRes)
        _ 0 (by simpa [Expr.mkAppN] using hbRes)
    exact nestOcc_zero_replaceApps_mkAppN_u hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA
  | @proj _ _ _ _ _ _ h h₁ _ hload hnil hx ihx =>
    intro k E As hdep hdepBnd hext ext₀ hE₀ _ hAs
    have hload₀ := tmExact_load_down_u ext₀ hE₀ hload
    obtain ⟨s, i, Ex, rfl, rfl, _, hxTm₀⟩ := hE₀.proj_of_load hload₀
    have e1 : Heap.Extends h h₁ := hnil ▸ Heap.Extends.snoc _ _
    have hdownX : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) _ n →
        ctx.nP + k + n < 18446744069414584321 :=
      fun n hdn => by
        have := hdepBnd (n + 1) (tmExact_heapDescent_child_u ext₀ hE₀ hload
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hdn)
        omega
    have hnil1 : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (ctx.nP + k)) h₁ []
        (.ptr (.enum kexprListEnum) h.length) := .nil (by rw [hnil]; simp [kexprListEnum])
    have hxRes := ihx hdep hdownX (hext.trans e1) (ext₀.trans e1) hxTm₀ hnil1 (fun _ hx => nomatch hx)
    have hhead : ((instListAt (nestPhs ctx.nP) k
        ((Expr.proj (cS.κ (ixAddr s)) (ZMod.val i) Ex).instantiateLevelParams lps (ctx.lps.map .param))).replaceApps
        (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).nestOcc ctx.names 0 0 = false := by
      simpa [Expr.instantiateLevelParams, instListAt_proj_u, Expr.replaceApps, Expr.nestOcc, Expr.mkAppN]
        using hxRes
    exact nestOcc_zero_replaceApps_mkAppN_u hhead fun x hx => by
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx; exact hAs A hA

private theorem uniformOccsIn_peel_foralls
    {calls : List (Call F)} {cS : Core.ScopedCtx} {Γ : Nat → KExpr} {members nl np : SV} {h₀ : Heap F} :
    ∀ (m d : Nat) {E body : KExpr} {bs : List (KExpr × BinderMeta)}
      {argsV eV : SV} {h h' : Heap F},
      E.stripPis m = some (bs, body) →
      LeadingForalls h₀ m eV →
      Heap.Extends h₀ h →
      Decl.TmExact cS.κ 0 Γ h₀ d E eV →
      (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) eV n → d + n < 18446744069414584321) →
      RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · d) h [] argsV →
      UniformOccsTraceIn calls members nl np (.field (d : F)) argsV eV h h' →
      ∃ bodyV argsB hB hB',
        Heap.Extends h hB ∧
        Heap.Extends h₀ hB ∧
        Decl.TmExact cS.κ 0 Γ h₀ (d + m) body bodyV ∧
        (∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) bodyV n → d + m + n < 18446744069414584321) ∧
        RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (d + m)) hB [] argsB ∧
        UniformOccsTraceIn calls members nl np (.field ((d + m : Nat) : F)) argsB bodyV hB hB'
  | 0, d, E, body, bs, argsV, eV, h, h', hstrip, _, ext₀, hE₀, hdepBnd, hargs, tr => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hstrip
    obtain ⟨_, rfl⟩ := hstrip
    exact ⟨eV, argsV, h, h', Heap.Extends.refl h, ext₀, by simpa using hE₀, by simpa using hdepBnd,
      by simpa using hargs, by simpa using tr⟩
  | m + 1, d, E, body, bs, argsV, eV, h, h', hstrip, hlead, ext₀, hE₀, hdepBnd, _, tr => by
    cases hlead with
    | @succ _ _ domP bodyP biP hld₀ hleadB =>
      have hldH : loadValue h eV = .ok (.construct kexprEnum "Forall" [domP, bodyP, biP]) := by
        cases hE₀ with
        | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ | const cell _ _
        | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
        | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
          rw [Core.loadValue_enum_cell cell] at hld₀
          rw [Core.loadValue_enum_cell (ext₀.getElem?_eq cell)]
          exact hld₀
      cases tr with
      | @forallE _ _ _ _ _ _ _ _ h₁ h₂ h₃ _ hload hnil₁ ht hinc hnil₂ hb =>
        rw [hldH] at hload
        injection hload with hv; injection hv with _ _ hxs
        simp only [List.cons.injEq, and_true] at hxs
        obtain ⟨rfl, rfl, rfl⟩ := hxs
        obtain ⟨Et, Eb, ℓ, rfl, _, hbTm₀, _⟩ := hE₀.forallE_of_load hld₀
        simp only [Expr.stripPis] at hstrip
        obtain ⟨⟨rest, tail⟩, hrest, hprod⟩ := Option.map_eq_some_iff.mp hstrip
        obtain ⟨_, rfl⟩ := Prod.mk.inj hprod
        have e1 : Heap.Extends h h₁ := hnil₁ ▸ Heap.Extends.snoc _ _
        have e2 := ht.heap_extends
        have e3 : Heap.Extends h₂ h₃ := hnil₂ ▸ Heap.Extends.snoc _ _
        have eAll := e1.trans (e2.trans e3)
        have hdep' := Decl.evalBinOp_add_one d hinc
        rw [hdep'] at hb
        have hdownB : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) bodyP n →
            (d + 1) + n < 18446744069414584321 :=
          fun n hdn => by
            have := hdepBnd (n + 1) (tmExact_heapDescent_child_u ext₀ hE₀ hldH
              (List.mem_cons_of_mem _ List.mem_cons_self) hdn)
            omega
        have hnilRep : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · (d + 1)) h₃ []
            (.ptr (.enum kexprListEnum) h₂.length) := .nil (by rw [hnil₂]; simp [kexprListEnum])
        obtain ⟨bodyV, argsB, hB, hB', eB, eB₀, hbodyTm, hdownBody, hargsB, trB⟩ :=
          uniformOccsIn_peel_foralls m (d + 1) hrest hleadB (ext₀.trans eAll) hbTm₀ hdownB hnilRep hb
        refine ⟨bodyV, argsB, hB, hB', eAll.trans eB, eB₀, ?_, ?_, ?_, ?_⟩
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbodyTm
        · intro n hdn; have := hdownBody n hdn; omega
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hargsB
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using trB
      | bvar hload | srt hload | lit hload | constOther hload _ | constMember hload _ _ _ _ _
      | app hload _ _ _ _ | lam hload _ _ _ _ _ | letE hload _ _ _ _ _ _ _ | proj hload _ _ =>
        rw [hldH] at hload; simp at hload

private theorem stripPis_instantiateLevelParams_u (lps : List LevelParam) (us : List Level) :
    ∀ (n : Nat) (e : Expr .anon),
      (e.instantiateLevelParams lps us).stripPis n =
        (e.stripPis n).map fun (bs, body) =>
          (bs.map (fun (d, bm) => (d.instantiateLevelParams lps us, { bm with pw := Level.substPW lps us bm.pw })),
           body.instantiateLevelParams lps us)
  | 0, _ => rfl
  | n + 1, .forallE d b bm => by
    simp only [Expr.instantiateLevelParams, Expr.stripPis, stripPis_instantiateLevelParams_u lps us n b]
    cases b.stripPis n <;> rfl
  | _ + 1, .bvar _ | _ + 1, .fvar _ _ | _ + 1, .sort _ | _ + 1, .const _ _
  | _ + 1, .app _ _ | _ + 1, .lam _ _ _ | _ + 1, .letE _ _ _ _
  | _ + 1, .lit _ | _ + 1, .proj _ _ _ => rfl

/-- Unconditional crest uniformity: derives `crest.nestOcc ctx.names 0 0 = false` from
`UniformOccsTraceIn calls` and `Bounded calls` without any external `hdepBnd` or `hlvlsBnd`
hypotheses. -/
theorem uniformOccs_nestRootCanon_occ_false_uncond
    {calls : List (Call F)} {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {Γ : Nat → KExpr}
    {cv : ConstantVal .anon}
    {memberAddrs : List Bytes.Address} {members nilV eV : SV} {hStart h₀ h h' : Heap F}
    {cTop : Call F}
    (hbound : Bounded calls)
    (hcTop : cTop ∈ calls)
    (hargTop : eV ∈ cTop.args)
    (hextTop : Heap.Extends h₀ cTop.heap)
    (hlps : cv.levelParams = List.range cv.levelParams.length)
    (hlpsLen : ctx.lps.length = cv.levelParams.length)
    (hnl_lt : cv.levelParams.length < 4294967296)
    (hnP_lt : ctx.nP < 72057594037927936)
    (hcover : ∀ a : Bytes.Address, cS.κ (ixAddr a) ∈ ctx.names →
      ∃ b ∈ memberAddrs, ixAddr b = ixAddr a)
    (hmembers : ∀ h₁, Heap.Extends hStart h₁ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs members)
    (hext : Heap.Extends hStart h)
    (ext₀ : Heap.Extends h₀ h)
    (hE₀ : Decl.TmExact cS.κ 0 Γ h₀ 0 cv.type eV)
    (hlead : LeadingForalls h₀ ctx.nP eV)
    (hnilRep : RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · 0) h [] nilV)
    (tr : UniformOccsTraceIn calls members (.field (cv.levelParams.length : F)) (.field (ctx.nP : F))
      (.field 0) nilV eV h h') :
    ∀ crest, nestRootCanon ctx cv = some crest → crest.nestOcc ctx.names 0 0 = false := by
  intro crest hcrest
  unfold nestRootCanon nestCanonCrest at hcrest
  obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp hcrest
  have hstripInst : ∃ bs body,
      (cv.type.instantiateLevelParams cv.levelParams (ctx.lps.map .param)).stripPis ctx.nP =
        some (bs, body) ∧
      out = instListAt (nestPhs ctx.nP) 0 body := by
    have hphFvar : ∀ v ∈ (nestPhs (md := .anon) ctx.nP), ∃ i t, v = .fvar i t := by
      intro v hv; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv; exact ⟨i, _, rfl⟩
    have hlenPhs : (nestPhs (md := .anon) ctx.nP).length = ctx.nP := by simp [nestPhs]
    have hgo : ∀ (vs : List (Expr .anon)) (e o : Expr .anon),
        (∀ v ∈ vs, ∃ i t, v = .fvar i t) →
        instPisWith vs e = some o →
        ∃ bs body, e.stripPis vs.length = some (bs, body) ∧ o = instListAt vs 0 body := by
      intro vs
      induction vs with
      | nil =>
        intro e o _ ho
        simp only [instPisWith, Option.some.injEq] at ho
        exact ⟨[], e, rfl, ho.symm⟩
      | cons v vs ih =>
        intro e o hvs ho
        cases e with
        | forallE d b bm =>
          simp only [instPisWith] at ho
          obtain ⟨bs', body', hstrip', rfl⟩ := ih _ o (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) ho
          obtain ⟨i, t, hv⟩ := hvs v List.mem_cons_self
          have hpull : ∀ (m : Nat) (x : Expr .anon) (k : Nat) (bs1 : List (Expr .anon × BinderMeta)) (r1 : Expr .anon),
              (x.instantiate1 (.fvar i t) k).stripPis m = some (bs1, r1) →
              ∃ bs0 r0, x.stripPis m = some (bs0, r0) ∧ r1 = r0.instantiate1 (.fvar i t) (k + m) := by
            intro m
            induction m with
            | zero =>
              intro x k bs1 r1 hs
              simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
              exact ⟨[], x, rfl, hs.2.symm⟩
            | succ m ihm =>
              intro x k bs1 r1 hs
              cases x with
              | forallE dx bx bmx =>
                simp only [Expr.instantiate1, Expr.stripPis] at hs
                obtain ⟨⟨rest1, tail1⟩, hrest1, hprod1⟩ := Option.map_eq_some_iff.mp hs
                obtain ⟨_, rfl⟩ := Prod.mk.inj hprod1
                obtain ⟨bs0, r0, hst0, hr0⟩ := ihm bx (k + 1) rest1 tail1 hrest1
                refine ⟨(dx, bmx) :: bs0, r0, ?_, ?_⟩
                · simp only [Expr.stripPis, hst0, Option.map_some]
                · simpa [Nat.add_assoc, Nat.add_comm 1 m] using hr0
              | bvar j =>
                simp only [Expr.instantiate1] at hs
                split at hs
                · simp [Expr.stripPis] at hs
                · split at hs <;> simp [Expr.stripPis] at hs
              | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
                simp [Expr.instantiate1, Expr.stripPis] at hs
          rw [hv] at hstrip'
          obtain ⟨bs0, r0, hst0, hr0⟩ := hpull vs.length b 0 bs' body' hstrip'
          refine ⟨(d, bm) :: bs0, r0, ?_, ?_⟩
          · simp only [List.length_cons, Expr.stripPis, hst0, Option.map_some]
          · simp only [instListAt, hr0, hv, Nat.zero_add]
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          simp [instPisWith] at ho
    have h := hgo (nestPhs ctx.nP) (cv.type.instantiateLevelParams cv.levelParams (ctx.lps.map .param)) out hphFvar hout
    rwa [hlenPhs] at h
  obtain ⟨bsInst, bodyInst, hstripInst', rfl⟩ := hstripInst
  rw [stripPis_instantiateLevelParams_u] at hstripInst'
  obtain ⟨⟨bs, body⟩, hstrip, hprod⟩ := Option.map_eq_some_iff.mp hstripInst'
  obtain ⟨_, hbodyEq⟩ := Prod.mk.inj hprod
  rw [← hbodyEq]
  have hheapMono : ∀ {h₁ h₂ : Heap F} {t : Aiur.Ty} {p : SV} {n : Nat},
      Heap.Extends h₁ h₂ → RomBound.HeapDescent h₁ t p n → RomBound.HeapDescent h₂ t p n := by
    intro h₁ h₂ t p n ext hd
    induction hd with
    | here cell hty => exact .here (ext.getElem?_eq cell) hty
    | down cell hty arg _ ih => exact .down (ext.getElem?_eq cell) hty arg ih
  have hdepTop : ∀ n, RomBound.HeapDescent h₀ (.enum kexprEnum) eV n →
      0 + n < 18446744069414584321 := by
    intro n hdn
    have hdn' : RomBound.HeapDescent cTop.heap (.enum kexprEnum) eV n := hheapMono hextTop hdn
    have hlt : n < 2 ^ 39 := RomBound.bounded_descent_lt hbound hcTop hargTop hdn'
    omega
  obtain ⟨bodyV, argsB, hB, hB', eB, eB₀, hbodyTm, hdownBody, hargsB, trB⟩ :=
    uniformOccsIn_peel_foralls ctx.nP 0 hstrip hlead ext₀ hE₀ hdepTop hnilRep tr
  rw [Nat.zero_add] at hbodyTm hdownBody hargsB trB
  have hres := uniformOccsIn_body_replaceApps_occ_false hbound hlps hlpsLen hnl_lt hnP_lt
    hcover hmembers trB (k := 0) (E := body) (As := [])
    (by simp) (by simpa using hdownBody) (hext.trans eB) eB₀ hbodyTm hargsB
    (fun _ hx => nomatch hx)
  simpa [Expr.mkAppN] using hres

/-- Unconditional Stage 3 `UniformOccs` closure: takes only `Bounded calls` and the single
parameter-domain member-free hook `hdomainsFree` (no `hdepBnd`, no `hlvlsBnd`, no `[cS.TableKeyed]`). -/
theorem stage3_uniformOccs_uncond
    {calls : List (Call F)} {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {Γ : Nat → KExpr}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {memberAddrs : List Bytes.Address} {members nlV npV : SV} {hStart : Heap F}
    (hbound : Bounded calls)
    (hnlEq : nlV = .field (ctx.lps.length : F))
    (hnpEq : npV = .field (ctx.nP : F))
    (hnl_lt : ctx.lps.length < 4294967296)
    (hnP_lt : ctx.nP < 72057594037927936)
    (hcover : ∀ a : Bytes.Address, cS.κ (ixAddr a) ∈ ctx.names →
      ∃ b ∈ memberAddrs, ixAddr b = ixAddr a)
    (hmembers : ∀ h₁, Heap.Extends hStart h₁ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs members)
    (hperCtor : ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ct.1.levelParams = List.range ct.1.levelParams.length ∧
      ctx.lps.length = ct.1.levelParams.length ∧
      ct.1.type.hasFvar = false ∧
      (∃ bs body, ct.1.type.stripPis ctx.nP = some (bs, body)) ∧
      ∃ (ctyV nilV rUnif : SV) (h₀ h h' : Heap F) (csUnif : List (Call F)),
        Heap.Extends hStart h ∧
        Heap.Extends h₀ h ∧
        Decl.TmExact cS.κ 0 Γ h₀ 0 ct.1.type ctyV ∧
        LeadingForalls h₀ ctx.nP ctyV ∧
        RepList kexprListEnum (Decl.TmExact cS.κ 0 Γ · 0) h [] nilV ∧
        ({ name := "KernelModeled::check_uniform_occs",
           args := [ctyV, members, nlV, npV, .field 0, nilV], heap := h } : Call F) ∈ calls ∧
        (∀ cl ∈ csUnif, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_uniform_occs"
          [ctyV, members, nlV, npV, .field 0, nilV] h rUnif h' csUnif)
    (hdomainsFree : ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ∀ bs body, ct.1.type.stripPis ctx.nP = some (bs, body) →
        ∀ pr ∈ bs, exprMentionsAny ctx.names pr.1 = false) :
    ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ∃ e args h h',
        UniformOccsTrace members nlV npV (.field 0) args e h h' ∧
        ct.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
        (∃ bs body, ct.1.type.stripPis ctx.nP = some (bs, body)) ∧
        (∀ crest, nestRootCanon ctx ct.1 = some crest → crest.nestOcc ctx.names 0 0 = false) := by
  intro cs hcs ct hct
  obtain ⟨hlpsRange, hlpsLen, hfv, ⟨bs, body, hstrip⟩,
    ctyV, nilV, rUnif, h₀, h, h', csUnif, hext, ext₀, htm, hlead, hnilRep,
    hcallTop, hsubUnif, evUnif⟩ := hperCtor cs hcs ct hct
  have htrIn : UniformOccsTraceIn calls members nlV npV (.field 0) nilV ctyV h h' :=
    extract_check_uniform_occs_in hsubUnif evUnif
  have htrIn' : UniformOccsTraceIn calls members (.field (ct.1.levelParams.length : F))
      (.field (ctx.nP : F)) (.field 0) nilV ctyV h h' := by
    simpa only [hnlEq, hnpEq, hlpsLen] using htrIn
  refine ⟨ctyV, nilV, h, h', htrIn.toUniformOccsTrace,
    piDomsOcc_false_of_domains_memberFree hstrip hfv (hdomainsFree cs hcs ct hct bs body hstrip),
    ⟨bs, body, hstrip⟩,
    uniformOccs_nestRootCanon_occ_false_uncond hbound hcallTop (by simp) ext₀
      hlpsRange hlpsLen (hlpsLen ▸ hnl_lt) hnP_lt hcover hmembers hext ext₀ htm hlead hnilRep htrIn'⟩

/-! ## Section 3: Observed-Only WHNF Bridge (`PosAugBridgeObs`) & `NoLetHeap`-Free `PosFieldOk` / `FieldsPosOk` -/

/-- Observed-only WHNF transport bridge for positivity checking: takes an actually observed
`KernelWhnf::whnf` call in `calls` (together with `Core.Tm` representation of its input) rather
than universally quantifying over all `rulesJ.whnf` derivations, avoiding the `Red.refl` vs
`Red.betaGate` contradiction while remaining compatible with `Core.Ctx.stagedOver`. -/
structure PosAugBridgeObs (T : OracleTables) (cS : Core.ScopedCtx)
    (ctx : NestCtx .anon) (calls : List (Call F)) (rc : SV) : Prop where
  whnfFreeNestOcc : ∀ d e w, (oracleOps T).whnf cS.env d e = .ok w →
    e.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false →
    w.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false
  whnfObs : ∀ {d_circ dep : Nat} {Γ : Nat → KExpr} {e_raw e_nest : KExpr}
      {dom types wv : SV} {h₁ h₂ : Heap F},
    Core.RCRep cS.t cS.lim h₁ rc →
    Core.TypesRep cS.κ Γ h₁ d_circ types →
    Core.GhostScoped Γ d_circ →
    Core.Tm cS.κ d_circ Γ h₁ 0 e_raw dom →
    ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ wv h₂ →
    PosRel ctx d_circ dep e_raw e_nest →
    ∃ w_raw w_nest,
      Core.Tm cS.κ d_circ Γ h₂ 0 w_raw wv ∧
      (oracleOps T).whnf cS.env dep e_nest = .ok w_nest ∧
      PosRel ctx d_circ dep w_raw w_nest

private theorem klength_tm_u {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {k : Nat}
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

private theorem kdrop_tm_u {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {k : Nat}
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

/-- `stagedOver`-compatible `check_valid_ind_app` arity and index-freedom extraction. -/
theorem check_valid_ind_app_arity_and_idxFree_staged {cS : Core.ScopedCtx} {ctx : NestCtx .anon}
    {calls : List (Call F)} {d : Nat} {Γ : Nat → KExpr} {a : Bytes.Address} {args_raw : List KExpr}
    {caddr us pargs blocks tlen r : SV} {hStart h h' : Heap F} {nIdx : Nat}
    (hcaddrNotMem : ∀ {a₀ : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      cS.κ (ixAddr a₀) ≠ Core.unresolvedKey →
      Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a₀ ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
      ctx.names.contains (cS.κ (ixAddr a₀)) = false)
    (hgetCi : ∀ {ptr : SV} {h₀ h₁ : Heap F} {cnl cty cnp cni cnc cuns cblk cidx : SV},
      Bytes.RepAddressRef addrTy h₀ a caddr →
      ObservedIn calls "Ingress::get_ci" [caddr] h₀ ptr h₁ →
      loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]) →
      cnp = .field (ctx.nP : F) ∧ cni = .field (nIdx : F))
    (hext : Heap.Extends hStart h)
    (hca : Bytes.RepAddressRef addrTy h a caddr)
    (hargs : RepList kexprListEnum (fun h₀ X p₀ => Core.Tm cS.κ d Γ h₀ 0 X p₀) h args_raw pargs)
    (hargs_lt : args_raw.length < 18446744069414584321)
    (hsum_lt : ctx.nP + nIdx < 18446744069414584321)
    (hvalid : ObservedIn calls "KernelCheck::check_valid_ind_app" [caddr, us, pargs, blocks, tlen] h r h') :
    args_raw.length = ctx.nP + nIdx ∧
      ∀ x ∈ args_raw.drop ctx.nP, exprMentionsAny ctx.names x = false := by
  obtain ⟨cs, ev, _, hsub⟩ := hvalid
  match Obs.«KernelCheck::check_valid_ind_app».obs ev with
  | .run (ev17 := ev_ci) (ld11 := ld_ci) (ev100 := ev_lvls) (ev148 := ev_len)
      (op170 := op_add) (heq173 := heq_len) (ev187 := ev_bvars) (ev257 := ev_drop)
      (ev243 := ev_any) (heq287 := hvany) (hc292 := hc) .. =>
    obtain ⟨hcnp, hcni⟩ := hgetCi hca
      ⟨_, ev_ci, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩ ld_ci
    subst hcnp hcni
    have e1 := ev_ci.heap_extends.trans ev_lvls.heap_extends
    have hargs1 := hargs.mono (fun _ _ _ _ ext r => r.mono ext) e1
    obtain ⟨hvlen, hm138⟩ := klength_tm_u ev_len hargs1
    subst hm138
    rw [Decl.evalBinOp_add_nat ctx.nP nIdx op_add, hvlen] at heq_len
    have hlenEq : args_raw.length = ctx.nP + nIdx := by
      have hcast : ((args_raw.length : Nat) : F) = ((ctx.nP + nIdx : Nat) : F) := by
        simpa [Nat.cast_add] using Aiur.Value.field.inj heq_len
      have h1 : ZMod.val (args_raw.length : F) = args_raw.length := ZMod.val_natCast_of_lt hargs_lt
      have h2 : ZMod.val ((ctx.nP + nIdx : Nat) : F) = ctx.nP + nIdx := ZMod.val_natCast_of_lt hsum_lt
      have := congrArg ZMod.val hcast
      omega
    have e2 := ev_bvars.heap_extends
    have hargs2 := hargs1.mono (fun _ _ _ _ ext r => r.mono ext) e2
    obtain ⟨_, hdropRep, hm247⟩ := kdrop_tm_u (by omega) ev_drop hargs2
    subst hm247
    rw [hvany] at ev_any
    exact ⟨hlenEq, list_any_mentions_block_zero_any_staged hcaddrNotMem
      (hext.trans (e1.trans e2)) hdropRep
      ⟨_, ev_any, hsub _ (by simp [hc]), fun _ hx => hsub _ (by simp [hc, hx])⟩⟩

private theorem forall₂_drop_u {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β},
      List.Forall₂ R xs ys → List.Forall₂ R (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], .nil => .nil
  | n + 1, _ :: _, _ :: _, .cons _ h => forall₂_drop_u n h

/-- `NoLetHeap`-free, `stagedOver`-compatible, observed-only `PosFieldOk` extraction from
`PosAugTrace`: requires neither `[cS.TableKeyed]` nor `NoLetHeap` nor raw `rulesJ.whnf` transport.
Also returns `k ≠ .ordinary → nonOrd ≠ .field 0` simultaneously. -/
theorem posFieldOk_of_posAugTrace_obs
    {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {b : Bytes.Address} {rc blocks : SV} {hStart : Heap F}
    {calls : List (Call F)}
    (hwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hnd : ctx.names.Nodup)
    (hparamsLen : ctx.params.length = ctx.nP)
    (hbas : ∀ h, Heap.Extends hStart h → RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b] blocks)
    (hobsWhnf : PosAugBridgeObs T cS ctx calls rc)
    (hcont : ∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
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
        ∃ fuel₀, ContKeyOk eqLvl (oracleOps T) cS.env ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE) :
    ∀ {d : Nat} {types dom nonOrd : SV} {h h' : Heap F},
      PosAugTrace calls rc blocks d types dom nonOrd h h' →
      ∀ {d_circ dep kb : Nat} {Γ : Nat → KExpr} {e_raw e_nest : KExpr},
        Heap.Extends hStart h →
        Core.RCRep cS.t cS.lim h rc →
        Core.TypesRep cS.κ Γ h d_circ types →
        Core.GhostScoped Γ d_circ →
        Core.Tm cS.κ d_circ Γ h 0 e_raw dom →
        PosRel ctx d_circ dep e_raw e_nest →
        ∃ fuelMin : Nat, ∀ fuel ≥ fuelMin,
          ∃ k w,
            PosFieldOk eqLvl (oracleOps T) cS.env ctx fuel [] [] dep kb e_nest k w ∧
            (k ≠ .ordinary → nonOrd ≠ .field 0) := by
  have hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      cS.κ (ixAddr a) ≠ Core.unresolvedKey → Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocks] h₀ (.field 0) h₁ →
      ctx.names.contains (cS.κ (ixAddr a)) = false :=
    fun h1 h2 h3 h4 => caddrNotMem_staged hwf hlf hmeta hgood hbas h1 h2 h3 h4
  have hmemPos : ∀ {a : Bytes.Address} {caddr ptr cnl cty cnp cni cnc cuns cblk cidx : SV}
      {h₀ h₁ h₂ : Heap F},
      cS.κ (ixAddr a) ≠ Core.unresolvedKey → Heap.Extends hStart h₀ →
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
          cnp' = .field (ctx.nP : F) ∧ cni' = .field (nIdx : F)) :=
    fun h1 h2 h3 h4 h5 h6 => memBlockPos_staged hlf hmeta hgood hbas h1 h2 h3 h4 h5 h6
  have hmemNeg : ∀ {a : Bytes.Address} {caddr ptr cnl cty cnp cni cnc cuns cblk cidx vmem : SV}
      {h₀ h₁ h₂ : Heap F},
      cS.κ (ixAddr a) ≠ Core.unresolvedKey → Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a caddr →
      ObservedIn calls "Ingress::get_ci" [caddr] h₀ ptr h₁ →
      loadValue h₁ ptr = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [cnl, cty, cnp, cni, cnc, cuns, cblk, cidx]) →
      ObservedIn calls "KernelCheck::addr_list_contains" [blocks, cblk] h₁ vmem h₂ →
      vmem ≠ .field 1 →
      ctx.names.contains (cS.κ (ixAddr a)) = false ∧
        ∃ nPc : Nat, cnp = .field (nPc : F) ∧ nPc < 18446744069414584321 :=
    fun h1 h2 h3 h4 h5 h6 h7 => memBlockNeg_staged hwf hlf hmeta hgood hbas h1 h2 h3 h4 h5 h6 h7
  have hnotPiFvar : ∀ (i : Nat) (ty : KExpr) (args : List KExpr) (a b : KExpr) (bm : BinderMeta),
      Expr.mkAppN (.fvar i ty) args ≠ .forallE a b bm := by
    intro i ty args a b bm hEq
    cases args using List.reverseRecOn with
    | nil => simp [Expr.mkAppN] at hEq
    | append_singleton xs x => rw [mkAppN_append_u] at hEq; simp [Expr.mkAppN] at hEq
  have hnotPiConst : ∀ (c : KKey) (us : List Level) (args : List KExpr) (a b : KExpr) (bm : BinderMeta),
      Expr.mkAppN (.const c us) args ≠ .forallE a b bm := by
    intro c us args a b bm hEq
    cases args using List.reverseRecOn with
    | nil => simp [Expr.mkAppN] at hEq
    | append_singleton xs x => rw [mkAppN_append_u] at hEq; simp [Expr.mkAppN] at hEq
  have hallFree : ∀ {xs ys : List KExpr}, List.Forall₂ (PosRelExpr ctx) xs ys →
      (∀ x ∈ xs, exprMentionsAny ctx.names x = false) →
      ys.all (fun y => !y.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true := by
    intro xs ys h
    induction h with
    | nil => intro _; rfl
    | @cons x y _ _ hxy _ ih =>
      intro hall
      have hx := hall _ List.mem_cons_self
      have hy : y.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
        rw [hxy.nestOcc_eq_mentionsAny]; exact hx
      simp [hy, ih (fun z hz => hall z (List.mem_cons_of_mem _ hz))]
  intro d types dom nonOrd h h' tr
  induction tr with
  | free hzero =>
    intro d_circ dep kb Γ e_raw e_nest hext _ _ _ htm hrel
    have hfree_raw := expr_mentions_block_zero_any_staged hcaddrNotMem hext htm hzero
    have hfree_nest : e_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
      rw [hrel.2.2.nestOcc_eq_mentionsAny, hfree_raw]
    obtain ⟨w, hw⟩ := oracleOps_whnf_exists (T := T) (env := cS.env) (d := dep) (e := e_nest) ⟨e_nest, .refl⟩
    have hw_free : w.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false :=
      hobsWhnf.whnfFreeNestOcc dep e_nest w hw hfree_nest
    exact ⟨1, fun fuel hfl => by
      cases fuel with
      | zero => omega
      | succ f => exact ⟨.ordinary, _, .const (prog := []) hw (by simpa using hw_free), fun h => absurd rfl h⟩⟩
  | whnfFree hdom _ hwhnf hw =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e01 := hdom.heap_extends
    obtain ⟨w_raw, w_nest, hw_tm, hwh, _, _, hre⟩ :=
      hobsWhnf.whnfObs (hrc.mono e01) (hty.mono e01) hsc (htm.mono e01) hwhnf hrel
    have hfree_raw := expr_mentions_block_zero_any_staged hcaddrNotMem
      (hext.trans (e01.trans hwhnf.heap_extends)) hw_tm hw
    have hfree_nest : w_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
      rw [hre.nestOcc_eq_mentionsAny, hfree_raw]
    exact ⟨1, fun fuel hfl => by
      cases fuel with
      | zero => omega
      | succ f => exact ⟨.ordinary, _, .const (prog := []) hwh (by simpa using hfree_nest), fun h => absurd rfl h⟩⟩
  | pi hdom _ hwhnf hw _ hload hidom hcons hrec ih =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e01 := hdom.heap_extends
    have e12 := hwhnf.heap_extends
    have e23 := hw.heap_extends
    have e34 := hidom.heap_extends
    obtain ⟨w_raw, w_nest, hw_tm, hwh, hnp, hdep, hre⟩ :=
      hobsWhnf.whnfObs (hrc.mono e01) (hty.mono e01) hsc (htm.mono e01) hwhnf hrel
    cases hocc : w_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) with
    | false =>
      exact ⟨1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f => exact ⟨.ordinary, _, .const (prog := []) hwh (by simpa using hocc), fun h => absurd rfl h⟩⟩
    | true =>
      obtain ⟨a_raw, b_raw, ℓ, rfl, ha_tm, hb_tm, _⟩ := (hw_tm.mono e23).forallE_of_load hload
      obtain ⟨a_nest, b_nest, bm, rfl, ha_rel, hb_rel⟩ := hre.inv_forallE_left
      have ha_free_raw := expr_mentions_block_zero_any_staged hcaddrNotMem
        (hext.trans (e01.trans (e12.trans e23))) ha_tm hidom
      have ha_free_nest : a_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false := by
        rw [ha_rel.nestOcc_eq_mentionsAny, ha_free_raw]
      have hrelStep := (PosRel.hrelForall ⟨hnp, hdep, hre⟩).2
      have e14 := e01.trans (e12.trans (e23.trans e34))
      obtain ⟨e5, hΓ', hsc'⟩ := Decl.push_binder_types (ha_tm.mono e34) (hty.mono e14) hsc
      have hb_tm' : Core.Tm cS.κ (d_circ + 1) (Core.Ghost.extend Γ d_circ a_raw) _ 0
          (b_raw.instantiate1 (.fvar d_circ a_raw)) _ :=
        (hb_tm.mono (e34.trans e5)).open_body (Core.Ghost.extend_at Γ d_circ a_raw)
          (Core.Ghost.extend_below Γ d_circ a_raw)
      rw [← hcons] at e5 hΓ' hb_tm'
      obtain ⟨fMin, hih⟩ := ih (kb := kb + 1)
        (hext.trans (e14.trans e5))
        (hrc.mono (e14.trans e5)) hΓ' hsc' hb_tm' hrelStep
      exact ⟨fMin + 1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f =>
          obtain ⟨k, nb, hpk, hnon⟩ := hih f (by omega)
          exact ⟨k, .forallE a_nest (nb.abstract1 dep) bm,
            .pi hwh (by simpa using hocc) (by simpa using ha_free_nest) hpk, hnon⟩⟩
  | memberApp hdom _ hwhnf hw _ hloadW hnotPi hspine hloadH hci hloadCi hmem hlen hvalid =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e01 := hdom.heap_extends
    have e12 := hwhnf.heap_extends
    have e23 := hw.heap_extends
    have e34 := hspine.heap_extends
    obtain ⟨w_raw, w_nest, hw_tm, hwh, _, _, hre⟩ :=
      hobsWhnf.whnfObs (hrc.mono e01) (hty.mono e01) hsc (htm.mono e01) hwhnf hrel
    cases hocc : w_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) with
    | false =>
      exact ⟨1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f => exact ⟨.ordinary, _, .const (prog := []) hwh (by simpa using hocc), fun h => absurd rfl h⟩⟩
    | true =>
      obtain ⟨H, args_raw, hH_tm, hargs_rep, rfl, hargs_lt⟩ :=
        collect_spine_tm_bounded hgood.bounded hspine (hw_tm.mono e23)
      obtain ⟨a, us_raw, _, rfl, hne_unres, ha_ref, _, _⟩ := tm_const_resolved_of_load hH_tm hloadH
      have hext4 := hext.trans (e01.trans (e12.trans (e23.trans e34)))
      obtain ⟨m, nIdx, hm, hname, harity, hsum_lt, hgetCi⟩ :=
        hmemPos hne_unres hext4 ha_ref hci hloadCi hmem
      obtain ⟨hge, ty, idx_args_nest, rfl, hfor_idx⟩ :=
        hre.inv_mkAppN_const_member hnd hm hname args_raw
      have e47 := hci.heap_extends.trans (hmem.heap_extends.trans hlen.heap_extends)
      have ha_ref7 := Bytes.repAddressRef_heapMono₂ addrTy e47 ha_ref
      have hargs_rep7 := hargs_rep.mono (fun _ _ _ _ ext r => r.mono ext) e47
      obtain ⟨hlenEq, hdropFree⟩ :=
        check_valid_ind_app_arity_and_idxFree_staged hcaddrNotMem hgetCi (hext4.trans e47) ha_ref7
          hargs_rep7 hargs_lt hsum_lt hvalid
      have hhole : nestHoleAt ctx [] (ctx.nP + m) =
          some ⟨⟨ctx.names[m]'hm, ctx.lps.map .param, ctx.params⟩, ctx.nP⟩ := by
        simp [nestHoleAt, NestCtx.rootHoles, hm]
      have hfn : (Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest).getAppFn =
          .fvar (ctx.nP + m) ty := by rw [Expr.getAppFn_mkAppN]; rfl
      have hargsNest : (Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest).getAppArgs =
          idx_args_nest := by rw [Expr.getAppArgs_mkAppN]; rfl
      have hidxFree : idx_args_nest.all
          (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true :=
        hallFree hfor_idx hdropFree
      have hlenIdx : idx_args_nest.length + ctx.params.length = nestArity ctx (ctx.names[m]'hm) := by
        have hlenDrop : idx_args_nest.length = (args_raw.drop ctx.nP).length := hfor_idx.length_eq.symm
        rw [hlenDrop, List.length_drop, hparamsLen, hname, ← harity]; omega
      exact ⟨1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f =>
          exact ⟨_, Expr.mkAppN (.fvar (ctx.nP + m) ty) idx_args_nest,
            .holeApp hwh (by simpa using hocc) (hnotPiFvar _ _ _) hfn hhole
              (by simpa [hargsNest] using hidxFree) (by simpa [hargsNest] using hlenIdx),
            fun _ => by intro h0; exact one_ne_zero (Aiur.Value.field.inj h0)⟩⟩
  | contApp hdom _ hwhnf hw _ hloadW hnotPi hspine hloadH hci hloadCi hnotMem hvmem halen hge hdrop hidxFreeV _ =>
    intro d_circ dep kb Γ e_raw e_nest hext hrc hty hsc htm hrel
    have e01 := hdom.heap_extends
    have e12 := hwhnf.heap_extends
    have e23 := hw.heap_extends
    have e34 := hspine.heap_extends
    obtain ⟨w_raw, w_nest, hw_tm, hwh, _, _, hre⟩ :=
      hobsWhnf.whnfObs (hrc.mono e01) (hty.mono e01) hsc (htm.mono e01) hwhnf hrel
    cases hocc : w_nest.nestOcc ctx.names ctx.nP (ctx.hiAt 0) with
    | false =>
      exact ⟨1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f => exact ⟨.ordinary, _, .const (prog := []) hwh (by simpa using hocc), fun h => absurd rfl h⟩⟩
    | true =>
      obtain ⟨H, args_raw, hH_tm, hargs_rep, rfl, hargs_lt⟩ :=
        collect_spine_tm_bounded hgood.bounded hspine (hw_tm.mono e23)
      obtain ⟨a, us_raw, _, rfl, hne_unres, ha_ref, _, _⟩ := tm_const_resolved_of_load hH_tm hloadH
      have hext4 := hext.trans (e01.trans (e12.trans (e23.trans e34)))
      obtain ⟨hnotMemKey, nPc, hcnp, hnPc_lt⟩ :=
        hmemNeg hne_unres hext4 ha_ref hci hloadCi hnotMem hvmem
      subst hcnp
      obtain ⟨args_nest, rfl, hfor_args⟩ := hre.inv_mkAppN_const_nonMember hnotMemKey args_raw
      have e46 := hci.heap_extends.trans hnotMem.heap_extends
      have hargs_rep6 := hargs_rep.mono (fun _ _ _ _ ext r => r.mono ext) e46
      obtain ⟨_, evLen, _, _⟩ := halen
      obtain ⟨hvalLen, hm67⟩ := klength_tm_u evLen hargs_rep6
      subst hm67
      rw [hvalLen] at hge
      obtain ⟨_, evGe, _, _⟩ := hge
      obtain ⟨_, _, hltSpec, _, _⟩ := Lib.less_than_fields_field evGe
      have hnPc_le_raw : nPc ≤ args_raw.length := by
        have h1 : ZMod.val (args_raw.length : F) = args_raw.length := ZMod.val_natCast_of_lt hargs_lt
        have h2 : ZMod.val (nPc : F) = nPc := ZMod.val_natCast_of_lt hnPc_lt
        have hneLt : ¬ (ZMod.val (args_raw.length : F) < ZMod.val (nPc : F)) := by
          intro hlt; cases hltSpec.2 hlt
        omega
      have hnPc_le : nPc ≤ args_nest.length := by rw [← hfor_args.length_eq]; exact hnPc_le_raw
      have hargs_rep8 := hargs_rep6.mono (fun _ _ _ _ ext r => r.mono ext) evGe.heap_extends
      obtain ⟨_, evDrop, _, _⟩ := hdrop
      obtain ⟨_, hdropRep, hm89⟩ := kdrop_tm_u hnPc_lt evDrop hargs_rep8
      subst hm89
      have hext8 := hext4.trans (e46.trans evGe.heap_extends)
      have hdropFreeRaw := list_any_mentions_block_zero_any_staged hcaddrNotMem hext8 hdropRep hidxFreeV
      have hdropFreeNest : (args_nest.drop nPc).all
          (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true :=
        hallFree (forall₂_drop_u nPc hfor_args) hdropFreeRaw
      obtain ⟨nIdx, ctyE, ctors, hnc, hres, hnq, hscope, hinst, hlenA, fuel₀, hck⟩ :=
        hcont hnotMemKey hnPc_le hdropFreeNest hocc
      have hfn : (Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest).getAppFn =
          .const (cS.κ (ixAddr a)) us_raw := by rw [Expr.getAppFn_mkAppN]; rfl
      have hargsNest : (Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest).getAppArgs =
          args_nest := by rw [Expr.getAppArgs_mkAppN]; rfl
      exact ⟨fuel₀ + 1, fun fuel hfl => by
        cases fuel with
        | zero => omega
        | succ f =>
          exact ⟨.nested (kb != 0),
            Expr.mkAppN (.const (cS.κ (ixAddr a)) us_raw) args_nest,
            .contApp (prog := []) hwh (by simpa using hocc) (hnotPiConst _ _ _) hfn
              hnotMemKey hnc hres
              (by rw [hargsNest]; exact hnPc_le)
              (by rw [hargsNest]; simpa using hdropFreeNest) hnq
              (by rw [hargsNest]; simpa using hscope)
              (by rw [hargsNest]; simpa using hinst)
              (by rw [hargsNest]; exact hlenA)
              (by rw [hargsNest]; exact hck.mono_fuel (fuel' := f) (by omega)),
            fun _ => by intro h0; exact one_ne_zero (Aiur.Value.field.inj h0)⟩⟩

/-- Lifts `posFieldOk_of_posAugTrace_obs` across `PosFieldsTrace` (`forallE` and `letE` steps)
to produce `FieldsPosOk` at any sufficiently large fuel `fuel ≥ fuelMin` without `NoLetHeap` or
`[cS.TableKeyed]`. -/
theorem fieldsPosOk_of_posFieldsTrace_obs
    {eqLvl : Level → Level → CheckM .anon Bool}
    {T : OracleTables} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {b : Bytes.Address} {rc blocks : SV} {hStart : Heap F}
    {calls : List (Call F)}
    (hwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hnd : ctx.names.Nodup)
    (hparamsLen : ctx.params.length = ctx.nP)
    (hbas : ∀ h, Heap.Extends hStart h → RepList addrListEnum (Bytes.RepAddressRef addrTy) h [b] blocks)
    (hobsWhnf : PosAugBridgeObs T cS ctx calls rc)
    (hcont : ∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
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
        ∃ fuel₀, ContKeyOk eqLvl (oracleOps T) cS.env ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE) :
    ∀ {types tyV : SV} {h h' : Heap F},
      PosFieldsTrace calls rc blocks types tyV h h' →
      ∀ {nF i d_circ base : Nat} {Γ : Nat → KExpr} {e_raw e_nest : KExpr}
        {bs : List (KExpr × BinderMeta)} {body_nest : KExpr},
        Heap.Extends hStart h →
        Core.RCRep cS.t cS.lim h rc →
        Core.TypesRep cS.κ Γ h d_circ types →
        Core.GhostScoped Γ d_circ →
        Core.Tm cS.κ d_circ Γ h 0 e_raw tyV →
        PosRel ctx d_circ (base + i) e_raw e_nest →
        e_nest.stripPis nF = some (bs, body_nest) →
        ∃ fuelMin : Nat, ∀ fuel ≥ fuelMin,
          ∃ ks nds cur,
            FieldsPosOk eqLvl (oracleOps T) cS.env ctx fuel [] [] base nF i e_nest ks nds cur := by
  intro types tyV h h' tr
  induction tr with
  | @forallE d nonOrd types ty dom body bi h h₁ h₂ h₃ h' hload haug hnonOrd hcons hrest ih =>
    intro nF i d_circ base Γ e_raw e_nest bs body_nest hext hrc hty hsc htm hrel hstrip
    cases nF with
    | zero =>
      exact ⟨0, fun _ _ => ⟨[], [], e_nest, .nil⟩⟩
    | succ nF' =>
      obtain ⟨a_raw, b_raw, ℓ, rfl, ha_tm, hb_tm, _⟩ := htm.forallE_of_load hload
      obtain ⟨a_nest, b_nest, bm, rfl, ha_rel, hb_rel⟩ := hrel.2.2.inv_forallE_left
      simp only [Expr.stripPis] at hstrip
      obtain ⟨⟨bs', body'⟩, hstrip', _⟩ := Option.map_eq_some_iff.mp hstrip
      obtain ⟨fDom, hdomOk⟩ := posFieldOk_of_posAugTrace_obs (eqLvl := eqLvl) (T := T)
        hwf hlf hmeta hgood hnd hparamsLen hbas hobsWhnf hcont
        haug hext hrc hty hsc ha_tm ⟨hrel.1, hrel.2.1, ha_rel⟩
      have e01 := haug.heap_extends
      have e12 : Heap.Extends h₁ h₂ := by
        rcases hnonOrd with ⟨_, rfl⟩ | ⟨_, hhas⟩
        · exact Heap.Extends.refl _
        · exact hhas.heap_extends
      have e02 := e01.trans e12
      obtain ⟨e3, hΓ', hsc'⟩ := Decl.push_binder_types (ha_tm.mono e02) (hty.mono e02) hsc
      have hb_tm' : Core.Tm cS.κ (d_circ + 1) (Core.Ghost.extend Γ d_circ a_raw) _ 0
          (b_raw.instantiate1 (.fvar d_circ a_raw)) _ :=
        (hb_tm.mono (e02.trans e3)).open_body (Core.Ghost.extend_at Γ d_circ a_raw)
          (Core.Ghost.extend_below Γ d_circ a_raw)
      rw [← hcons] at e3 hΓ' hb_tm'
      have hrelStep : PosRel ctx (d_circ + 1) (base + (i + 1))
          (b_raw.instantiate1 (.fvar d_circ a_raw)) (b_nest.instantiate1 (.fvar (base + i) a_nest)) := by
        have hs := (PosRel.hrelForall hrel).2
        simpa [Nat.add_assoc] using hs
      have hstripInst : ∃ bs2 body2, (b_nest.instantiate1 (.fvar (base + i) a_nest)).stripPis nF' =
          some (bs2, body2) := by
        have hgo : ∀ (m : Nat) (x v : KExpr) (k : Nat) (bs0 : List (KExpr × BinderMeta)) (r0 : KExpr),
            x.stripPis m = some (bs0, r0) → ∃ bs1 r1, (x.instantiate1 v k).stripPis m = some (bs1, r1) := by
          intro m
          induction m with
          | zero => intro x v k _ _ _; exact ⟨[], x.instantiate1 v k, rfl⟩
          | succ m ihm =>
            intro x v k bs0 r0 hs
            cases x with
            | forallE dx bx bmx =>
              simp only [Expr.stripPis] at hs
              obtain ⟨⟨rs, tl⟩, hrs, _⟩ := Option.map_eq_some_iff.mp hs
              obtain ⟨bs1, r1, h1⟩ := ihm bx v (k + 1) rs tl hrs
              exact ⟨(dx.instantiate1 v k, bmx) :: bs1, r1, by simp [Expr.instantiate1, Expr.stripPis, h1]⟩
            | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
              simp [Expr.stripPis] at hs
        exact hgo nF' b_nest (.fvar (base + i) a_nest) 0 bs' body' hstrip'
      obtain ⟨bs2, body2, hstrip2⟩ := hstripInst
      obtain ⟨fRest, hrestOk⟩ := ih (nF := nF') (i := i + 1) (d_circ := d_circ + 1) (base := base)
        (hext.trans (e02.trans e3)) (hrc.mono (e02.trans e3)) hΓ' hsc' hb_tm' hrelStep hstrip2
      refine ⟨max fDom fRest, fun fuel hfl => ?_⟩
      obtain ⟨k, nd, hdom, _⟩ := hdomOk fuel (le_trans (Nat.le_max_left _ _) hfl)
      obtain ⟨ks, nds, cur, hrf⟩ := hrestOk fuel (le_trans (Nat.le_max_right _ _) hfl)
      exact ⟨k :: ks, (nd, bm) :: nds, cur, .cons hdom hrf⟩
  | @letE types ty lt v b b' h h₁ h' hload hinst hrest ih =>
    intro nF i d_circ base Γ e_raw e_nest bs body_nest hext hrc hty hsc htm hrel hstrip
    obtain ⟨_, v_raw, b_raw, rfl, _, hv_tm, hb_tm⟩ := htm.letE_of_load hload
    have htm' := posRel_hletTm (hinstBd_of_coreGood_sub hgood) hv_tm hb_tm hinst
    exact ih (hext.trans hinst.heap_extends) (hrc.mono hinst.heap_extends)
      (hty.mono hinst.heap_extends) hsc htm' hrel hstrip
  | other hload hnotPi hnotLet =>
    intro nF i d_circ base Γ e_raw e_nest bs body_nest _ _ _ _ htm hrel hstrip
    cases nF with
    | zero => exact ⟨0, fun _ _ => ⟨[], [], e_nest, .nil⟩⟩
    | succ _ =>
      exfalso
      cases hstripE : e_nest with
      | forallE a_n b_n bm =>
        rw [hstripE] at hrel
        obtain ⟨a_raw, b_raw, bm_raw, hEq⟩ : ∃ a_raw b_raw bm_raw, e_raw = .forallE a_raw b_raw bm_raw := by
          cases hre : hrel.2.2 with
          | forallE _ _ => exact ⟨_, _, _, rfl⟩
        cases htm with
        | forallE cell _ _ _ =>
          rw [Core.loadValue_enum_cell cell] at hload
          injection hload with hv
          exact hnotPi [_, _, _] rfl hv.symm
        | letE cell _ _ _ =>
          rw [Core.loadValue_enum_cell cell] at hload
          injection hload with hv
          exact hnotLet [_, _, _] rfl hv.symm
        | bvarLocal _ _ _ | bvarFree _ _ _ _ | sort _ _ _ | const _ _ _ _ | app _ _ _
        | lam _ _ _ _ | litNat _ _ _ | litStr _ _ _ | proj _ _ _ => cases hEq
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rw [hstripE] at hstrip; simp [Expr.stripPis] at hstrip

/-- Deterministic pinned WHNF oracle built directly from observed `KernelWhnf::whnf` calls in
`calls` that transport cleanly across `PosRelExact` into `PosHeadRedExt cS.env ctx.names`. -/
noncomputable def obsWhnfPin (calls : List (Call F)) (cS : Core.ScopedCtx)
    (ctx : NestCtx .anon) (rc : SV) : Env .anon → Nat → Expr .anon → Option (Expr .anon) :=
  fun env dep e_nest =>
    open Classical in
    if h : env = cS.env ∧
        ∃ (d_circ : Nat) (Γ : Nat → KExpr) (e_raw w_raw w_nest : KExpr)
          (dom types wv : SV) (h₁ h₂ : Heap F),
          Core.RCRep cS.t cS.lim h₁ rc ∧
          Core.TypesRep cS.κ Γ h₁ d_circ types ∧
          Core.GhostScoped Γ d_circ ∧
          Core.Tm cS.κ d_circ Γ h₁ 0 e_raw dom ∧
          ObservedIn calls "KernelWhnf::whnf" [rc, dom, types] h₁ wv h₂ ∧
          Core.Tm cS.κ d_circ Γ h₂ 0 w_raw wv ∧
          PosRelExact ctx e_raw e_nest ∧
          PosHeadRedExt cS.env ctx.names dep e_nest w_nest ∧
          PosRelExact ctx w_raw w_nest then
      some (Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec h.2)))))
    else none

theorem obsWhnfPin_posHeadRedExt {calls : List (Call F)} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {rc : SV} {env : Env .anon} {dep : Nat} {e_nest w_nest : Expr .anon}
    (h : obsWhnfPin calls cS ctx rc env dep e_nest = some w_nest) :
    env = cS.env ∧ PosHeadRedExt cS.env ctx.names dep e_nest w_nest := by
  classical
  unfold obsWhnfPin at h
  split at h
  · next hc =>
    have hw := Option.some.inj h
    subst hw
    refine ⟨hc.1, ?_⟩
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec hc.2))))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hred, _⟩ := hsp
    exact hred
  · cases h

theorem oracleSound_obsWhnfPin {calls : List (Call F)} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {rc : SV} :
    OracleSound (mkPosOraclePinned (obsWhnfPin calls cS ctx rc)) := by
  apply oracleSound_mkPosOraclePinned
  intro env dep e w hw
  obtain ⟨rfl, hred⟩ := obsWhnfPin_posHeadRedExt hw
  exact hred.toRed

theorem mkPosOraclePinned_obsWhnfPin_occDeep_false {calls : List (Call F)} {cS : Core.ScopedCtx}
    {ctx : NestCtx .anon} {rc : SV}
    (hin : MemberInertEnv cS.env ctx.names) :
    ∀ d e w, (oracleOps (mkPosOraclePinned (obsWhnfPin calls cS ctx rc))).whnf cS.env d e = .ok w →
      e.occDeep ctx.names = false → w.occDeep ctx.names = false :=
  mkPosOraclePinned_occDeep_false hin (fun _ _ _ h => (obsWhnfPin_posHeadRedExt h).2)

/-! ## Section 4: Recursor-Slot Closure for Both `form ≠ 2` (`kexpr_struct_eq`) and `form = 2` (`wrap_rel`) -/

/-- Structural wrapper-consumption relation ignoring `.fvar` type annotations, subsuming both
`Decl.ExprSemEq` (`kexpr_struct_eq = 1`), `resetMeta` agreement, and `Stage4Closure.WrapRelLean`
(`wrap_rel = 1` in `form = 2`). -/
inductive WrapRelSlot (find? : Key .anon → Option (ConstantInfo .anon)) :
    KExpr → KExpr → Prop where
  | bvar (i : Nat) : WrapRelSlot find? (.bvar i) (.bvar i)
  | fvar (i : Nat) (t t' : KExpr) : WrapRelSlot find? (.fvar i t) (.fvar i t')
  | sort {u u' : KLevel} : Core.LvEq u u' → WrapRelSlot find? (.sort u) (.sort u')
  | const {n : KKey} {us us' : List KLevel} :
      Core.LvEqList us us' → WrapRelSlot find? (.const n us) (.const n us')
  | lit (l : Ix.Kernel.Literal) : WrapRelSlot find? (.lit l) (.lit l)
  | app {f f' a a' : KExpr} :
      WrapRelSlot find? f f' → WrapRelSlot find? a a' →
      WrapRelSlot find? (.app f a) (.app f' a')
  | lam {t a t' b b' : KExpr} {m m' : BinderMeta} {k : Nat} :
      ConsumeLeanSteps find? k t a →
      WrapRelSlot find? a t' →
      WrapRelSlot find? b b' →
      WrapRelSlot find? (.lam t b m) (.lam t' b' m')
  | forallE {t a t' b b' : KExpr} {m m' : BinderMeta} {k : Nat} :
      ConsumeLeanSteps find? k t a →
      WrapRelSlot find? a t' →
      WrapRelSlot find? b b' →
      WrapRelSlot find? (.forallE t b m) (.forallE t' b' m')
  | letE {t v b t' v' b' : KExpr} {l l' : Ix.Kernel.LetMeta} :
      WrapRelSlot find? t t' → WrapRelSlot find? v v' → WrapRelSlot find? b b' →
      WrapRelSlot find? (.letE t v b l) (.letE t' v' b' l')
  | proj {s : KKey} {i : Nat} {e e' : KExpr} :
      WrapRelSlot find? e e' →
      WrapRelSlot find? (.proj s i e) (.proj s i e')

theorem WrapRelSlot.ofWrapRelLean {find? : Key .anon → Option (ConstantInfo .anon)}
    {e₁ e₂ : KExpr} (h : WrapRelLean find? e₁ e₂) : WrapRelSlot find? e₁ e₂ := by
  induction h with
  | bvar i => exact .bvar i
  | fvar _ _ => exact .fvar _ _ _
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ hc _ _ iht ihb => exact .lam hc iht ihb
  | forallE _ hc _ _ iht ihb => exact .forallE hc iht ihb
  | letE _ _ _ iht ihv ihb => exact .letE iht ihv ihb
  | proj _ ih => exact .proj ih

theorem WrapRelSlot.ofResetMetaEq {find? : Key .anon → Option (ConstantInfo .anon)} :
    ∀ {e₁ e₂ : KExpr}, e₁.resetMeta = e₂.resetMeta → WrapRelSlot find? e₁ e₂
  | .bvar i, .bvar j, h => by simp only [Expr.resetMeta, Expr.bvar.injEq] at h; subst h; exact .bvar i
  | .fvar i t₁, .fvar j t₂, h => by
    simp only [Expr.resetMeta, Expr.fvar.injEq] at h; rw [h.1]; exact .fvar j t₁ t₂
  | .sort u, .sort v, h => by
    simp only [Expr.resetMeta, Expr.sort.injEq] at h; subst h; exact .sort (Core.LvEq.refl u)
  | .const n us, .const m vs, h => by
    simp only [Expr.resetMeta, Expr.const.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact .const (Core.LvEqList.refl us)
  | .lit l₁, .lit l₂, h => by
    simp only [Expr.resetMeta, Expr.lit.injEq] at h; subst h; exact .lit l₁
  | .app f₁ a₁, .app f₂ a₂, h => by
    simp only [Expr.resetMeta, Expr.app.injEq] at h
    exact .app (WrapRelSlot.ofResetMetaEq h.1) (WrapRelSlot.ofResetMetaEq h.2)
  | .lam t₁ b₁ _, .lam t₂ b₂ _, h => by
    simp only [Expr.resetMeta, Expr.lam.injEq] at h
    exact .lam (.zero _) (WrapRelSlot.ofResetMetaEq h.1) (WrapRelSlot.ofResetMetaEq h.2.1)
  | .forallE t₁ b₁ _, .forallE t₂ b₂ _, h => by
    simp only [Expr.resetMeta, Expr.forallE.injEq] at h
    exact .forallE (.zero _) (WrapRelSlot.ofResetMetaEq h.1) (WrapRelSlot.ofResetMetaEq h.2.1)
  | .letE t₁ v₁ b₁ _, .letE t₂ v₂ b₂ _, h => by
    simp only [Expr.resetMeta, Expr.letE.injEq] at h
    exact .letE (WrapRelSlot.ofResetMetaEq h.1) (WrapRelSlot.ofResetMetaEq h.2.1)
      (WrapRelSlot.ofResetMetaEq h.2.2.1)
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂, h => by
    simp only [Expr.resetMeta, Expr.proj.injEq] at h
    obtain ⟨rfl, rfl, he⟩ := h
    exact .proj (WrapRelSlot.ofResetMetaEq he)
  | .bvar _, .fvar _ _, h | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h
  | .bvar _, .lam _ _ _, h | .bvar _, .forallE _ _ _, h | .bvar _, .letE _ _ _ _, h
  | .bvar _, .lit _, h | .bvar _, .proj _ _ _, h
  | .fvar _ _, .bvar _, h | .fvar _ _, .sort _, h | .fvar _ _, .const _ _, h | .fvar _ _, .app _ _, h
  | .fvar _ _, .lam _ _ _, h | .fvar _ _, .forallE _ _ _, h | .fvar _ _, .letE _ _ _ _, h
  | .fvar _ _, .lit _, h | .fvar _ _, .proj _ _ _, h
  | .sort _, .bvar _, h | .sort _, .fvar _ _, h | .sort _, .const _ _, h | .sort _, .app _ _, h
  | .sort _, .lam _ _ _, h | .sort _, .forallE _ _ _, h | .sort _, .letE _ _ _ _, h
  | .sort _, .lit _, h | .sort _, .proj _ _ _, h
  | .const _ _, .bvar _, h | .const _ _, .fvar _ _, h | .const _ _, .sort _, h | .const _ _, .app _ _, h
  | .const _ _, .lam _ _ _, h | .const _ _, .forallE _ _ _, h | .const _ _, .letE _ _ _ _, h
  | .const _ _, .lit _, h | .const _ _, .proj _ _ _, h
  | .app _ _, .bvar _, h | .app _ _, .fvar _ _, h | .app _ _, .sort _, h | .app _ _, .const _ _, h
  | .app _ _, .lam _ _ _, h | .app _ _, .forallE _ _ _, h | .app _ _, .letE _ _ _ _, h
  | .app _ _, .lit _, h | .app _ _, .proj _ _ _, h
  | .lam _ _ _, .bvar _, h | .lam _ _ _, .fvar _ _, h | .lam _ _ _, .sort _, h | .lam _ _ _, .const _ _, h
  | .lam _ _ _, .app _ _, h | .lam _ _ _, .forallE _ _ _, h | .lam _ _ _, .letE _ _ _ _, h
  | .lam _ _ _, .lit _, h | .lam _ _ _, .proj _ _ _, h
  | .forallE _ _ _, .bvar _, h | .forallE _ _ _, .fvar _ _, h | .forallE _ _ _, .sort _, h
  | .forallE _ _ _, .const _ _, h | .forallE _ _ _, .app _ _, h | .forallE _ _ _, .lam _ _ _, h
  | .forallE _ _ _, .letE _ _ _ _, h | .forallE _ _ _, .lit _, h | .forallE _ _ _, .proj _ _ _, h
  | .letE _ _ _ _, .bvar _, h | .letE _ _ _ _, .fvar _ _, h | .letE _ _ _ _, .sort _, h
  | .letE _ _ _ _, .const _ _, h | .letE _ _ _ _, .app _ _, h | .letE _ _ _ _, .lam _ _ _, h
  | .letE _ _ _ _, .forallE _ _ _, h | .letE _ _ _ _, .lit _, h | .letE _ _ _ _, .proj _ _ _, h
  | .lit _, .bvar _, h | .lit _, .fvar _ _, h | .lit _, .sort _, h | .lit _, .const _ _, h
  | .lit _, .app _ _, h | .lit _, .lam _ _ _, h | .lit _, .forallE _ _ _, h
  | .lit _, .letE _ _ _ _, h | .lit _, .proj _ _ _, h
  | .proj _ _ _, .bvar _, h | .proj _ _ _, .fvar _ _, h | .proj _ _ _, .sort _, h
  | .proj _ _ _, .const _ _, h | .proj _ _ _, .app _ _, h | .proj _ _ _, .lam _ _ _, h
  | .proj _ _ _, .forallE _ _ _, h | .proj _ _ _, .letE _ _ _ _, h | .proj _ _ _, .lit _, h => by
    simp [Expr.resetMeta] at h

private theorem consumeLeanSteps_instantiate1_u {find? : Key .anon → Option (ConstantInfo .anon)}
    {k : Nat} {t a : KExpr} (v : KExpr) (d : Nat) (h : ConsumeLeanSteps find? k t a) :
    ConsumeLeanSteps find? k (t.instantiate1 v d) (a.instantiate1 v d) := by
  have hmkAppN : ∀ (e : KExpr), Expr.mkAppN e.getAppFn e.getAppArgs = e := by
    intro e
    induction e with
    | app f a ihf _ =>
      simp only [Expr.getAppFn, Expr.getAppArgs, mkAppN_append_u]
      simp only [Expr.mkAppN]; exact congrArg (Expr.app · a) ihf
    | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rfl
  have hinstMk : ∀ (f : KExpr) (xs : List KExpr),
      (Expr.mkAppN f xs).instantiate1 v d = Expr.mkAppN (f.instantiate1 v d) (xs.map (·.instantiate1 v d)) := by
    intro f xs
    induction xs generalizing f with
    | nil => rfl
    | cons x xs ihx => exact ihx (.app f x)
  induction h with
  | zero g => exact .zero _
  | @step k' g a₁ b hhead h1 _ ih =>
    unfold consumeLeanOnce at h1
    cases hfn : g.getAppFn <;> simp only [hfn] at h1
    case const w us =>
      cases hargs : g.getAppArgs with
      | nil => simp only [hargs] at h1; cases h1
      | cons a' rest =>
        simp only [hargs] at h1
        split at h1
        · rename_i hcond
          obtain rfl := Option.some.inj h1
          have hmk : Expr.mkAppN (.const w us) (a' :: rest) = g := by
            rw [← hfn, ← hargs]; exact hmkAppN g
          have hinstG : g.instantiate1 v d =
              Expr.mkAppN (.const w us) (a'.instantiate1 v d :: rest.map (·.instantiate1 v d)) := by
            rw [← hmk, hinstMk]; rfl
          have hhead' : leanWrapperHead (g.instantiate1 v d) = true := by
            unfold leanWrapperHead
            rw [hinstG, Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
            simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, List.length_map]
            simp only [Bool.and_eq_true] at hcond
            exact hcond.1
          have h1' : consumeLeanOnce find? (g.instantiate1 v d) = some (a'.instantiate1 v d) := by
            unfold consumeLeanOnce
            rw [hinstG, Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
            simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, List.length_map]
            rw [ite_eq_left hcond]
          exact .step hhead' h1' ih
        · cases h1
    all_goals cases h1

theorem WrapRelSlot.instantiate1 {find? : Key .anon → Option (ConstantInfo .anon)}
    {e₁ e₂ v₁ v₂ : KExpr} (he : WrapRelSlot find? e₁ e₂) (hv : WrapRelSlot find? v₁ v₂) :
    ∀ d, WrapRelSlot find? (e₁.instantiate1 v₁ d) (e₂.instantiate1 v₂ d) := by
  induction he with
  | bvar i =>
    intro d
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> exact .bvar _
  | fvar i _ _ => intro _; exact .fvar i _ _
  | sort hu => intro _; exact .sort hu
  | const hus => intro _; exact .const hus
  | lit l => intro _; exact .lit l
  | app _ _ ihf iha => intro d; exact .app (ihf d) (iha d)
  | lam hc _ _ iht ihb =>
    intro d
    exact .lam (consumeLeanSteps_instantiate1_u v₁ d hc) (iht d) (ihb (d + 1))
  | forallE hc _ _ iht ihb =>
    intro d
    exact .forallE (consumeLeanSteps_instantiate1_u v₁ d hc) (iht d) (ihb (d + 1))
  | letE _ _ _ iht ihv ihb => intro d; exact .letE (iht d) (ihv d) (ihb (d + 1))
  | proj _ ih => intro d; exact .proj (ih d)

theorem WrapRelSlot.trans_resetMeta {find? : Key .anon → Option (ConstantInfo .anon)}
    {e₁ e₂ e₃ : KExpr} (h12 : WrapRelSlot find? e₁ e₂) (h23 : e₂.resetMeta = e₃.resetMeta) :
    WrapRelSlot find? e₁ e₃ := by
  induction h12 generalizing e₃ with
  | bvar i =>
    cases e₃ <;> simp [Expr.resetMeta] at h23; subst h23; exact .bvar i
  | fvar i _ _ =>
    cases e₃ <;> simp [Expr.resetMeta] at h23; rw [h23.1]; exact .fvar _ _ _
  | sort hu =>
    cases e₃ <;> simp [Expr.resetMeta] at h23; subst h23; exact .sort hu
  | const hus =>
    cases e₃ <;> simp [Expr.resetMeta] at h23; obtain ⟨rfl, rfl⟩ := h23; exact .const hus
  | lit l =>
    cases e₃ <;> simp [Expr.resetMeta] at h23; subst h23; exact .lit l
  | app _ _ ihf iha =>
    cases e₃ <;> simp [Expr.resetMeta] at h23; exact .app (ihf h23.1) (iha h23.2)
  | lam hc _ _ iht ihb =>
    cases e₃ <;> simp [Expr.resetMeta] at h23; exact .lam hc (iht h23.1) (ihb h23.2)
  | forallE hc _ _ iht ihb =>
    cases e₃ <;> simp [Expr.resetMeta] at h23; exact .forallE hc (iht h23.1) (ihb h23.2)
  | letE _ _ _ iht ihv ihb =>
    cases e₃ <;> simp [Expr.resetMeta] at h23
    exact .letE (iht h23.1) (ihv h23.2.1) (ihb h23.2.2.1)
  | proj _ ih =>
    cases e₃ <;> simp [Expr.resetMeta] at h23
    obtain ⟨rfl, rfl, he⟩ := h23; exact .proj (ih he)

theorem openPisAtFvars_of_wrapRelSlot {find? : Key .anon → Option (ConstantInfo .anon)} :
    ∀ (n d : Nat) {e₁ e₂ : KExpr} {fvs₁ : List KExpr} {rest₁ : KExpr},
      WrapRelSlot find? e₁ e₂ →
      openPisAtFvars n e₁ d = some (fvs₁, rest₁) →
      ∃ fvs₂ rest₂, openPisAtFvars n e₂ d = some (fvs₂, rest₂) ∧
        fvs₂.length = n ∧ WrapRelSlot find? rest₁ rest₂
  | 0, _, _, e₂, _, _, hr, hop => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨_, rfl⟩ := hop
    exact ⟨[], e₂, rfl, rfl, hr⟩
  | n + 1, d, e₁, e₂, fvs₁, rest₁, hr, hop => by
    cases hr with
    | @forallE t₁ a₁ t₂ b₁ b₂ m₁ m₂ k hc ht hb =>
      simp only [openPisAtFvars] at hop
      cases hrec : openPisAtFvars n (b₁.instantiate1 (.fvar d t₁)) (d + 1) with
      | none => rw [hrec] at hop; cases hop
      | some pair =>
        rw [hrec] at hop
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨_, rfl⟩ := hop
        have hb' := hb.instantiate1 (.fvar d t₁ t₂) 0
        obtain ⟨fvs₂, rest₂, hrec₂, hlen₂, hrest₂⟩ :=
          openPisAtFvars_of_wrapRelSlot n (d + 1) hb' hrec
        refine ⟨.fvar d t₂ :: fvs₂, rest₂, ?_, by simp [hlen₂], hrest₂⟩
        simp only [openPisAtFvars, hrec₂]
    | bvar _ | fvar _ _ _ | sort _ | const _ | lit _ | app _ _ | lam _ _ _ | letE _ _ _ | proj _ =>
      simp [openPisAtFvars] at hop

theorem WrapRelSlot.piResult_sort {find? : Key .anon → Option (ConstantInfo .anon)}
    {e₁ e₂ : KExpr} (hr : WrapRelSlot find? e₁ e₂) :
    ∀ {u : Level}, e₁.piResult = .sort u → ∃ u', e₂.piResult = .sort u' := by
  induction hr with
  | sort _ => intro u _; exact ⟨_, rfl⟩
  | forallE _ _ _ _ ihb => intro u h; exact ihb h
  | bvar _ | fvar _ _ _ | const _ | lit _ | app _ _ | lam _ _ _ | letE _ _ _ | proj _ =>
    intro u h; simp [Expr.piResult] at h

theorem WrapRelSlot.piResult_ne_sort {find? : Key .anon → Option (ConstantInfo .anon)}
    {e₁ e₂ : KExpr} (hr : WrapRelSlot find? e₁ e₂) :
    (∀ u, e₁.piResult ≠ .sort u) → ∀ u, e₂.piResult ≠ .sort u := by
  induction hr with
  | sort _ => intro h; exact absurd rfl (h _)
  | forallE _ _ _ _ ihb => intro h; exact ihb h
  | bvar _ | fvar _ _ _ | const _ | lit _ | app _ _ | lam _ _ _ | letE _ _ _ | proj _ =>
    intro _ u h; simp [Expr.piResult] at h

theorem WrapRelSlot.piBinders_length {find? : Key .anon → Option (ConstantInfo .anon)}
    {e₁ e₂ : KExpr} (hr : WrapRelSlot find? e₁ e₂) :
    e₂.piBinders.1.length = e₁.piBinders.1.length := by
  induction hr with
  | forallE _ _ _ _ ihb => simp [Expr.piBinders, ihb]
  | bvar _ | fvar _ _ _ | sort _ | const _ | lit _ | app _ _ | lam _ _ _ | letE _ _ _ | proj _ =>
    rfl

theorem WrapRelSlot.getAppFn_fvar {find? : Key .anon → Option (ConstantInfo .anon)}
    {e₁ e₂ : KExpr} (hr : WrapRelSlot find? e₁ e₂) :
    ∀ {p : Nat} {ty₁ : KExpr}, e₁.getAppFn = .fvar p ty₁ → ∃ ty₂, e₂.getAppFn = .fvar p ty₂ := by
  induction hr with
  | fvar _ _ _ => intro p ty₁ h; injection h with hp _; subst hp; exact ⟨_, rfl⟩
  | app _ _ ihf _ => intro p ty₁ h; exact ihf h
  | bvar _ | sort _ | const _ | lit _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ | proj _ =>
    intro _ _ h; simp [Expr.getAppFn] at h

theorem WrapRelSlot.getAppFn_const {find? : Key .anon → Option (ConstantInfo .anon)}
    {e₁ e₂ : KExpr} (hr : WrapRelSlot find? e₁ e₂) :
    ∀ {c : KKey} {us : List KLevel}, e₁.getAppFn = .const c us →
      ∃ us', e₂.getAppFn = .const c us' ∧ Core.LvEqList us us' := by
  induction hr with
  | const hus => intro c us h; injection h with hc hus'; subst hc hus'; exact ⟨_, rfl, hus⟩
  | app _ _ ihf _ => intro c us h; exact ihf h
  | bvar _ | fvar _ _ _ | sort _ | lit _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ | proj _ =>
    intro _ _ h; simp [Expr.getAppFn] at h

theorem WrapRelSlot.getAppArgs_forall₂ {find? : Key .anon → Option (ConstantInfo .anon)}
    {e₁ e₂ : KExpr} (hr : WrapRelSlot find? e₁ e₂) :
    List.Forall₂ (WrapRelSlot find?) e₁.getAppArgs e₂.getAppArgs := by
  induction hr with
  | app _ ha ihf _ =>
    simp only [Expr.getAppArgs]
    have hforApp : ∀ {xs₁ xs₂ ys₁ ys₂ : List KExpr},
        List.Forall₂ (WrapRelSlot find?) xs₁ xs₂ →
        List.Forall₂ (WrapRelSlot find?) ys₁ ys₂ →
        List.Forall₂ (WrapRelSlot find?) (xs₁ ++ ys₁) (xs₂ ++ ys₂) := by
      intro xs₁ xs₂ ys₁ ys₂ h1 h2
      induction h1 with
      | nil => exact h2
      | cons h _ ih => exact .cons h ih
    exact hforApp ihf (.cons ha .nil)
  | bvar _ | fvar _ _ _ | sort _ | const _ | lit _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ | proj _ =>
    exact .nil

/-- `MinorSlotAt` is preserved by `WrapRelSlot` (covering both `kexpr_struct_eq` and `wrap_rel`). -/
theorem minorSlotAt_of_wrapRelSlot {find? : Key .anon → Option (ConstantInfo .anon)}
    {nP d : Nat} {motPos : List Nat} {dom₁ dom₂ : KExpr}
    (hr : WrapRelSlot find? dom₁ dom₂)
    (hmin : MinorSlotAt nP motPos d dom₁) :
    MinorSlotAt nP motPos d dom₂ := by
  refine ⟨hr.piResult_ne_sort hmin.1, ?_⟩
  obtain ⟨s, hs⟩ := hmin.2
  unfold classReadMinor at hs
  dsimp only at hs
  cases hop₁ : openPisAtFvars dom₁.piBinders.1.length dom₁ d with
  | none => rw [hop₁] at hs; cases hs
  | some pair₁ =>
    rw [hop₁] at hs; simp only [bind, Option.bind] at hs
    cases hfn₁ : pair₁.2.getAppFn with
    | fvar p ty₁ =>
      rw [hfn₁] at hs; dsimp only at hs
      cases hcl : classOfMotiveVar nP motPos p with
      | none => rw [hcl] at hs; cases hs
      | some c =>
        rw [hcl] at hs; dsimp only at hs
        cases hlast₁ : pair₁.2.getAppArgs.getLast? with
        | none => rw [hlast₁] at hs; cases hs
        | some la₁ =>
          rw [hlast₁] at hs; dsimp only at hs
          cases hctor₁ : la₁.getAppFn with
          | const C us =>
            obtain ⟨fvs₂, concl₂, hop₂, _, hconcl⟩ := openPisAtFvars_of_wrapRelSlot _ d hr hop₁
            rw [← hr.piBinders_length] at hop₂
            obtain ⟨ty₂, hfn₂⟩ := hconcl.getAppFn_fvar hfn₁
            have hargs := hconcl.getAppArgs_forall₂
            have hlast₂ : ∃ la₂, concl₂.getAppArgs.getLast? = some la₂ ∧ WrapRelSlot find? la₁ la₂ := by
              have hgo : ∀ {xs ys : List KExpr}, List.Forall₂ (WrapRelSlot find?) xs ys →
                  ∀ {x}, xs.getLast? = some x → ∃ y, ys.getLast? = some y ∧ WrapRelSlot find? x y := by
                intro xs ys h
                induction h with
                | nil => intro _ hx; simp at hx
                | cons hxy hrest ih =>
                  intro x hx
                  cases hrest with
                  | nil => simp at hx; subst hx; exact ⟨_, rfl, hxy⟩
                  | cons _ _ =>
                    simp only [List.getLast?_cons_cons] at hx ⊢
                    exact ih hx
              exact hgo hargs hlast₁
            obtain ⟨la₂, hlast₂', hla⟩ := hlast₂
            obtain ⟨us', hctor₂, _⟩ := hla.getAppFn_const hctor₁
            obtain ⟨ihs, hrm⟩ := classReadMinor_of_shape hop₂ hfn₂ hcl hlast₂' hctor₂
            exact ⟨_, hrm⟩
          | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
          | lit _ | proj _ _ _ => rw [hctor₁] at hs; cases hs
    | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
    | lit _ | proj _ _ _ => rw [hfn₁] at hs; cases hs

private theorem consumeLeanSteps_zero_of_not_wrapper {find? : Key .anon → Option (ConstantInfo .anon)}
    {k : Nat} {t a : KExpr} (hc : ConsumeLeanSteps find? k t a)
    (hnot : leanWrapperHead t = false) :
    t = a := by
  cases hc with
  | zero _ => rfl
  | step hhead _ _ => rw [hnot] at hhead; cases hhead

/-- Extracts `MotiveSlotAt` across `WrapRelSlot` when the motive's major premise is headed by a
non-wrapper constant (such as an inductive former): preserves the target inductive `ind`, relates
level lists by `Core.LvEqList`, and relates parameter arguments pointwise by `WrapRelSlot`. -/
theorem motiveSlotAt_of_wrapRelSlot {find? : Key .anon → Option (ConstantInfo .anon)}
    {nPc : Key .anon → Nat} {dom₁ dom₂ : KExpr} {k₁ : ClassKey .anon}
    (hr : WrapRelSlot find? dom₁ dom₂)
    (hmot : MotiveSlotAt nPc dom₁ k₁)
    (hnotWrap : wrapperPinArity k₁.ind = none) :
    ∃ (k₂ : ClassKey .anon),
      MotiveSlotAt nPc dom₂ k₂ ∧
      k₂.ind = k₁.ind ∧
      Core.LvEqList k₁.lvls k₂.lvls ∧
      List.Forall₂ (WrapRelSlot find?) k₁.ds k₂.ds := by
  obtain ⟨⟨u₁, hres₁⟩, mdom₁, bm₁, hlast₁, hfn₁, htake₁⟩ := hmot
  have hlastPair : ∀ {e₁ e₂ : KExpr}, WrapRelSlot find? e₁ e₂ →
      ∀ {d₁ : KExpr} {b₁ : BinderMeta}, e₁.piBinders.1.getLast? = some (d₁, b₁) →
      ∃ d₂ b₂ a₁ k0, e₂.piBinders.1.getLast? = some (d₂, b₂) ∧
        ConsumeLeanSteps find? k0 d₁ a₁ ∧ WrapRelSlot find? a₁ d₂ := by
    intro e₁ e₂ h
    induction h with
    | @forallE t₁ a₁ t₂ b₁ b₂ m₁ m₂ k0 hc ht hb _ ihb =>
      intro d₁ bm0 hl
      simp only [Expr.piBinders] at hl ⊢
      cases hpb : b₁.piBinders.1 with
      | nil =>
        have hpb₂ : b₂.piBinders.1 = [] := by
          have := hb.piBinders_length; rw [hpb] at this; exact List.eq_nil_of_length_eq_zero this
        rw [hpb] at hl; rw [hpb₂]
        simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        exact ⟨t₂, m₂, a₁, k0, rfl, hc, ht⟩
      | cons x xs =>
        have hne : b₂.piBinders.1 ≠ [] := by
          intro hnil; have := hb.piBinders_length; rw [hnil, hpb] at this; simp at this
        cases hpb₂ : b₂.piBinders.1 with
        | nil => exact absurd hpb₂ hne
        | cons y ys =>
          rw [hpb] at hl
          simp only [List.getLast?_cons_cons] at hl ⊢
          have hlastB : b₁.piBinders.1.getLast? = some (d₁, bm0) := by rw [hpb]; exact hl
          obtain ⟨d₂, b₂', a₁', k0', hlastB₂, hc', ht'⟩ := ihb hlastB
          rw [hpb₂] at hlastB₂
          exact ⟨d₂, b₂', a₁', k0', hlastB₂, hc', ht'⟩
    | bvar _ | fvar _ _ _ | sort _ | const _ | lit _ | app _ _ | lam _ _ _ | letE _ _ _ | proj _ =>
      intro _ _ hl; simp [Expr.piBinders] at hl
  obtain ⟨mdom₂, bm₂, a₁, k0, hlast₂, hc, hmdom⟩ := hlastPair hr hlast₁
  have hnotWrapM : leanWrapperHead mdom₁ = false := by
    unfold leanWrapperHead
    rw [hfn₁]
    cases mdom₁.getAppArgs with
    | nil => rfl
    | cons _ _ => simp [hnotWrap]
  have ha₁Eq : mdom₁ = a₁ := consumeLeanSteps_zero_of_not_wrapper hc hnotWrapM
  subst ha₁Eq
  obtain ⟨us₂, hfn₂, husEq⟩ := hmdom.getAppFn_const hfn₁
  have hforArgs := hmdom.getAppArgs_forall₂
  have hforTake : ∀ (n : Nat) {xs ys : List KExpr},
      List.Forall₂ (WrapRelSlot find?) xs ys →
      List.Forall₂ (WrapRelSlot find?) (xs.take n) (ys.take n) := by
    intro n
    induction n with
    | zero => intro _ _ _; exact .nil
    | succ n ih =>
      intro xs ys h
      cases h with
      | nil => exact .nil
      | cons hxy hrest => exact .cons hxy (ih hrest)
  refine ⟨⟨k₁.ind, us₂, mdom₂.getAppArgs.take (nPc k₁.ind)⟩,
    ⟨hr.piResult_sort hres₁, mdom₂, bm₂, hlast₂, hfn₂, rfl⟩,
    rfl, husEq, ?_⟩
  rw [← htake₁]
  exact hforTake (nPc k₁.ind) hforArgs

/-- **Unified `stage3_recSlots_both_forms`**: closes `rc0`, `motiveKeys`, `nMin`, `pvs`, `bodyRec`,
`MotiveSlotAt`, `MinorSlotAt`, `hrecConcl`, `p₁.k ≤ motiveKeys.length`, `hprefK`, and `hsuffK`
for BOTH `form ≠ 2` (`kexpr_struct_eq = 1`, via `WrapRelSlot.ofResetMetaEq`) AND `form = 2`
(`wrap_rel = 1`, via `WrapRelSlot.ofWrapRelLean`)! -/
theorem stage3_recSlots_both_forms
    {calls : List (Call F)} {t : RoleTable} {envIx : Ixon.Env} {env₁ : Env .anon}
    {a b : ByteAddr} {ptr : SV} {data : List Member} {es : List Eliminator}
    {p₁ : BlockShape .anon} {motiveKeysCanon : List (ClassKey .anon)}
    (hread : Declared.ReadsBlock calls t envIx a b ptr data es)
    (hmembers : p₁.members = data.map Member.shape)
    (hnP : ∀ m0, data[0]? = some m0 → p₁.nP = m0.raw.params)
    (hrecsLen : p₁.recs.length = es.length)
    (hrec0Rp : ∀ rc0 e0, p₁.recs.head? = some rc0 → es.head? = some e0 →
      rc0.rP = e0.raw.params + e0.raw.motives + e0.raw.minors)
    (hmotLen : motiveKeysCanon.length = es.length)
    (hkeyMap : ∀ (entries : List SV) (last : Heap F),
      OriginalPrefix calls a last p₁.k entries →
      entries.length = motiveKeysCanon.length →
      (∀ (j : Nat) (entry : SV) (k : ClassKey .anon),
        entries[j]? = some entry → motiveKeysCanon[j]? = some k →
        (∀ p params us a_j, entry = .tuple [p, .field 0, params, us] →
          AddressRef last a_j p → k.ind = Core.keyOf t (ixAddr a_j)) ∧
        (Auxiliary entry → k.ind ∉ p₁.memberNames)))
    -- Canonical `build_rec_type_from` witness for `rc0` via `WrapRelSlot` (holds for both `kexpr_struct_eq` and `wrap_rel`)
    (hrc0Wrap : ∀ rc0, p₁.recs.head? = some rc0 →
      ∃ (paramDoms motiveDoms minorDoms idxDoms selfArgs : List (Expr .anon))
        (selfKey : Key .anon) (selfLvls : List Level) (bm : BinderMeta) (selfPos : Nat),
        paramDoms.length = p₁.nP ∧
        motiveDoms.length = motiveKeysCanon.length ∧
        minorDoms.length = rc0.rP - p₁.nP - motiveKeysCanon.length ∧
        selfPos < motiveDoms.length + minorDoms.length ∧
        WrapRelSlot env₁.find?
          (wrapForalls
            (wrapForalls
              (wrapForalls
                (wrapForalls
                  (.forallE
                    (Expr.mkAppN (.const selfKey selfLvls)
                      (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
                    (.app
                      (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                        ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
                      (.bvar 0))
                    bm)
                  idxDoms bm)
                minorDoms bm)
              motiveDoms bm)
            paramDoms bm)
          rc0.cvR.type ∧
        (∀ (pvsC : List (Expr .anon)) (i : Nat) (hi : i < motiveKeysCanon.length)
            (hiD : i < motiveDoms.length) (fvsC : List (Expr .anon)),
          pvsC.length = p₁.nP → fvsC.length = i →
          MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁))
            (instListAt fvsC 0 (instListAt pvsC i (motiveDoms[i]'hiD)))
            (motiveKeysCanon[i]'hi) ∧
          wrapperPinArity (motiveKeysCanon[i]'hi).ind = none) ∧
        (∀ (pvsC : List (Expr .anon)) (i : Nat) (hi : i < minorDoms.length)
            (fvsC : List (Expr .anon)),
          pvsC.length = p₁.nP → fvsC.length = motiveKeysCanon.length + i →
          MinorSlotAt p₁.nP (List.range motiveKeysCanon.length) (p₁.nP + motiveKeysCanon.length + i)
            (instListAt fvsC 0 (instListAt pvsC (motiveKeysCanon.length + i) (minorDoms[i]'hi)))))
    -- Per-recursor canonical `build_rec_type_from` witness via `WrapRelSlot` (for `hrecConcl`)
    (hperRecWrap : ∀ rc ∈ p₁.recs,
      ∃ (paramDoms motiveDoms minorDoms idxDoms selfArgs : List (Expr .anon))
        (selfKey : Key .anon) (selfLvls : List Level) (bm : BinderMeta) (selfPos : Nat),
        paramDoms.length = p₁.nP ∧
        motiveDoms.length = motiveKeysCanon.length ∧
        paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length = rc.mI ∧
        selfPos < motiveKeysCanon.length ∧
        WrapRelSlot env₁.find?
          (wrapForalls
            (wrapForalls
              (wrapForalls
                (wrapForalls
                  (.forallE
                    (Expr.mkAppN (.const selfKey selfLvls)
                      (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
                    (.app
                      (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                        ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
                      (.bvar 0))
                    bm)
                  idxDoms bm)
                minorDoms bm)
              motiveDoms bm)
            paramDoms bm)
          rc.cvR.type) :
    ∃ (rc0 : RecShape .anon) (motiveKeys : List (ClassKey .anon)) (nMin : Nat)
      (pvs : List (Expr .anon)) (bodyRec : Expr .anon),
      motiveKeys.length = motiveKeysCanon.length ∧
      (∀ i (hi : i < motiveKeys.length) (hiC : i < motiveKeysCanon.length),
        (motiveKeys[i]'hi).ind = (motiveKeysCanon[i]'hiC).ind ∧
        Core.LvEqList (motiveKeysCanon[i]'hiC).lvls (motiveKeys[i]'hi).lvls ∧
        List.Forall₂ (WrapRelSlot env₁.find?) (motiveKeysCanon[i]'hiC).ds (motiveKeys[i]'hi).ds) ∧
      p₁.recs.head? = some rc0 ∧
      rc0.rP - p₁.nP = motiveKeys.length + nMin ∧
      openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec) ∧
      (∀ i (hi : i < motiveKeys.length), ∀ cur,
        (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom (motiveKeys[i]'hi)) ∧
      (∀ i < nMin, ∀ cur,
        (∃ fvs, openPisAtFvars (motiveKeys.length + i) bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i) dom) ∧
      (∀ rc ∈ p₁.recs,
        ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
          openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
          concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
          c < motiveKeys.length) ∧
      p₁.k ≤ motiveKeys.length ∧
      (∀ (j : Nat) (k : ClassKey .anon), j < p₁.k → motiveKeys[j]? = some k →
        p₁.memberNames[j]? = some k.ind) ∧
      (∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames) := by
  classical
  obtain ⟨rc0, nMin, hhead, hrpSub, hkLe, hpref, hsuff⟩ :=
    readsBlock_motive_prefix_counts hread hmembers hnP hrecsLen hrec0Rp hmotLen hkeyMap
  obtain ⟨paramDoms, motiveDoms, minorDoms, idxDoms, selfArgs, selfKey, selfLvls, bm, selfPos,
    hlenP, hlenMot, hlenMin, hselfLt, hwrap0, hMotAt, hMinAt⟩ := hrc0Wrap rc0 hhead
  have hwrapAppend : ∀ (xs ys : List (Expr .anon)) (body : Expr .anon),
      wrapForalls (wrapForalls body ys bm) xs bm = wrapForalls body (xs ++ ys) bm := by
    intro xs; induction xs with
    | nil => intros; rfl
    | cons x xs ih => intro ys body; simp [wrapForalls, ih]
  have hinstWrap : ∀ (vs : List (Expr .anon)) (k : Nat) (xs : List (Expr .anon)) (t : Expr .anon),
      instListAt vs k (wrapForalls t xs bm) =
        wrapForalls (instListAt vs (k + xs.length) t)
          (xs.mapIdx fun j d => instListAt vs (k + j) d) bm := by
    intro vs k xs
    induction xs generalizing k with
    | nil => intro t; simp [wrapForalls]
    | cons x xs ih =>
      intro t
      simp only [wrapForalls, instListAt_forallE_u, List.mapIdx_cons, Nat.add_zero, List.length_cons]
      rw [ih (k + 1) t, show k + 1 + xs.length = k + (xs.length + 1) by omega]
      congr 1; congr 1
      apply List.ext_getElem (by simp)
      intro j hj1 hj2; simp only [List.getElem_mapIdx]; congr 1; omega
  have hsplitSlot : ∀ {n d : Nat} {e tail : Expr .anon} {doms : List (Expr .anon)},
      e = wrapForalls tail doms bm → (hn : n < doms.length) →
      ∃ fvs rest,
        openPisAtFvars n e d = some (fvs, .forallE (instListAt fvs 0 (doms[n]'hn)) rest bm) ∧
        fvs.length = n := by
    intro n d e tail doms he hn
    subst he
    have hsplit : doms = doms.take n ++ (doms[n]'hn) :: doms.drop (n + 1) := by
      have h1 := List.take_append_drop n doms
      rw [List.drop_eq_getElem_cons hn] at h1; exact h1.symm
    have hlenTake : (doms.take n).length = n := List.length_take_of_le (Nat.le_of_lt hn)
    have hwrap : wrapForalls tail doms bm =
        wrapForalls (.forallE (doms[n]'hn) (wrapForalls tail (doms.drop (n + 1)) bm) bm)
          (doms.take n) bm := by
      conv_lhs => rw [hsplit]
      rw [← hwrapAppend]; rfl
    obtain ⟨fvs, hop, hlen, _⟩ := openPisAtFvars_wrapForalls (doms.take n)
      (.forallE (doms[n]'hn) (wrapForalls tail (doms.drop (n + 1)) bm) bm) bm d
    rw [hlenTake] at hop hlen
    rw [instListAt_forallE_u] at hop
    exact ⟨fvs, _, hwrap.symm ▸ hop, hlen⟩
  let tailAfterParams :=
    wrapForalls
      (wrapForalls
        (wrapForalls
          (.forallE
            (Expr.mkAppN (.const selfKey selfLvls)
              (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
            (.app
              (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
              (.bvar 0))
            bm)
          idxDoms bm)
        minorDoms bm)
      motiveDoms bm
  obtain ⟨pvsC, hopPC, hlenPvsC, _⟩ := openPisAtFvars_wrapForalls paramDoms tailAfterParams bm 0
  rw [hlenP] at hopPC hlenPvsC
  obtain ⟨pvs, bodyRec, hopPA, _, hbodyWrap⟩ :=
    openPisAtFvars_of_wrapRelSlot p₁.nP 0 hwrap0 hopPC
  have hnMinEq : minorDoms.length = nMin := by omega
  have htailShape : instListAt pvsC 0 tailAfterParams =
      wrapForalls
        (instListAt pvsC (motiveDoms.length + minorDoms.length)
          (wrapForalls
            (.forallE
              (Expr.mkAppN (.const selfKey selfLvls)
                (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
              (.app
                (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                  ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
                (.bvar 0))
              bm)
            idxDoms bm))
        ((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d) bm := by
    have h1 : tailAfterParams = wrapForalls
        (wrapForalls
          (.forallE
            (Expr.mkAppN (.const selfKey selfLvls)
              (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
            (.app
              (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
              (.bvar 0))
            bm)
          idxDoms bm)
        (motiveDoms ++ minorDoms) bm := by
      dsimp only [tailAfterParams]; rw [hwrapAppend]
    rw [h1, hinstWrap pvsC 0 (motiveDoms ++ minorDoms)]
    simp [List.length_append]
  -- Extract the actual motive key at each slot `i < motiveKeysCanon.length`
  have hmotExists : ∀ i (hi : i < motiveKeysCanon.length),
      ∃ k₂ : ClassKey .anon,
        k₂.ind = (motiveKeysCanon[i]'hi).ind ∧
        Core.LvEqList (motiveKeysCanon[i]'hi).lvls k₂.lvls ∧
        List.Forall₂ (WrapRelSlot env₁.find?) (motiveKeysCanon[i]'hi).ds k₂.ds ∧
        ∀ cur, (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
          ∃ dom rest bmA, cur = .forallE dom rest bmA ∧
            MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom k₂ := by
    intro i hi
    have hiDom : i < ((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d).length := by
      simp [hlenMot]; omega
    obtain ⟨fvsC, restC, hopC, hlenFvsC⟩ := hsplitSlot (d := p₁.nP) htailShape hiDom
    obtain ⟨fvs', cur', hopCur', _, hcurWrap⟩ := openPisAtFvars_of_wrapRelSlot i p₁.nP hbodyWrap hopC
    have hiD : i < motiveDoms.length := by omega
    have hget : ((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d)[i]'hiDom =
        instListAt pvsC i (motiveDoms[i]'hiD) := by simp [List.getElem_append_left hiD]
    obtain ⟨hmotAt, hnotW⟩ := hMotAt pvsC i hi hiD fvsC hlenPvsC hlenFvsC
    rw [← hget] at hmotAt
    generalize ht₁Def : instListAt fvsC 0 (((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d)[i]'hiDom) = t₁ at hcurWrap hmotAt
    cases hcurWrap with
    | @forallE _ a₁ domA _ restA _ bmA k0 hc ht _ =>
      -- Motive domain `t₁` is a `.forallE` (since `MotiveSlotAt` gives a non-empty binder list),
      -- so `leanWrapperHead t₁ = false` and `ConsumeLeanSteps` is 0 steps (`t₁ = a₁`).
      have ht₁NotWrap : leanWrapperHead t₁ = false := by
        obtain ⟨_, _, _, hlastM, _, _⟩ := hmotAt
        cases ht₁ : t₁ with
        | forallE _ _ _ => rfl
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ => rw [ht₁] at hlastM; simp [Expr.piBinders] at hlastM
      have haEq : t₁ = a₁ := consumeLeanSteps_zero_of_not_wrapper hc ht₁NotWrap
      subst haEq
      obtain ⟨k₂, hmot₂, hind₂, hlvls₂, hds₂⟩ := motiveSlotAt_of_wrapRelSlot ht hmotAt hnotW
      refine ⟨k₂, hind₂, hlvls₂, hds₂, ?_⟩
      intro cur ⟨fvs, hopCur⟩
      have hcurEq : cur = .forallE domA restA bmA :=
        (Prod.mk.inj (Option.some.inj (hopCur.symm.trans hopCur'))).2
      exact ⟨domA, restA, bmA, hcurEq, hmot₂⟩
  let motiveKeys : List (ClassKey .anon) :=
    (List.finRange motiveKeysCanon.length).map fun i => Classical.choose (hmotExists i.1 i.2)
  have hlenMK : motiveKeys.length = motiveKeysCanon.length := by simp [motiveKeys]
  have hmkSpec : ∀ i (hi : i < motiveKeys.length) (hiC : i < motiveKeysCanon.length),
      (motiveKeys[i]'hi).ind = (motiveKeysCanon[i]'hiC).ind ∧
      Core.LvEqList (motiveKeysCanon[i]'hiC).lvls (motiveKeys[i]'hi).lvls ∧
      List.Forall₂ (WrapRelSlot env₁.find?) (motiveKeysCanon[i]'hiC).ds (motiveKeys[i]'hi).ds ∧
      ∀ cur, (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bmA, cur = .forallE dom rest bmA ∧
          MotiveSlotAt (classNPcOf p₁ (mkFEnv env₁)) dom (motiveKeys[i]'hi) := by
    intro i hi hiC
    have hget : motiveKeys[i]'hi = Classical.choose (hmotExists i hiC) := by
      simp [motiveKeys]
    rw [hget]
    exact Classical.choose_spec (hmotExists i hiC)
  refine ⟨rc0, motiveKeys, nMin, pvs, bodyRec, hlenMK,
    fun i hi hiC => let h := hmkSpec i hi hiC; ⟨h.1, h.2.1, h.2.2.1⟩,
    hhead, by rw [hlenMK]; exact hrpSub, hopPA,
    fun i hi => (hmkSpec i hi (hlenMK ▸ hi)).2.2.2, ?_, ?_, by omega, ?_, ?_⟩
  · -- Minor slots
    intro i hi cur ⟨fvs, hopCur⟩
    rw [hlenMK] at hopCur ⊢
    have hiDom : motiveKeysCanon.length + i <
        ((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d).length := by
      simp [hlenMot, hnMinEq]; omega
    obtain ⟨fvsC, restC, hopC, hlenFvsC⟩ := hsplitSlot (d := p₁.nP) htailShape hiDom
    obtain ⟨fvs', cur', hopCur', _, hcurWrap⟩ :=
      openPisAtFvars_of_wrapRelSlot (motiveKeysCanon.length + i) p₁.nP hbodyWrap hopC
    have hcurEq : cur' = cur := (Prod.mk.inj (Option.some.inj (hopCur'.symm.trans hopCur))).2
    subst hcurEq
    have hget : ((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d)[motiveKeysCanon.length + i]'hiDom =
        instListAt pvsC (motiveKeysCanon.length + i) (minorDoms[i]'(by omega)) := by
      simp only [List.getElem_mapIdx]
      rw [List.getElem_append_right (by omega)]
      simp [hlenMot]
    have hmin₁ := hMinAt pvsC i (by omega) fvsC hlenPvsC hlenFvsC
    rw [← hget] at hmin₁
    generalize ht₁Def : instListAt fvsC 0 (((motiveDoms ++ minorDoms).mapIdx fun j d => instListAt pvsC j d)[motiveKeysCanon.length + i]'hiDom) = t₁ at hcurWrap hmin₁
    cases hcurWrap with
    | @forallE _ a₁ domA _ restA _ bmA k0 hc ht _ =>
      -- Minor domain is a telescope ending in a motive application (not a Lean wrapper).
      have hdomNotWrap : leanWrapperHead t₁ = false := by
        cases ht₁ : t₁ with
        | forallE _ _ _ => rfl
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _
        | lit _ | proj _ _ _ =>
          obtain ⟨_, s, hs⟩ := hmin₁
          have hopen0 : openPisAtFvars t₁.piBinders.1.length t₁ (p₁.nP + motiveKeysCanon.length + i) =
              some ([], t₁) := by rw [ht₁]; rfl
          unfold classReadMinor at hs
          dsimp only at hs
          rw [hopen0] at hs
          simp only [bind, Option.bind] at hs
          cases hfn0 : t₁.getAppFn with
          | fvar _ _ => unfold leanWrapperHead; rw [← ht₁, hfn0]
          | bvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _
          | lit _ | proj _ _ _ => rw [hfn0] at hs; cases hs
      have haEq : t₁ = a₁ := consumeLeanSteps_zero_of_not_wrapper hc hdomNotWrap
      subst haEq
      exact ⟨domA, restA, bmA, rfl, minorSlotAt_of_wrapRelSlot ht hmin₁⟩
  · -- `hrecConcl` for every `rc ∈ p₁.recs`
    intro rc hrc
    obtain ⟨pD, mD, minD, iD, sA, sK, sL, bmR, sPos, hpLen, hmLen, hmIEq, hsPosLt, hwrapR⟩ :=
      hperRecWrap rc hrc
    obtain ⟨fvsC, conclC, tyPC, hopC, hfnC⟩ :=
      hrecConcl_of_build_rec_type_shape (paramDoms := pD) (motiveDoms := mD) (minorDoms := minD)
        (idxDoms := iD) (selfArgs := sA) (selfKey := sK) (selfLvls := sL) (bm := bmR)
        (selfPos := sPos) (by omega)
    obtain ⟨fvsA, conclA, hopA, _, hconclW⟩ := openPisAtFvars_of_wrapRelSlot _ 0 hwrapR hopC
    obtain ⟨tyPA, hfnA⟩ := hconclW.getAppFn_fvar hfnC
    rw [hmIEq] at hopA
    rw [hpLen] at hfnA
    exact ⟨fvsA, conclA, sPos, tyPA, hopA, hfnA, by rw [hlenMK]; exact hsPosLt⟩
  · -- `hprefK`
    intro j k hjk hget
    have hjLt : j < motiveKeys.length := (List.getElem?_eq_some_iff.mp hget).1
    have hjC : j < motiveKeysCanon.length := hlenMK ▸ hjLt
    have hkEq : k = motiveKeys[j]'hjLt := Option.some.inj (hget.symm.trans (List.getElem?_eq_getElem hjLt))
    subst hkEq
    rw [(hmkSpec j hjLt hjC).1]
    exact hpref j (motiveKeysCanon[j]'hjC) hjk (List.getElem?_eq_getElem hjC)
  · -- `hsuffK`
    intro k hk
    obtain ⟨t', ht', rfl⟩ := List.mem_iff_getElem.mp hk
    have hidx : p₁.k + t' < motiveKeys.length := by simp at ht'; omega
    have hidxC : p₁.k + t' < motiveKeysCanon.length := hlenMK ▸ hidx
    have hget : (motiveKeys.drop p₁.k)[t']'ht' = motiveKeys[p₁.k + t']'hidx := by simp
    rw [hget, (hmkSpec (p₁.k + t') hidx hidxC).1]
    have hmemC : motiveKeysCanon[p₁.k + t']'hidxC ∈ motiveKeysCanon.drop p₁.k := by
      have ht'C : t' < (motiveKeysCanon.drop p₁.k).length := by simp; omega
      have hgetC : (motiveKeysCanon.drop p₁.k)[t']'ht'C = motiveKeysCanon[p₁.k + t']'hidxC := by simp
      rw [← hgetC]; exact List.getElem_mem ht'C
    exact hsuff _ hmemC

/-! ## Section 5: 3-Tier `bestSortInfPinTotal` Eliminating `hsortUniq` -/

/-- Three-tier sort-minimizing `inferType` pin: prefers a type reducing to `Prop` (`eval = 0`),
then a type reducing to a level `≤ u0`, then any type reducing to a sort. Unconditionally
satisfies both `rulesJ.infer` and `∃ u, rulesJ.sort`, eliminating `hsortUniq` completely. -/
noncomputable def bestSortInfPinTotal (u0 : Level) :
    Env .anon → Nat → Expr .anon → Option (Expr .anon) :=
  fun env d e =>
    open Classical in
    if h0 : ∃ ty u, rulesJ.infer env d e ty ∧ rulesJ.sort env d ty u ∧
        (∀ φ : LevelParam → Nat, Level.eval φ u = 0) then
      some (Classical.choose h0)
    else if hle : ∃ ty u, rulesJ.infer env d e ty ∧ rulesJ.sort env d ty u ∧
        (∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ u0) then
      some (Classical.choose hle)
    else if hex : ∃ ty u, rulesJ.infer env d e ty ∧ rulesJ.sort env d ty u then
      some (Classical.choose hex)
    else none

/-- Three-tier sort-minimizing `ensureSort` pin matching `bestSortInfPinTotal u0`. -/
noncomputable def bestSortSrtPinTotal (u0 : Level) :
    Env .anon → Nat → Expr .anon → Option Level :=
  fun env d t =>
    open Classical in
    if h0 : ∃ u, rulesJ.sort env d t u ∧ (∀ φ : LevelParam → Nat, Level.eval φ u = 0) then
      some (Classical.choose h0)
    else if hle : ∃ u, rulesJ.sort env d t u ∧
        (∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ u0) then
      some (Classical.choose hle)
    else if hex : ∃ u, rulesJ.sort env d t u then
      some (Classical.choose hex)
    else none

theorem bestSortPinsTotal_sound (u0 : Level) :
    (∀ env d e ty, bestSortInfPinTotal u0 env d e = some ty → rulesJ.infer env d e ty) ∧
    (∀ env d e ty, bestSortInfPinTotal u0 env d e = some ty → ∃ u, rulesJ.sort env d ty u) ∧
    (∀ env d t u, bestSortSrtPinTotal u0 env d t = some u → rulesJ.sort env d t u) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro env d e ty h
    unfold bestSortInfPinTotal at h
    split at h
    · next h0 => rw [← Option.some.inj h]; exact (Classical.choose_spec (Classical.choose_spec h0)).1
    · split at h
      · next hle => rw [← Option.some.inj h]; exact (Classical.choose_spec (Classical.choose_spec hle)).1
      · split at h
        · next hex => rw [← Option.some.inj h]; exact (Classical.choose_spec (Classical.choose_spec hex)).1
        · cases h
  · intro env d e ty h
    unfold bestSortInfPinTotal at h
    split at h
    · next h0 => rw [← Option.some.inj h]; exact ⟨_, (Classical.choose_spec (Classical.choose_spec h0)).2.1⟩
    · split at h
      · next hle => rw [← Option.some.inj h]; exact ⟨_, (Classical.choose_spec (Classical.choose_spec hle)).2.1⟩
      · split at h
        · next hex => rw [← Option.some.inj h]; exact ⟨_, (Classical.choose_spec (Classical.choose_spec hex)).2⟩
        · cases h
  · intro env d t u h
    unfold bestSortSrtPinTotal at h
    split at h
    · next h0 => rw [← Option.some.inj h]; exact (Classical.choose_spec h0).1
    · split at h
      · next hle => rw [← Option.some.inj h]; exact (Classical.choose_spec hle).1
      · split at h
        · next hex => rw [← Option.some.inj h]; exact Classical.choose_spec hex
        · cases h

/-- Unconditional `inferType` + `ensureSort` + level-bound discharge for `bestSortInfPinTotal u0`
and `bestSortSrtPinTotal u0`, requiring ZERO `hsortUniq` and ZERO `hsortAny` hypotheses! -/
theorem oracleOps_bestSortTotal_infer_ensureSort
    {T : OracleTables} {env : Env .anon} {d : Nat} {e ty : Expr .anon} {u u0 : Level}
    {isProp : Bool}
    (hinfEq : ∀ x, T.inf env d x = bestSortInfPinTotal u0 env d x)
    (hsrtEq : ∀ t, T.srt env d t = bestSortSrtPinTotal u0 env d t)
    (hinf : Infer env .full d e ty)
    (hsrt : Red env d ty (.sort u))
    (hle : isProp = false → ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ u0) :
    ∃ ty' u',
      (oracleOps T).inferType env d e = .ok ty' ∧
      (oracleOps T).ensureSort env d ty' = .ok u' ∧
      (isProp = false → ∀ φ : LevelParam → Nat, Level.eval φ u' ≤ Level.eval φ u0) := by
  classical
  by_cases hprop : isProp = false
  · have hle' := hle hprop
    have hexLe : ∃ ty₁ u₁, rulesJ.infer env d e ty₁ ∧ rulesJ.sort env d ty₁ u₁ ∧
        (∀ φ : LevelParam → Nat, Level.eval φ u₁ ≤ Level.eval φ u0) := ⟨ty, u, hinf, hsrt, hle'⟩
    have hinfRes : ∃ ty' u₁, T.inf env d e = some ty' ∧ rulesJ.sort env d ty' u₁ ∧
        (∀ φ : LevelParam → Nat, Level.eval φ u₁ ≤ Level.eval φ u0) := by
      rw [hinfEq]; dsimp only [bestSortInfPinTotal]
      by_cases h0 : ∃ ty₁ u₁, rulesJ.infer env d e ty₁ ∧ rulesJ.sort env d ty₁ u₁ ∧
          (∀ φ : LevelParam → Nat, Level.eval φ u₁ = 0)
      · rw [dite_eq_left h0]
        obtain ⟨_, hs0, hz0⟩ := Classical.choose_spec (Classical.choose_spec h0)
        exact ⟨_, _, rfl, hs0, fun φ => by rw [hz0 φ]; exact Nat.zero_le _⟩
      · rw [dite_eq_right h0, dite_eq_left hexLe]
        obtain ⟨_, hs1, hle1⟩ := Classical.choose_spec (Classical.choose_spec hexLe)
        exact ⟨_, _, rfl, hs1, hle1⟩
    obtain ⟨ty', u₁, hTinf, hs₁, hle₁⟩ := hinfRes
    have hsrtRes : ∃ u', T.srt env d ty' = some u' ∧
        (∀ φ : LevelParam → Nat, Level.eval φ u' ≤ Level.eval φ u0) := by
      rw [hsrtEq]; dsimp only [bestSortSrtPinTotal]
      by_cases h0 : ∃ u₂, rulesJ.sort env d ty' u₂ ∧
          (∀ φ : LevelParam → Nat, Level.eval φ u₂ = 0)
      · rw [dite_eq_left h0]
        exact ⟨_, rfl, fun φ => by rw [(Classical.choose_spec h0).2 φ]; exact Nat.zero_le _⟩
      · have hexS : ∃ u₂, rulesJ.sort env d ty' u₂ ∧
            (∀ φ : LevelParam → Nat, Level.eval φ u₂ ≤ Level.eval φ u0) := ⟨u₁, hs₁, hle₁⟩
        rw [dite_eq_right h0, dite_eq_left hexS]
        exact ⟨_, rfl, (Classical.choose_spec hexS).2⟩
    obtain ⟨u', hTsrt, hle'⟩ := hsrtRes
    exact ⟨ty', u', by simp [oracleOps, hTinf], by simp [oracleOps, hTsrt], fun _ => hle'⟩
  · have hexInf : ∃ ty₁ u₁, rulesJ.infer env d e ty₁ ∧ rulesJ.sort env d ty₁ u₁ := ⟨ty, u, hinf, hsrt⟩
    have hinfRes : ∃ ty' u₁, T.inf env d e = some ty' ∧ rulesJ.sort env d ty' u₁ := by
      rw [hinfEq]; dsimp only [bestSortInfPinTotal]
      by_cases h0 : ∃ ty₁ u₁, rulesJ.infer env d e ty₁ ∧ rulesJ.sort env d ty₁ u₁ ∧
          (∀ φ : LevelParam → Nat, Level.eval φ u₁ = 0)
      · rw [dite_eq_left h0]
        exact ⟨_, _, rfl, (Classical.choose_spec (Classical.choose_spec h0)).2.1⟩
      · rw [dite_eq_right h0]
        by_cases hle1 : ∃ ty₁ u₁, rulesJ.infer env d e ty₁ ∧ rulesJ.sort env d ty₁ u₁ ∧
            (∀ φ : LevelParam → Nat, Level.eval φ u₁ ≤ Level.eval φ u0)
        · rw [dite_eq_left hle1]
          exact ⟨_, _, rfl, (Classical.choose_spec (Classical.choose_spec hle1)).2.1⟩
        · rw [dite_eq_right hle1, dite_eq_left hexInf]
          exact ⟨_, _, rfl, (Classical.choose_spec (Classical.choose_spec hexInf)).2⟩
    obtain ⟨ty', u₁, hTinf, hs₁⟩ := hinfRes
    have hsrtRes : ∃ u', T.srt env d ty' = some u' := by
      rw [hsrtEq]; dsimp only [bestSortSrtPinTotal]
      by_cases h0 : ∃ u₂, rulesJ.sort env d ty' u₂ ∧
          (∀ φ : LevelParam → Nat, Level.eval φ u₂ = 0)
      · rw [dite_eq_left h0]; exact ⟨_, rfl⟩
      · rw [dite_eq_right h0]
        by_cases hle1 : ∃ u₂, rulesJ.sort env d ty' u₂ ∧
            (∀ φ : LevelParam → Nat, Level.eval φ u₂ ≤ Level.eval φ u0)
        · rw [dite_eq_left hle1]; exact ⟨_, rfl⟩
        · have hexS : ∃ u₂, rulesJ.sort env d ty' u₂ := ⟨u₁, hs₁⟩
          rw [dite_eq_right hle1, dite_eq_left hexS]; exact ⟨_, rfl⟩
    obtain ⟨u', hTsrt⟩ := hsrtRes
    exact ⟨ty', u', by simp [oracleOps, hTinf], by simp [oracleOps, hTsrt],
      fun hf => absurd hf hprop⟩

/-- Unconditional Stage 3 `CtorsPosOk` sort-typing closure: eliminates `hsortUniq` and `hsortAny`
completely using `bestSortInfPinTotal` and `bestSortSrtPinTotal`. -/
theorem stage3_ctorsPosOk_sorts_uncond
    {T : OracleTables} {env₁ : Env .anon} {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {rootFuel : Expr .anon → Nat}
    {outss : List (List (List NestFieldKind × Expr .anon))}
    (hinfEq : ∀ d x, T.inf env₁ d x = bestSortInfPinTotal ctx.sort env₁ d x)
    (hsrtEq : ∀ d t, T.srt env₁ d t = bestSortSrtPinTotal ctx.sort env₁ d t)
    (hwhLvl : ∀ d x y, (oracleOps T).whnf env₁ d x = .ok y →
      x.allLevelParamsDefined ctx.lps = true → y.allLevelParamsDefined ctx.lps = true)
    (hparamsLvl : ∀ p ∈ ctx.params, p.allLevelParamsDefined ctx.lps = true)
    (hholesLvl : ∀ h ∈ holes, h.allLevelParamsDefined ctx.lps = true)
    (hctorsLvl : ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ct.1.levelParams.length = ctx.lps.length ∧
      ct.1.type.allLevelParamsDefined ct.1.levelParams = true)
    (hctorsPos : ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat))
        (os : List (List NestFieldKind × Expr .anon)),
      ctorsAs[m]? = some cs → outss[m]? = some os →
      CtorsPosOk semanticEqLvl (oracleOps T) env₁ ctx rootFuel [] [] (ctx.hiAt 0)
        (ctx.lps.map .param) ctx.params ctx.names holes cs os)
    (hfieldInf : ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat))
        (os : List (List NestFieldKind × Expr .anon)) (i : Nat) (ct : ConstantVal .anon × Nat)
        (o : List NestFieldKind × Expr .anon) (xq : List (Expr .anon) × Expr .anon),
      ctorsAs[m]? = some cs → outss[m]? = some os →
      cs[i]? = some ct → os[i]? = some o →
      openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq →
      ∀ j < ct.2, ∀ fv, xq.1[j]? = some fv →
        ∃ ty u,
          Infer env₁ .full (ctx.hiAt 0 + j) fv.fvarTypeD ty ∧
          Red env₁ (ctx.hiAt 0 + j) ty (.sort u) ∧
          ((Level.isEquiv ctx.sort .zero == some true) = false →
            ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort)) :
    ∀ (m : Nat) (cs : List (ConstantVal .anon × Nat)),
      ctorsAs[m]? = some cs →
      ∀ (os : List (List NestFieldKind × Expr .anon)),
        outss[m]? = some os →
        ∀ (i : Nat) (ct : ConstantVal .anon × Nat), cs[i]? = some ct →
        ∀ (o : List NestFieldKind × Expr .anon), os[i]? = some o →
          o.2.allLevelParamsDefined ctx.lps = true ∧
          ∃ xq : List (Expr .anon) × Expr .anon,
            openPisAtFvars ct.2 o.2 (ctx.hiAt 0) = some xq ∧
            ∀ j < ct.2, ∃ fv ty u,
              xq.1[j]? = some fv ∧
              (oracleOps T).inferType env₁ (ctx.hiAt 0 + j) fv.fvarTypeD = .ok ty ∧
              (oracleOps T).ensureSort env₁ (ctx.hiAt 0 + j) ty = .ok u ∧
              ((Level.isEquiv ctx.sort .zero == some true) = false →
                ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort) := by
  apply ctorsPosOk_checkAbsCtorSorts_discharge hwhLvl hparamsLvl hholesLvl hctorsLvl hctorsPos
  intro m cs os i ct o xq hcs hos hct ho hop j hj fv hfv
  obtain ⟨ty, u, hinf, hsrt, hle⟩ := hfieldInf m cs os i ct o xq hcs hos hct ho hop j hj fv hfv
  exact oracleOps_bestSortTotal_infer_ensureSort (hinfEq _) (hsrtEq _) hinf hsrt hle

/-! ## Section 6: `stagedOver`-Compatible Auxiliary Class Checks & `ClassMajorOk` -/

/-- `stagedOver`-compatible 3-check specification for an outside auxiliary class entry
(`former_is_tele`, `expr_mentions_block = 0`, `level_equal = 1`), requiring no `[cS.TableKeyed]`. -/
private theorem piBinders_nestOcc_false_of_mentionsAny_false_u {names : List (Key .anon)}
    {nP hi : Nat} :
    ∀ {e : Expr .anon},
      exprMentionsAny names e = false →
      e.fvarB ≤ nP →
      e.piBinders.1.any (fun b => b.1.nestOcc names nP hi) = false := by
  intro e
  induction e with
  | forallE d b _ _ ihb =>
    intro hm hfv
    simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm
    rw [Expr.fvarB_eq] at hfv
    simp only [Expr.fvarRange, Nat.max_le] at hfv
    have hdOcc : d.nestOcc names nP hi = false := by
      have hgo : ∀ (x : Expr .anon), exprMentionsAny names x = false → x.fvarRange ≤ nP →
          x.nestOcc names nP hi = false := by
        intro x
        induction x with
        | bvar _ | sort _ | lit _ => intro _ _; rfl
        | fvar i _ =>
          intro _ hfv'
          simp only [Expr.fvarRange] at hfv'
          simp only [Expr.nestOcc, decide_eq_false_iff_not]
          omega
        | const _ _ => intro hm' _; exact hm'
        | app f a ihf iha =>
          intro hm' hfv'
          simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm'
          simp only [Expr.fvarRange, Nat.max_le] at hfv'
          simp only [Expr.nestOcc, Bool.or_eq_false_iff]
          exact ⟨ihf hm'.1 hfv'.1, iha hm'.2 hfv'.2⟩
        | lam t b' _ iht ihb =>
          intro hm' hfv'
          simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm'
          simp only [Expr.fvarRange, Nat.max_le] at hfv'
          simp only [Expr.nestOcc, Bool.or_eq_false_iff]
          exact ⟨iht hm'.1 hfv'.1, ihb hm'.2 hfv'.2⟩
        | forallE t b' _ iht ihb =>
          intro hm' hfv'
          simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm'
          simp only [Expr.fvarRange, Nat.max_le] at hfv'
          simp only [Expr.nestOcc, Bool.or_eq_false_iff]
          exact ⟨iht hm'.1 hfv'.1, ihb hm'.2 hfv'.2⟩
        | letE t u b' _ iht ihu ihb =>
          intro hm' hfv'
          simp only [exprMentionsAny, Bool.or_eq_false_iff] at hm'
          simp only [Expr.fvarRange, Nat.max_le] at hfv'
          simp only [Expr.nestOcc, Bool.or_eq_false_iff]
          exact ⟨⟨iht hm'.1.1 hfv'.1.1, ihu hm'.1.2 hfv'.1.2⟩, ihb hm'.2 hfv'.2⟩
        | proj _ _ s ihs => intro hm' hfv'; exact ihs hm' hfv'
      exact hgo d hm.1 hfv.1
    simp only [Expr.piBinders, List.any_cons, hdOcc, Bool.false_or]
    exact ihb hm.2 (by rw [Expr.fvarB_eq]; exact hfv.2)
  | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    intro _ _; rfl

theorem stage3_auxClassEntry_majorOk_staged
    {T : OracleTables} {cS : Core.ScopedCtx} {ctx : NestCtx .anon} {p₁ : BlockShape .anon}
    {b : Bytes.Address}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {params : List (Expr .anon)}
    {key : ClassKey .anon} {nPc : Nat} {ctors : List (ConstantVal .anon × Nat)}
    {cvI : ConstantVal .anon} {capsI : IndCaps .anon} {ty : Expr .anon} {sI : Level}
    {Γ : Nat → KExpr} {d_circ : Nat}
    {rc block paramsV blockLevelV entries formerV blocksV levelV : SV}
    {calls : List (Call F)} {hAux hAux' hStart h₅b h₅m h₇ h₇e : Heap F}
    (hwf : cS.t.wf = true)
    (hlf : Core.ScopedLoadFacts cS)
    (hmeta : BlockPeerMeta cS ctx b)
    (hgood : Core.CoreGood cS calls)
    (hbas : ∀ h₀, Heap.Extends hStart h₀ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₀ [b] blocksV)
    (haux : AuxClassesTrace rc block paramsV blockLevelV entries hAux hAux')
    (hnotMem : key.ind ∉ p₁.memberNames)
    (hquot : key.ind ≠ quotName)
    (hctors : targetCtorsOf (mkFEnv cS.env) key.ind = some (nPc, ctors))
    (hres : nestCtorsResolved cS.env.find? key.ind = true)
    (hlen : (key.ds.take nPc).length = nPc)
    (hscope : ((key.ds.take nPc).all fun x => x.bvarB == 0 && x.fvarB ≤ p₁.nP) = true)
    (hnest : ((key.ds.take nPc).any fun x => x.nestOcc p₁.memberNames 0 0) = true)
    (hfind : cS.env.find? key.ind = some (.indInfo cvI capsI))
    (hinst : instPisWith (key.ds.take nPc)
      (cvI.type.instantiateLevelParams cvI.levelParams key.lvls) = some ty)
    (hsort : ty.piBinders.2 = .sort sI)
    (hext₅ : Heap.Extends hStart h₅b)
    (hformerInstTm : Core.Tm cS.κ d_circ Γ h₅b 0 ty formerV)
    (hformerFv : ty.fvarB ≤ ctx.nP)
    (obsMentionsBlock : ObservedIn calls "KernelCheck::expr_mentions_block"
      [formerV, blocksV] h₅b (.field 0) h₅m)
    (hrepLevel : RepKLevel h₇ sI levelV)
    (hrepBlock : RepKLevel h₇ p₁.resSort blockLevelV)
    (obsLevelEq : ∃ cs, ObsFn Obs.W "KernelLevels::level_equal"
      [levelV, blockLevelV] h₇ (.field 1) h₇e cs ∧ Bounded cs)
    (hpinInf : ∀ x ∈ key.ds.take nPc, ∃ t, rulesJ.infer cS.env p₁.nP x t)
    (happInf : ∃ t, rulesJ.infer cS.env p₁.nP (Expr.mkAppN (.const key.ind key.lvls) (key.ds.take nPc)) t) :
    ClassMajorOk semanticEqLvl T cS.env p₁ ctorsAs params key ∧
    ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false ∧
    (∀ φ : LevelParam → Nat, Level.eval φ sI = Level.eval φ p₁.resSort) := by
  have hcaddrNotMem : ∀ {a : Bytes.Address} {ca : SV} {h₀ h₁ : Heap F},
      cS.κ (ixAddr a) ≠ Core.unresolvedKey → Heap.Extends hStart h₀ →
      Bytes.RepAddressRef addrTy h₀ a ca →
      ObservedIn calls "KernelCheck::caddr_is_peer" [ca, blocksV] h₀ (.field 0) h₁ →
      ctx.names.contains (cS.κ (ixAddr a)) = false :=
    fun h1 h2 h3 h4 => caddrNotMem_staged hwf hlf hmeta hgood hbas h1 h2 h3 h4
  have hmentZero : exprMentionsAny ctx.names ty = false :=
    expr_mentions_block_zero_any_staged hcaddrNotMem hext₅ hformerInstTm obsMentionsBlock
  have hidxFree : ty.piBinders.1.any (fun b => b.1.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = false :=
    piBinders_nestOcc_false_of_mentionsAny_false_u hmentZero hformerFv
  obtain ⟨csL, evLvl, hbdL⟩ := obsLevelEq
  obtain ⟨hrLvl, _⟩ := IxVM.Refinement.Levels.levelEqual_obs evLvl hbdL hrepLevel hrepBlock
  have hlvTrue : KernelLevels.levelEqual sI p₁.resSort = true := by
    cases h : KernelLevels.levelEqual sI p₁.resSort with
    | true => rfl
    | false =>
      rw [h] at hrLvl
      simp only [Bool.false_eq_true, ↓reduceIte] at hrLvl
      exact absurd (Aiur.Value.field.inj hrLvl) one_ne_zero
  have hsem : ∀ φ : LevelParam → Nat, Level.eval φ sI = Level.eval φ p₁.resSort :=
    KernelLevels.levelEqual_eq_true_sound hlvTrue
  exact ⟨classMajorOk_outside_of_auxClasses haux hnotMem hquot hctors hres hlen hscope hnest
    hfind hinst hsort hsem hpinInf happInf, hidxFree, hsem⟩

/-! ## Section 7: Top-Level `stage3_unconditional` Assembly & Kernel Axiom Guards -/

/-- **Top-level `stagedOver`-compatible Stage 3 assembly**: combines
1. `stage3_uniformOccs_uncond` (eliminating `hdepBnd` and `hlvlsBnd`, leaving only `hdomainsFree`),
2. `stage3_recSlots_both_forms` (handling both `form ≠ 2` and `form = 2`),
3. `posFieldOk_of_posAugTrace_obs` (observed-only WHNF, `NoLetHeap`-free, `StagedKeying`-based),
4. `stage3_ctorsPosOk_sorts_uncond` (eliminating `hsortUniq` via `bestSortInfPinTotal`/`bestSortSrtPinTotal`),
5. `checkBlockClassesAt`, `checkBlockPositivityAt`, and `nestSeedsAt` assembly. -/
theorem stage3_unconditional
    {calls : List (Call F)} {cS₁ : Core.ScopedCtx}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {T : OracleTables}
    {rc blocks members nlV npV : SV} {hStart : Heap F}
    {memberAddrs : List Bytes.Address} {Γu : Nat → KExpr}
    {motiveKeysCanon : List (ClassKey .anon)}
    (hkey : StagedKeying cS₁)
    (hwf : cS₁.t.wf = true)
    (hbound : Bounded calls)
    (hstore : LoadedReads.RunStore calls cS₁.E)
    (hlf : Core.ScopedLoadFacts cS₁)
    (hgood : Core.CoreGood cS₁ calls)
    (hT : OracleSound T)
    (hread : Declared.ReadsBlock calls cS₁.t cS₁.E b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀) cS₁.env cvTas p₁)
    (hCtors : BlockCtorsRunJ rulesJ cS₁.env cS₁.env (p₀.complete p₁).toBlockShape
      ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hnd₀ : p₀.memberNames.Nodup)
    (hnd₁ : p₁.memberNames.Nodup)
    (hmembersEq : p₁.members = (m0 :: dataRest).map Member.shape)
    (hnPEq : p₁.nP = m0.raw.params)
    (hrecsLen : p₁.recs.length = es.length)
    (hrec0Rp : ∀ rc0 e0, p₁.recs.head? = some rc0 → es.head? = some e0 →
      rc0.rP = e0.raw.params + e0.raw.motives + e0.raw.minors)
    (hctorsLen : ctorsAs.length = p₁.members.length)
    (hdataMem : (m0 :: dataRest).map Member.key = p₁.memberNames)
    (hdataRaw : ∀ j (hj : j < (m0 :: dataRest).length),
      ((m0 :: dataRest)[j]'hj).raw.params = p₁.nP ∧
      ∀ ms, p₁.members[j]? = some ms → ((m0 :: dataRest)[j]'hj).raw.indices = ms.nIdx)
    (hsmall : ∀ ms ∈ p₁.members, p₁.nP + ms.nIdx < 18446744069414584321)
    (hprojRec : ∀ j < p₁.memberNames.length,
      ∃ cm : Ixon.Constant, Ix.Cert.recordAt cS₁.E (iprjAddr (ixAddr b₀) j) = some cm ∧
        cm.info = .iPrj ⟨j.toUInt64, ixAddr b₀⟩ ∧
        Ingress.ConstantTablesValid cm)
    (hmemLt : p₁.memberNames.length < UInt64.size)
    (hprojUnique : ∀ (a : Bytes.Address) (cm : Ixon.Constant) (m : Nat),
      m < p₁.memberNames.length →
      Ix.Cert.recordAt cS₁.E (ixAddr a) = some cm →
      Ingress.ConstantTablesValid cm →
      cm.info = .iPrj ⟨m.toUInt64, ixAddr b₀⟩ →
      ixAddr a = iprjAddr (ixAddr b₀) m)
    -- Recursor-slot decomposition for both `form ≠ 2` and `form = 2`
    (hmotLen : motiveKeysCanon.length = es.length)
    (hkeyMap : ∀ (entries : List SV) (last : Heap F),
      OriginalPrefix calls b₀ last p₁.k entries →
      entries.length = motiveKeysCanon.length →
      (∀ (j : Nat) (entry : SV) (k : ClassKey .anon),
        entries[j]? = some entry → motiveKeysCanon[j]? = some k →
        (∀ p params us a_j, entry = .tuple [p, .field 0, params, us] →
          AddressRef last a_j p → k.ind = Core.keyOf cS₁.t (ixAddr a_j)) ∧
        (Auxiliary entry → k.ind ∉ p₁.memberNames)))
    (hrc0Wrap : ∀ rc0, p₁.recs.head? = some rc0 →
      ∃ (paramDoms motiveDoms minorDoms idxDoms selfArgs : List (Expr .anon))
        (selfKey : Key .anon) (selfLvls : List Level) (bm : BinderMeta) (selfPos : Nat),
        paramDoms.length = p₁.nP ∧
        motiveDoms.length = motiveKeysCanon.length ∧
        minorDoms.length = rc0.rP - p₁.nP - motiveKeysCanon.length ∧
        selfPos < motiveDoms.length + minorDoms.length ∧
        WrapRelSlot cS₁.env.find?
          (wrapForalls
            (wrapForalls
              (wrapForalls
                (wrapForalls
                  (.forallE
                    (Expr.mkAppN (.const selfKey selfLvls)
                      (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
                    (.app
                      (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                        ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
                      (.bvar 0))
                    bm)
                  idxDoms bm)
                minorDoms bm)
              motiveDoms bm)
            paramDoms bm)
          rc0.cvR.type ∧
        (∀ (pvsC : List (Expr .anon)) (i : Nat) (hi : i < motiveKeysCanon.length)
            (hiD : i < motiveDoms.length) (fvsC : List (Expr .anon)),
          pvsC.length = p₁.nP → fvsC.length = i →
          MotiveSlotAt (classNPcOf p₁ (mkFEnv cS₁.env))
            (instListAt fvsC 0 (instListAt pvsC i (motiveDoms[i]'hiD)))
            (motiveKeysCanon[i]'hi) ∧
          wrapperPinArity (motiveKeysCanon[i]'hi).ind = none) ∧
        (∀ (pvsC : List (Expr .anon)) (i : Nat) (hi : i < minorDoms.length)
            (fvsC : List (Expr .anon)),
          pvsC.length = p₁.nP → fvsC.length = motiveKeysCanon.length + i →
          MinorSlotAt p₁.nP (List.range motiveKeysCanon.length) (p₁.nP + motiveKeysCanon.length + i)
            (instListAt fvsC 0 (instListAt pvsC (motiveKeysCanon.length + i) (minorDoms[i]'hi)))))
    (hperRecWrap : ∀ rc ∈ p₁.recs,
      ∃ (paramDoms motiveDoms minorDoms idxDoms selfArgs : List (Expr .anon))
        (selfKey : Key .anon) (selfLvls : List Level) (bm : BinderMeta) (selfPos : Nat),
        paramDoms.length = p₁.nP ∧
        motiveDoms.length = motiveKeysCanon.length ∧
        paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length = rc.mI ∧
        selfPos < motiveKeysCanon.length ∧
        WrapRelSlot cS₁.env.find?
          (wrapForalls
            (wrapForalls
              (wrapForalls
                (wrapForalls
                  (.forallE
                    (Expr.mkAppN (.const selfKey selfLvls)
                      (selfArgs ++ (List.range idxDoms.length).map fun j => .bvar (idxDoms.length - 1 - j)))
                    (.app
                      (Expr.mkAppN (.bvar ((paramDoms.length + motiveDoms.length + minorDoms.length + idxDoms.length) - (paramDoms.length + selfPos)))
                        ((List.range idxDoms.length).map fun j => .bvar (idxDoms.length - j)))
                      (.bvar 0))
                    bm)
                  idxDoms bm)
                minorDoms bm)
              motiveDoms bm)
            paramDoms bm)
          rc.cvR.type)
    -- Best-sort oracle pinning at `cS₁.env` (no `hsortUniq` needed)
    (hinfEq : ∀ d x, T.inf cS₁.env d x = bestSortInfPinTotal p₁.resSort cS₁.env d x)
    (hsrtEq : ∀ d t, T.srt cS₁.env d t = bestSortSrtPinTotal p₁.resSort cS₁.env d t)
    -- `UniformOccs` circuit data & single narrow `hdomainsFree` hook
    (hnlEq : nlV = .field (p₁.lps.length : F))
    (hnpEq : npV = .field (p₁.nP : F))
    (hnl_lt : p₁.lps.length < 4294967296)
    (hnP_lt : p₁.nP < 72057594037927936)
    (hcover : ∀ a : Bytes.Address, cS₁.κ (ixAddr a) ∈ p₁.memberNames →
      ∃ b ∈ memberAddrs, ixAddr b = ixAddr a)
    (hmembersRep : ∀ h₁, Heap.Extends hStart h₁ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ memberAddrs members)
    (hbas : ∀ h₁, Heap.Extends hStart h₁ →
      RepList addrListEnum (Bytes.RepAddressRef addrTy) h₁ [b₀] blocks)
    (hperUnif : ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ct.1.levelParams = List.range ct.1.levelParams.length ∧
      p₁.lps.length = ct.1.levelParams.length ∧
      ct.1.type.hasFvar = false ∧
      (∃ bs body, ct.1.type.stripPis p₁.nP = some (bs, body)) ∧
      ∃ (ctyV nilV rUnif : SV) (h₀ h h' : Heap F) (csUnif : List (Call F)),
        Heap.Extends hStart h ∧
        Heap.Extends h₀ h ∧
        Decl.TmExact cS₁.κ 0 Γu h₀ 0 ct.1.type ctyV ∧
        LeadingForalls h₀ p₁.nP ctyV ∧
        RepList kexprListEnum (Decl.TmExact cS₁.κ 0 Γu · 0) h [] nilV ∧
        ({ name := "KernelModeled::check_uniform_occs",
           args := [ctyV, members, nlV, npV, .field 0, nilV], heap := h } : Call F) ∈ calls ∧
        (∀ cl ∈ csUnif, cl ∈ calls) ∧
        ObsFn W "KernelModeled::check_uniform_occs"
          [ctyV, members, nlV, npV, .field 0, nilV] h rUnif h' csUnif)
    (hdomainsFree : ∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
      ∀ bs body, ct.1.type.stripPis p₁.nP = some (bs, body) →
        ∀ pr ∈ bs, exprMentionsAny p₁.memberNames pr.1 = false) :
    ∃ (ctx : NestCtx .anon) (holes : List (Expr .anon))
      (rc0 : RecShape .anon) (motiveKeys : List (ClassKey .anon)) (nMin : Nat)
      (pvs : List (Expr .anon)) (bodyRec : Expr .anon),
      blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas cS₁.env.find? = .ok (ctx, holes) ∧
      BlockPeerMeta cS₁ ctx b₀ ∧
      -- Unconditional `UniformOccs` (no `hdepBnd`, no `hlvlsBnd`)
      (∀ cs ∈ ctorsAs, ∀ ct ∈ cs,
        ∃ e args h h',
          UniformOccsTrace members nlV npV (.field 0) args e h h' ∧
          ct.1.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP = false ∧
          (∃ bs body, ct.1.type.stripPis ctx.nP = some (bs, body)) ∧
          (∀ crest, nestRootCanon ctx ct.1 = some crest → crest.nestOcc ctx.names 0 0 = false)) ∧
      -- Unified recursor-slot decomposition for both `form ≠ 2` and `form = 2`
      p₁.recs.head? = some rc0 ∧
      rc0.rP - p₁.nP = motiveKeys.length + nMin ∧
      openPisAtFvars p₁.nP rc0.cvR.type 0 = some (pvs, bodyRec) ∧
      (∀ i (hi : i < motiveKeys.length), ∀ cur,
        (∃ fvs, openPisAtFvars i bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MotiveSlotAt (classNPcOf p₁ (mkFEnv cS₁.env)) dom (motiveKeys[i]'hi)) ∧
      (∀ i < nMin, ∀ cur,
        (∃ fvs, openPisAtFvars (motiveKeys.length + i) bodyRec p₁.nP = some (fvs, cur)) →
        ∃ dom rest bm, cur = .forallE dom rest bm ∧
          MinorSlotAt p₁.nP (List.range motiveKeys.length) (p₁.nP + motiveKeys.length + i) dom) ∧
      (∀ rc ∈ p₁.recs,
        ∃ (fvs : List (Expr .anon)) (concl : Expr .anon) (c : Nat) (tyP : Expr .anon),
          openPisAtFvars (rc.mI + 1) rc.cvR.type 0 = some (fvs, concl) ∧
          concl.getAppFn = .fvar (p₁.nP + c) tyP ∧
          c < motiveKeys.length) ∧
      p₁.k ≤ motiveKeys.length ∧
      (∀ (j : Nat) (k : ClassKey .anon), j < p₁.k → motiveKeys[j]? = some k →
        p₁.memberNames[j]? = some k.ind) ∧
      (∀ k ∈ motiveKeys.drop p₁.k, k.ind ∉ p₁.memberNames) ∧
      -- `NoLetHeap`-free, `stagedOver`-compatible, observed-only `PosFieldOk` extraction
      (PosAugBridgeObs T cS₁ ctx calls rc →
        (∀ {n : Key .anon} {usE : List Level} {args_nest : List KExpr} {nPc : Nat},
          ctx.names.contains n = false →
          nPc ≤ args_nest.length →
          (args_nest.drop nPc).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt 0)) = true →
          (Expr.mkAppN (.const n usE) args_nest).nestOcc ctx.names ctx.nP (ctx.hiAt 0) = true →
          ∃ (nIdx : Nat) (ctyE : Expr .anon) (ctors : List (ConstantVal .anon × Nat)),
            nestContainer ctx n = some (nPc, ctors) ∧
            nestCtorsResolved ctx.find? n = true ∧
            n ≠ quotName ∧
            (args_nest.take nPc).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt 0) = true ∧
            nestInstTypeAt (m := CheckM .anon) semanticEqLvl ctx (ctx.hiAt 0) ⟨n, usE, args_nest.take nPc⟩ =
              .ok (nIdx, ctyE) ∧
            args_nest.length = nPc + nIdx ∧
            ∃ fuel₀, ContKeyOk semanticEqLvl (oracleOps T) cS₁.env ctx fuel₀ [] [] n usE (args_nest.take nPc) nPc ctyE) →
        ∀ {d : Nat} {types dom nonOrd : SV} {h h' : Heap F},
          PosAugTrace calls rc blocks d types dom nonOrd h h' →
          ∀ {d_circ dep kb : Nat} {Γ : Nat → KExpr} {e_raw e_nest : KExpr},
            Heap.Extends hStart h →
            Core.RCRep cS₁.t cS₁.lim h rc →
            Core.TypesRep cS₁.κ Γ h d_circ types →
            Core.GhostScoped Γ d_circ →
            Core.Tm cS₁.κ d_circ Γ h 0 e_raw dom →
            PosRel ctx d_circ dep e_raw e_nest →
            ∃ fuelMin : Nat, ∀ fuel ≥ fuelMin,
              ∃ k w,
                PosFieldOk semanticEqLvl (oracleOps T) cS₁.env ctx fuel [] [] dep kb e_nest k w ∧
                (k ≠ .ordinary → nonOrd ≠ .field 0)) ∧
      -- `hsortUniq`-free sort typing for any field domain witnessed by `Infer` + `Red _ (.sort u)`
      (∀ {d : Nat} {e ty : Expr .anon} {u : Level},
        Infer cS₁.env .full d e ty →
        Red cS₁.env d ty (.sort u) →
        ((Level.isEquiv ctx.sort .zero == some true) = false →
          ∀ φ : LevelParam → Nat, Level.eval φ u ≤ Level.eval φ ctx.sort) →
        ∃ ty' u',
          (oracleOps T).inferType cS₁.env d e = .ok ty' ∧
          (oracleOps T).ensureSort cS₁.env d ty' = .ok u' ∧
          ((Level.isEquiv ctx.sort .zero == some true) = false →
            ∀ φ : LevelParam → Nat, Level.eval φ u' ≤ Level.eval φ ctx.sort)) := by
  have _ := hT; have _ := hCtors; have _ := hctorsLen
  obtain ⟨cv0, pq, holes, _, _, _, hctx, _, _, hctxNd, hparamsLen⟩ :=
    blockNestCtx_of_blockIndsRunJ hInd hnd₀
  set ctx := (p₀.complete p₁).nestCtx pq.1 cS₁.env.find?
  have hctx' : blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas cS₁.env.find? =
      .ok (ctx, holes) := hctx
  obtain ⟨hctxNames, hctxNP, hctxLps, hctxSort, _⟩ := blockNestCtx_fields hctx
  have hmeta : BlockPeerMeta cS₁ ctx b₀ :=
    blockPeerMeta_staged hkey hInd hread hstore hnd₀ hctx hdataMem hdataRaw hsmall hprojRec hmemLt hprojUnique
  have hunif := stage3_uniformOccs_uncond (cS := cS₁) (ctx := ctx) (ctorsAs := ctorsAs) (Γ := Γu)
    hbound (hctxLps ▸ hnlEq) (hctxNP ▸ hnpEq) (hctxLps ▸ hnl_lt) (hctxNP ▸ hnP_lt)
    (hctxNames ▸ hcover) hmembersRep
    (by
      have h1 : ctx.lps = p₁.lps := hctxLps
      have h2 : ctx.nP = p₁.nP := hctxNP
      intro cs hcs ct hct
      have hp := hperUnif cs hcs ct hct
      exact ⟨hp.1, by rw [h1]; exact hp.2.1, hp.2.2.1,
        by rw [h2]; exact hp.2.2.2.1, by rw [h2]; exact hp.2.2.2.2⟩)
    (by
      have h1 : ctx.names = p₁.memberNames := hctxNames
      have h2 : ctx.nP = p₁.nP := hctxNP
      intro cs hcs ct hct bs body hstrip pr hpr
      rw [h1]
      exact hdomainsFree cs hcs ct hct bs body (by rw [← h2]; exact hstrip) pr hpr)
  obtain ⟨rc0, motiveKeys, nMin, pvs, bodyRec, _, _, hhead, hrpSub, hopPA, hmot, hmin, hrecConcl,
    hkLe, hpref, hsuff⟩ :=
    stage3_recSlots_both_forms hread hmembersEq
      (fun m h => by injection h with hm; subst hm; exact hnPEq)
      hrecsLen hrec0Rp hmotLen hkeyMap hrc0Wrap hperRecWrap
  refine ⟨ctx, holes, rc0, motiveKeys, nMin, pvs, bodyRec, hctx', hmeta, hunif,
    hhead, hrpSub, hopPA, hmot, hmin, hrecConcl, hkLe, hpref, hsuff, ?_, ?_⟩
  · intro hobsWhnf hcont
    exact posFieldOk_of_posAugTrace_obs hwf hlf hmeta hgood (hctxNames ▸ hnd₁) hparamsLen hbas
      hobsWhnf hcont
  · intro d e ty u hinf hsrt hle
    exact oracleOps_bestSortTotal_infer_ensureSort (hctxSort ▸ hinfEq d) (hctxSort ▸ hsrtEq d)
      hinf hsrt hle

/-! ## Section 8: Kernel Axiom Guards -/

#guard_kernel_axioms IxVM_A.Ordinary.stagedKeying_of_stagedOver
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.caddr_is_peer_block_spec_staged
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.caddrNotMem_staged
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.memBlockPos_staged
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.memBlockNeg_staged
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.expr_mentions_block_zero_any_staged
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.list_any_mentions_block_zero_any_staged
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.blockPeerMeta_staged
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformOccs_nestRootCanon_occ_false_uncond
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_uniformOccs_uncond
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.posFieldOk_of_posAugTrace_obs
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.fieldsPosOk_of_posFieldsTrace_obs
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleSound_obsWhnfPin
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.mkPosOraclePinned_obsWhnfPin_occDeep_false
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.minorSlotAt_of_wrapRelSlot
  [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.motiveSlotAt_of_wrapRelSlot
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_recSlots_both_forms
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.bestSortPinsTotal_sound
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.oracleOps_bestSortTotal_infer_ensureSort
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_ctorsPosOk_sorts_uncond
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_auxClassEntry_majorOk_staged
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage3_unconditional
  [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
