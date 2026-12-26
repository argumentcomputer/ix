import IxVM_A_Refinement.Decl.ModeledBlockObs
import IxVM_A_Refinement.Decl.StagedLoads
import IxVM_A_Refinement.Assembly.NativeBlockStage
import IxVM_A_Refinement.Assembly.NativeBlockCtorLoads
import IxVM_A_Refinement.Assembly.ModeledStoreFacts
import IxVM_A_Refinement.Assembly.ModeledStoreStep
import IxVM_A_Refinement.Assembly.FoldClause
import IxVM_A_Refinement.Assembly.ProjSafe
import IxVM_A_Refinement.Ingress.TraceRecords
import IxVM_A_Refinement.StatementRel.LoadedReadsWalked
import IxVM_A_Refinement.StatementRel.ReadsMono

/-! # Multi-former staging and pre-pass extraction for checked modeled inductive blocks

Given a modeled inductive block `(B, cb, ms)` (`FamBlockRecord E B cb ms`) with an observed
`KernelModeled::check_modeled_block_info` call (`ModeledBlockCallAtLim`), constructs all staging
inputs needed by `Decl.modeled_block_info_obs`:

1. **Heap-level block-mention exclusion (`expr_mentions_block_zero_addrIn_spec`)**: proves directly
   on `Core.AddrIn` (handling `Let` nodes as well as `Const`/`Proj`) that `expr_mentions_block = 0`
   forbids any member key among reachable addresses.
2. **Canonical former load (`ind_load_canon`)**: multi-member twin of `LoadedReads.ctor_load_canon`
   for `Ingress::get_ci` on `iprjAddr B mIdx`.
3. **Multi-member peer metadata (`blockPeerReads_of_muts`)**: builds `Decl.BlockPeerReads` on
   `cR = Ingress.traceRecordCtx ⟨E, env, t, lim⟩ cs`, together with `RawRecordFacts cR` and
   `RawRecordCoverage cR`.
4. **Pure pre-stage extraction (`modeledBlock_preStage`)**: extracts `members : List ModeledMemberData`,
   `memberNames`, `memberNIdxs`, `memberNCtors`, `bnl`, `nP`, per-member and per-constructor readings,
   scoping, annotations, non-role facts, and former `constsResolve env = true` using only `cS₀` and `cR`.
5. **Multi-former stage environment (`cS₁`)**: builds `env₁ = ⟨(members.map stageFormerInfo).reverse ++ env.consts⟩`,
   `CoreEnvFacts cS₁.toCtx`, `ScopedLoadFacts cS₁` (with vacuous `unitLikeRaw` from `ms.size ≥ 2` or
   `hunitFree`), and `ModeledMemberLoadAt cS₀.κ cS₁.κ t b₀ nP calls_mb members`.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

universe u

namespace IxVM.Refinement.Typing

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM_A (F)
open IxVM.Consistency
open Ix.Kernel (ConstantInfo ConstantVal IndCaps Key Level LevelParam Env EnvExt)
open Ix.Kernel.Semantics (NativeFam)

/-! ## Section 1: `AddrIn`/`ProjIn` and `expr_mentions_block = 0` -/

private theorem loadValue_ptr_eq_cell {h₀ h : Heap F} (ext : Heap.Extends h₀ h)
    {addr : Nat} {v₁ v₂ : SourceValue F}
    (hc : h₀[addr]? = some v₁) (hl : loadValue h (.ptr (.enum Core.kexprEnum) addr) = .ok v₂) :
    v₁ = v₂ := by
  simp only [loadValue, ext.getElem?_eq hc, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at hl
  split at hl
  · cases hl
  · exact Except.ok.inj hl

private theorem tag_contra {e₁ e₂ t₁ t₂ : String} {xs₁ xs₂ : List (SourceValue F)}
    (h : Value.construct e₁ t₁ xs₁ = .construct e₂ t₂ xs₂) (hne : t₁ ≠ t₂) : False := by
  injection h with _ ht _
  exact hne ht

private theorem cell_tag_contra {h : Heap F} {addr : Nat} {t₁ t₂ : String}
    {xs₁ xs₂ : List (SourceValue F)}
    (h1 : h[addr]? = some (.construct Core.kexprEnum t₁ xs₁))
    (h2 : h[addr]? = some (.construct Core.kexprEnum t₂ xs₂))
    (hne : t₁ ≠ t₂ := by decide) : False :=
  tag_contra (Option.some.inj (h1.symm.trans h2)) hne

private theorem kexpr_cell_contra {h₀ h : Heap F} (ext : Heap.Extends h₀ h)
    {addr : Nat} {t₁ t₂ : String} {xs₁ xs₂ : List (SourceValue F)}
    (hc : h₀[addr]? = some (.construct Core.kexprEnum t₁ xs₁))
    (hl : loadValue h (.ptr (.enum Core.kexprEnum) addr) = .ok (.construct Core.kexprEnum t₂ xs₂))
    (hne : t₁ ≠ t₂ := by decide) : False :=
  tag_contra (loadValue_ptr_eq_cell ext hc hl) hne

theorem expr_mentions_block_zero_addrIn_spec {c : Core.ScopedCtx} [c.TableKeyed]
    {B : _root_.Address} {b₀ : Bytes.Address} {memberNames : List Core.KKey} {nl nP : Nat}
    {memberNIdxs memberNCtors : List Nat}
    {pe bas : SourceValue F} {h₀ h h' : Heap F} {cs : List (Call F)}
    (hb₀ : Core.ixAddr b₀ = B)
    (hpeer : Decl.BlockPeerReads c B memberNames nl nP memberNIdxs memberNCtors)
    (hlf : Core.RawRecordFacts c)
    (hgood : Core.Good c.toCtx cs)
    (hscope : Core.RawRecordCoverage c cs)
    (ext₀ : Heap.Extends h₀ h)
    (hproj : ∀ a, Core.ProjIn h₀ pe a → memberNames.contains (c.κ (Core.ixAddr a)) = false)
    (hbas : RepList Core.addrListEnum (Bytes.RepAddressRef Core.addrTy) h [b₀] bas)
    (ev : ObsFn Core.W "KernelCheck::expr_mentions_block" [pe, bas] h (.field 0) h' cs)
    {a : Bytes.Address} (hin : Core.AddrIn h₀ pe a) :
    memberNames.contains (c.κ (Core.ixAddr a)) = false := by
  match Obs.«KernelCheck::expr_mentions_block».obs ev with
  | .BVar (ld12 := ld) .. =>
    cases hin with
    | const cell _ | projHead cell _ | projArg cell _ | appFn cell _ | appArg cell _
    | lamTy cell _ | lamBody cell _ | forallTy cell _ | forallBody cell _
    | letTy cell _ | letVal cell _ | letBody cell _ =>
      exact (kexpr_cell_contra ext₀ cell ld).elim
  | .Srt (ld12 := ld) .. =>
    cases hin with
    | const cell _ | projHead cell _ | projArg cell _ | appFn cell _ | appArg cell _
    | lamTy cell _ | lamBody cell _ | forallTy cell _ | forallBody cell _
    | letTy cell _ | letVal cell _ | letBody cell _ =>
      exact (kexpr_cell_contra ext₀ cell ld).elim
  | .Lit (ld12 := ld) .. =>
    cases hin with
    | const cell _ | projHead cell _ | projArg cell _ | appFn cell _ | appArg cell _
    | lamTy cell _ | lamBody cell _ | forallTy cell _ | forallBody cell _
    | letTy cell _ | letVal cell _ | letBody cell _ =>
      exact (kexpr_cell_contra ext₀ cell ld).elim
  | .Const (cs66 := cs66) (ld12 := ld) (ev68 := ev_peer) (hc85 := hc) .. =>
    subst hc
    cases hin with
    | const cell ra =>
      have heq := loadValue_ptr_eq_cell ext₀ cell ld
      injection heq with _ _ hargs
      injection hargs with hap _
      subst hap
      have hg1 : Core.Good c.toCtx cs66 := hgood.sub (fun x hx => by simp [hx])
      have hs1 : Core.RawRecordCoverage c cs66 := hscope.sub (fun x hx => by simp [hx])
      have ra_h := Bytes.repAddressRef_heapMono₂ Core.addrTy ext₀ ra
      rcases Decl.caddr_is_peer_block_spec hb₀ hpeer hlf hg1 hs1 ra_h hbas ev_peer with
        ⟨h01, _⟩ | ⟨_, hne⟩
      · exact nomatch h01
      · exact hne
    | projHead cell _ | projArg cell _ | appFn cell _ | appArg cell _
    | lamTy cell _ | lamBody cell _ | forallTy cell _ | forallBody cell _
    | letTy cell _ | letVal cell _ | letBody cell _ =>
      exact (kexpr_cell_contra ext₀ cell ld).elim
  | .App_n1 (he138 := hr) .. | .Lam_n1 (he226 := hr) .. | .Forall_n1 (he314 := hr) ..
  | .Let_n1 (he401 := hr) .. | .Let_other_n1 (he443 := hr) .. =>
    exact nomatch hr
  | .App_other (cs115 := cs1) (cs148 := cs2) (ld12 := ld) (ev117 := ev1) (hne141 := hne1)
      (ev150 := ev2) (hc167 := hc) .. =>
    rcases Decl.expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have hg1 : Core.Good c.toCtx cs1 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs1 : Core.RawRecordCoverage c cs1 := hscope.sub (fun x hx => by simp [hc, hx])
      have hg2 : Core.Good c.toCtx cs2 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs2 : Core.RawRecordCoverage c cs2 := hscope.sub (fun x hx => by simp [hc, hx])
      cases hin with
      | appFn cell sub =>
        have heq := loadValue_ptr_eq_cell ext₀ cell ld
        injection heq with _ _ hargs; injection hargs with hf _; subst hf
        exact expr_mentions_block_zero_addrIn_spec hb₀ hpeer hlf hg1 hs1 ext₀
          (fun x hx => hproj x (.appFn cell hx)) hbas ev1 sub
      | appArg cell sub =>
        have heq := loadValue_ptr_eq_cell ext₀ cell ld
        injection heq with _ _ hargs; injection hargs with _ hargs; injection hargs with ha _; subst ha
        exact expr_mentions_block_zero_addrIn_spec hb₀ hpeer hlf hg2 hs2 (ext₀.trans ev1.heap_extends)
          (fun x hx => hproj x (.appArg cell hx))
          (repList_heapMono₂ Core.addrListEnum (Bytes.repAddressRef_heapMono₂ Core.addrTy)
            ev1.heap_extends hbas) ev2 sub
      | const cell _ | projHead cell _ | projArg cell _ | lamTy cell _ | lamBody cell _
      | forallTy cell _ | forallBody cell _ | letTy cell _ | letVal cell _ | letBody cell _ =>
        exact (kexpr_cell_contra ext₀ cell ld).elim
    · exact absurd hv1 hne1
  | .Lam_other (cs203 := cs1) (cs236 := cs2) (ld12 := ld) (ev205 := ev1) (hne229 := hne1)
      (ev238 := ev2) (hc255 := hc) .. =>
    rcases Decl.expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have hg1 : Core.Good c.toCtx cs1 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs1 : Core.RawRecordCoverage c cs1 := hscope.sub (fun x hx => by simp [hc, hx])
      have hg2 : Core.Good c.toCtx cs2 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs2 : Core.RawRecordCoverage c cs2 := hscope.sub (fun x hx => by simp [hc, hx])
      cases hin with
      | lamTy cell sub =>
        have heq := loadValue_ptr_eq_cell ext₀ cell ld
        injection heq with _ _ hargs; injection hargs with ht _; subst ht
        exact expr_mentions_block_zero_addrIn_spec hb₀ hpeer hlf hg1 hs1 ext₀
          (fun x hx => hproj x (.lamTy cell hx)) hbas ev1 sub
      | lamBody cell sub =>
        have heq := loadValue_ptr_eq_cell ext₀ cell ld
        injection heq with _ _ hargs; injection hargs with _ hargs; injection hargs with hb _; subst hb
        exact expr_mentions_block_zero_addrIn_spec hb₀ hpeer hlf hg2 hs2 (ext₀.trans ev1.heap_extends)
          (fun x hx => hproj x (.lamBody cell hx))
          (repList_heapMono₂ Core.addrListEnum (Bytes.repAddressRef_heapMono₂ Core.addrTy)
            ev1.heap_extends hbas) ev2 sub
      | const cell _ | projHead cell _ | projArg cell _ | appFn cell _ | appArg cell _
      | forallTy cell _ | forallBody cell _ | letTy cell _ | letVal cell _ | letBody cell _ =>
        exact (kexpr_cell_contra ext₀ cell ld).elim
    · exact absurd hv1 hne1
  | .Forall_other (cs291 := cs1) (cs324 := cs2) (ld12 := ld) (ev293 := ev1) (hne317 := hne1)
      (ev326 := ev2) (hc343 := hc) .. =>
    rcases Decl.expr_mentions_block_ret_bit ev1 with hv0 | hv1
    · rw [hv0] at ev1
      have hg1 : Core.Good c.toCtx cs1 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs1 : Core.RawRecordCoverage c cs1 := hscope.sub (fun x hx => by simp [hc, hx])
      have hg2 : Core.Good c.toCtx cs2 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs2 : Core.RawRecordCoverage c cs2 := hscope.sub (fun x hx => by simp [hc, hx])
      cases hin with
      | forallTy cell sub =>
        have heq := loadValue_ptr_eq_cell ext₀ cell ld
        injection heq with _ _ hargs; injection hargs with ht _; subst ht
        exact expr_mentions_block_zero_addrIn_spec hb₀ hpeer hlf hg1 hs1 ext₀
          (fun x hx => hproj x (.forallTy cell hx)) hbas ev1 sub
      | forallBody cell sub =>
        have heq := loadValue_ptr_eq_cell ext₀ cell ld
        injection heq with _ _ hargs; injection hargs with _ hargs; injection hargs with hb _; subst hb
        exact expr_mentions_block_zero_addrIn_spec hb₀ hpeer hlf hg2 hs2 (ext₀.trans ev1.heap_extends)
          (fun x hx => hproj x (.forallBody cell hx))
          (repList_heapMono₂ Core.addrListEnum (Bytes.repAddressRef_heapMono₂ Core.addrTy)
            ev1.heap_extends hbas) ev2 sub
      | const cell _ | projHead cell _ | projArg cell _ | appFn cell _ | appArg cell _
      | lamTy cell _ | lamBody cell _ | letTy cell _ | letVal cell _ | letBody cell _ =>
        exact (kexpr_cell_contra ext₀ cell ld).elim
    · exact absurd hv1 hne1
  | .Let_other_other (cs378 := cs1) (cs420 := cs2) (cs453 := cs3) (ld12 := ld)
      (ev380 := ev1) (hne404 := hne1) (ev422 := ev2) (hne446 := hne2) (ev455 := ev3)
      (hc472 := hc) .. =>
    rcases Decl.expr_mentions_block_ret_bit ev1 with hv1_0 | hv1_1
    · rw [hv1_0] at ev1
      rcases Decl.expr_mentions_block_ret_bit ev2 with hv2_0 | hv2_1
      · rw [hv2_0] at ev2
        have hg1 : Core.Good c.toCtx cs1 := hgood.sub (fun x hx => by simp [hc, hx])
        have hs1 : Core.RawRecordCoverage c cs1 := hscope.sub (fun x hx => by simp [hc, hx])
        have hg2 : Core.Good c.toCtx cs2 := hgood.sub (fun x hx => by simp [hc, hx])
        have hs2 : Core.RawRecordCoverage c cs2 := hscope.sub (fun x hx => by simp [hc, hx])
        have hg3 : Core.Good c.toCtx cs3 := hgood.sub (fun x hx => by simp [hc, hx])
        have hs3 : Core.RawRecordCoverage c cs3 := hscope.sub (fun x hx => by simp [hc, hx])
        have ext12 := ev1.heap_extends.trans ev2.heap_extends
        cases hin with
        | letTy cell sub =>
          have heq := loadValue_ptr_eq_cell ext₀ cell ld
          injection heq with _ _ hargs; injection hargs with ht _; subst ht
          exact expr_mentions_block_zero_addrIn_spec hb₀ hpeer hlf hg1 hs1 ext₀
            (fun x hx => hproj x (.letTy cell hx)) hbas ev1 sub
        | letVal cell sub =>
          have heq := loadValue_ptr_eq_cell ext₀ cell ld
          injection heq with _ _ hargs; injection hargs with _ hargs; injection hargs with hv _; subst hv
          exact expr_mentions_block_zero_addrIn_spec hb₀ hpeer hlf hg2 hs2 (ext₀.trans ev1.heap_extends)
            (fun x hx => hproj x (.letVal cell hx))
            (repList_heapMono₂ Core.addrListEnum (Bytes.repAddressRef_heapMono₂ Core.addrTy)
              ev1.heap_extends hbas) ev2 sub
        | letBody cell sub =>
          have heq := loadValue_ptr_eq_cell ext₀ cell ld
          injection heq with _ _ hargs; injection hargs with _ hargs
          injection hargs with _ hargs; injection hargs with hb _; subst hb
          exact expr_mentions_block_zero_addrIn_spec hb₀ hpeer hlf hg3 hs3 (ext₀.trans ext12)
            (fun x hx => hproj x (.letBody cell hx))
            (repList_heapMono₂ Core.addrListEnum (Bytes.repAddressRef_heapMono₂ Core.addrTy)
              ext12 hbas) ev3 sub
        | const cell _ | projHead cell _ | projArg cell _ | appFn cell _ | appArg cell _
        | lamTy cell _ | lamBody cell _ | forallTy cell _ | forallBody cell _ =>
          exact (kexpr_cell_contra ext₀ cell ld).elim
      · exact absurd hv2_1 hne2
    · exact absurd hv1_1 hne1
  | .Proj (cs516 := cs1) (ld12 := ld) (ev518 := ev1) (hc535 := hc) .. =>
    cases hin with
    | projHead cell ra =>
      exact hproj a (.head cell ra)
    | projArg cell sub =>
      have heq := loadValue_ptr_eq_cell ext₀ cell ld
      injection heq with _ _ hargs; injection hargs with _ hargs
      injection hargs with _ hargs; injection hargs with he _; subst he
      have hg1 : Core.Good c.toCtx cs1 := hgood.sub (fun x hx => by simp [hc, hx])
      have hs1 : Core.RawRecordCoverage c cs1 := hscope.sub (fun x hx => by simp [hc, hx])
      exact expr_mentions_block_zero_addrIn_spec hb₀ hpeer hlf hg1 hs1 ext₀
        (fun x hx => hproj x (.projArg cell hx)) hbas ev1 sub
    | const cell _ | appFn cell _ | appArg cell _ | lamTy cell _ | lamBody cell _
    | forallTy cell _ | forallBody cell _ | letTy cell _ | letVal cell _ | letBody cell _ =>
      exact (kexpr_cell_contra ext₀ cell ld).elim
termination_by cs.length
decreasing_by
  all_goals
    simp only [hc, List.length_cons, List.length_append]
    omega

/-! ## Section 2: Canonical former load (`ind_load_canon`) and `blockPeerReads_of_muts` -/

private theorem toUInt64_toNat_ms {n : Nat} (hn : n < UInt64.size) : n.toUInt64.toNat = n := by
  change (UInt64.ofNat n).toNat = n
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hn

/-- **An inductive member load (`Ingress::get_ci`) on a held block, read exactly.**
Multi-member twin of `LoadedReads.ctor_load_canon`: produces the canonical annotation `ty'`,
raw image `R'`, `RawTmExact` under `keyOf t`, and `TmCExact` under any keying agreeing with
`keyOf t` on reachable `AddrIn` cells (with `ProjPermitted` on `ProjIn` cells). -/
theorem ind_load_canon {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ()) {E : Ixon.Env}
    {cs : List (Call F)}
    (hnc : ¬ View.HashedCollision { env := E } [] cs) (hbound : Bounded cs)
    {a : Bytes.Address} {addr ptr : SourceValue F} {h h' : Heap F}
    (ha : Bytes.RepAddressRef Core.addrTy h a addr)
    (ev : ObsFn Core.W "Ingress::get_ci" [addr] h ptr h' cs)
    {B : _root_.Address} {mIdx : Nat} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {ind : Ixon.Inductive}
    (hmIdx_u64 : mIdx < UInt64.size)
    (ha_iprj : Core.ixAddr a = Core.iprjAddr B mIdx)
    (hproj : recordOf E (Core.iprjAddr B mIdx) = some (memberProjection B mIdx (.indc ind)))
    (hblock : recordOf E B = some cb) (hmuts : cb.info = .muts ms)
    (hmem : ms[mIdx]? = some (.indc ind))
    {ty₀ : Ix.Kernel.Expr .anon}
    (hty : (exprReader t (fun x => E.blobs.get? x) cb id (blockSelf t B ms)).read ind.typ = .ok ty₀)
    (hlbb : ty₀.looseBVarsBounded 0 = true)
    (hdef : ty₀.allLevelParamsDefined (List.range ind.lvls.toNat) = true) :
    ∃ (tyPtr blkPtr : SourceValue F) (b' : Bytes.Address) (ty' R' : Ix.Kernel.Expr .anon),
      loadValue h' ptr = .ok (.construct Core.kciEnum "Induct"
        [.field (ind.lvls.toNat : F), tyPtr, .field (ind.params.toNat : F),
          .field (ind.indices.toNat : F), .field (ind.ctors.size : F),
          Ingress.repBoolField ind.isUnsafe, blkPtr, .field (mIdx : F)]) ∧
      Bytes.RepAddressRef Core.addrTy h' b' blkPtr ∧
      Core.ixAddr b' = B ∧
      ind.lvls.toNat < 4294967296 ∧ ind.params.toNat < 72057594037927936 ∧
      ind.indices.toNat < 72057594037927936 ∧ ind.ctors.size < 72057594037927936 ∧
      LoadedReads.canonAnn cb (List.range ind.lvls.toNat)
        ((Ingress.mutsRootOffset ms.toList mIdx : Nat) : F) ind.typ ty₀ = some ty' ∧
      LoadedReads.canonRawAnn cb (List.range ind.lvls.toNat)
        ((Ingress.mutsRootOffset ms.toList mIdx : Nat) : F) ind.typ ty₀ = some R' ∧
      Annotates ty' ty₀ ∧
      (∀ d Γ, Decl.RawTmExact (Core.keyOf t) d Γ h' 0
        (Core.posOf (List.range ind.lvls.toNat) R') (Core.posOf (List.range ind.lvls.toNat) ty')
        tyPtr) ∧
      (∀ x, Core.ProjIn h' tyPtr x →
        ∃ i ∈ usedRefIdxs cb, cb.refs.toList[i]? = some (Core.ixAddr x)) ∧
      (∀ x, Core.AddrIn h' tyPtr x →
        (∃ i ∈ usedRefIdxs cb, cb.refs.toList[i]? = some (Core.ixAddr x)) ∨
        Core.ixAddr x ∈ Ingress.blockRecurAddrs B ms.toList) ∧
      ∀ κ : _root_.Address → Core.KKey,
        (∀ x, Core.AddrIn h' tyPtr x → κ (Core.ixAddr x) = Core.keyOf t (Core.ixAddr x)) →
        (∀ x, Core.ProjIn h' tyPtr x → Core.ProjPermitted κ (Core.ixAddr x)) →
        Decl.TmCExact κ h' (Core.posOf (List.range ind.lvls.toNat) ty') tyPtr := by
  obtain ⟨rawBytes, c', hh, haddr, hex, -, hres⟩ := Ingress.get_ci_block_trace_spec hbound ha ev
  have hrec : recordOf E (Core.ixAddr a) = some (memberProjection B mIdx (.indc ind)) := by
    rw [ha_iprj]; exact hproj
  obtain ⟨lc, hget, hdec⟩ := LoadedReads.recordOf_inv hrec
  have hb : rawBytes = lc.rawBytes := Core.load_escape hget hnc rawBytes hh haddr
  have hc : c' = memberProjection B mIdx (.indc ind) := by
    rw [hb, hdec] at hex; exact (Except.ok.inj hex).symm
  subst hc
  have hinfo : (memberProjection B mIdx (.indc ind)).info = .iPrj ⟨mIdx.toUInt64, B⟩ := rfl
  unfold Ingress.GetCIBlockTraceResult at hres
  rw [hinfo] at hres
  have hmIdx_eq : mIdx.toUInt64.toNat = mIdx := toUInt64_toNat_ms hmIdx_u64
  obtain ⟨hidx, blkBytes, cb', ms', ind', blobs, tree, plan, v, hhB, haB, hexB, hcb, hms,
    hhp, built, planned, hld, hraw, hlev⟩ := hres
  obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hblock
  have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hnc blkBytes hhB haB
  have hcB : cb = cb' := by
    rw [hbB, hdecB] at hexB; exact Except.ok.inj hexB
  subst hcB
  have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hmuts.symm.trans hcb)
  subst hmsEq
  have hms' : ms[mIdx]? = some (.indc ind') := by
    rw [← Array.getElem?_toList, ← hmIdx_eq]; exact hms
  have hiEq : ind = ind' := Ixon.MutConst.indc.inj (Option.some.inj (hmem.symm.trans hms'))
  subst hiEq
  have hagree := LoadedReads.blobReadAgreement_of_noCollision hnc hhp t
  obtain ⟨hlvls, hp56, hi56, hc56, -, tyPtr, blkPtr, b', hb_eq, hb_rep, hv, rty⟩ := hraw
  subst hv
  obtain ⟨count, typePtr, fields, shape, trace⟩ := hlev
  injection shape with _ _ hargs
  injection hargs with _ hrest
  injection hrest with htp _
  subst htp
  have hread' : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t (fun x => E.blobs.get? x)) cb
      (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat))
      (blockSelf t B ms)).read ind.typ = .ok ty₀ := by
    have h1 : (exprReader t (fun x => E.blobs.get? x) cb
        (Ix.Kernel.Reader.recParam (List.range ind.lvls.toNat))
        (blockSelf t B ms)).read ind.typ = .ok ty₀ := by
      rw [Assembly.recParam_range]; exact hty
    exact h1
  obtain ⟨R', E', hann, hrawE, htrace, hrtrace⟩ :=
    rty.toRawTmCExactTrace_of_blobAgreement (κ := Core.keyOf t) (ps := List.range ind.lvls.toNat)
      (by simp) (by simpa using hlvls) (LoadedReads.readCtx_keyAt_inv ht _)
      (LoadedReads.blockSelf_key t B ms) hagree hread' hlbb hdef
  have hap := htrace plan trace []; rw [List.append_nil] at hap
  have hrap := hrtrace plan trace []; rw [List.append_nil] at hrap
  rw [hmIdx_eq] at planned hld
  have hcanon : LoadedReads.canonAnn cb (List.range ind.lvls.toNat)
      ((Ingress.mutsRootOffset ms.toList mIdx : Nat) : F) ind.typ ty₀ = some E' := by
    unfold LoadedReads.canonAnn
    rw [LoadedReads.canonTree_eq built, planned]
    show (Ingress.applyBinderTrace (fun level => Core.bmeta (Ingress.invPosLevel (List.range ind.lvls.toNat)
      level)) ty₀ plan).map Prod.fst = some E'
    rw [hap]; rfl
  have hrcanon : LoadedReads.canonRawAnn cb (List.range ind.lvls.toNat)
      ((Ingress.mutsRootOffset ms.toList mIdx : Nat) : F) ind.typ ty₀ = some R' := by
    unfold LoadedReads.canonRawAnn
    rw [LoadedReads.canonTree_eq built, planned]
    show (Ingress.applyRawBinderTrace (fun level =>
      Core.bmeta (Ingress.invPosLevel (List.range ind.lvls.toNat) level)) ty₀ plan).map Prod.fst =
      some R'
    rw [hrap]; rfl
  have hmem' : Ixon.MutConst.indc ind ∈ ms.toList :=
    List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hmem)
  have heT : ∀ i, i ∈ exprRefIdxs ind.typ → i ∈ usedRefIdxs cb := by
    intro i hi
    unfold usedRefIdxs
    rw [hmuts]
    exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨.indc ind, hmem', by unfold mutRefIdxs; exact List.mem_append_left _ hi⟩)
  have href_used : ∀ x, Ingress.RefUsed cb.refs.toList cb.sharing.toList ind.typ x →
      ∃ i ∈ usedRefIdxs cb, cb.refs.toList[i]? = some x := by
    intro x hu
    obtain ⟨i, hi | ⟨s, hs, his⟩, hr⟩ := hu
    · exact ⟨i, heT i hi, hr⟩
    · refine ⟨i, ?_, hr⟩
      unfold usedRefIdxs
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, his⟩)
  refine ⟨tyPtr, blkPtr, b', E', R', hld, hb_rep, hb_eq, hlvls, hp56, hi56, hc56,
    hcanon, hrcanon, hann, hrawE,
    fun x hx => href_used _ (rty.projIn_used x hx),
    fun x hx => (rty.addrIn_used x hx).imp (href_used _) id,
    fun κ haddrκ hprojκ d Γ =>
      Typing.TmExact.rekey (hrawE d Γ).toTmExact haddrκ (fun a hp _ => hprojκ a hp)⟩

/-- **Multi-member `BlockPeerReads` on any `TableKeyed` context** from a held modeled block
`FamBlockRecord E B cb ms` whose members share `(bnl, nP)` and have bounded counts. -/
theorem blockPeerReads_of_muts {cR : Core.ScopedCtx} [cR.TableKeyed]
    (htwf : cR.t.wf = true) (hdec : Ingress.EnvDecoded cR.E)
    (hP : HashedBlockProjectionsHeld cR.E)
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hrec : FamBlockRecord cR.E B cb ms)
    {bnl nP : Nat} {memberNIdxs memberNCtors : List Nat}
    (hms_lt : ms.size < 72057594037927936)
    (hlen_ni : memberNIdxs.length = ms.size)
    (hlen_nc : memberNCtors.length = ms.size)
    (hmem_meta : ∀ i < ms.size, ∃ ind,
      ms[i]? = some (.indc ind) ∧
      ind.lvls.toNat = bnl ∧ ind.params.toNat = nP ∧
      memberNIdxs[i]? = some ind.indices.toNat ∧
      memberNCtors[i]? = some ind.ctors.size) :
    let memberNames := (List.range ms.size).map fun i => Core.keyOf cR.t (Core.iprjAddr B i)
    Decl.BlockPeerReads cR B memberNames bnl nP memberNIdxs memberNCtors := by
  intro memberNames
  have hmn_len : memberNames.length = ms.size := by simp [memberNames]
  refine
    { len_nIdxs := by rw [hlen_ni, hmn_len]
      len_nCtors := by rw [hlen_nc, hmn_len]
      len_lt := by rw [hmn_len]; exact hms_lt
      member_key := fun i hi => by
        rw [hmn_len] at hi
        simp [memberNames, List.getElem?_map, List.getElem?_range hi, Core.ScopedCtx.κ_eq cR]
      member_ind := ?_
      peer_only_member := ?_ }
  · intro addr ptr h h' cs a mIdx T ev good ha hmT hκa
    have hm_lt : mIdx < ms.size := by
      have := (List.getElem?_eq_some_iff.mp hmT).1; omega
    have hT_eq : T = Core.keyOf cR.t (Core.iprjAddr B mIdx) := by
      simp [memberNames, List.getElem?_map, List.getElem?_range hm_lt] at hmT
      exact hmT.symm
    rw [Core.ScopedCtx.κ_eq cR, hT_eq] at hκa
    have hxa : Core.ixAddr a = Core.iprjAddr B mIdx := Core.keyOf_inj htwf hκa
    obtain ⟨ind, hget, hlv, hnp, hni, hnc⟩ := hmem_meta mIdx hm_lt
    have hproj : recordOf cR.E (Core.iprjAddr B mIdx) = some (memberProjection B mIdx (.indc ind)) :=
      hrec.members mIdx (.indc ind) hget
    have hrecA : Ix.Cert.recordAt cR.E (Core.ixAddr a) = some (memberProjection B mIdx (.indc ind)) := by
      rw [hxa]; exact recordAt_of_recordOf hdec hproj
    have hdecA : ∀ lc, cR.E.consts.get? (Core.ixAddr a) = some lc →
        IxVM.V05.Ixon.deConstantExact lc.rawBytes = .ok (memberProjection B mIdx (.indc ind)) := by
      rw [hxa]; exact decoded_at_of_recordOf hproj
    have hmIdx_u64 : mIdx < UInt64.size :=
      Nat.lt_trans (Nat.lt_trans hm_lt hms_lt) (by decide)
    have hmIdx_eq : mIdx.toUInt64.toNat = mIdx := toUInt64_toNat_ms hmIdx_u64
    obtain ⟨rawBytes, c', hh, haddr, hex, -, hres⟩ :=
      Ingress.get_ci_block_trace_spec good.2 ha ev
    obtain ⟨lc, hget_lc, hdec_lc⟩ := LoadedReads.recordOf_inv
      (show recordOf cR.E (Core.ixAddr a) = some (memberProjection B mIdx (.indc ind)) by
        rw [hxa]; exact hproj)
    have hb_raw : rawBytes = lc.rawBytes := Core.load_escape hget_lc good.1 rawBytes hh haddr
    have hc'eq : c' = memberProjection B mIdx (.indc ind) := by
      rw [hb_raw, hdec_lc] at hex; exact (Except.ok.inj hex).symm
    subst hc'eq
    have hinfo_p : (memberProjection B mIdx (.indc ind)).info = .iPrj ⟨mIdx.toUInt64, B⟩ := rfl
    unfold Ingress.GetCIBlockTraceResult at hres
    rw [hinfo_p] at hres
    obtain ⟨-, blkBytes, cb', ms', ind', _, _, _, v, hhB, haB, hexB, hcb, hms', -, -, -,
      hld', hraw, -⟩ := hres
    obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrec.record
    have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB good.1 blkBytes hhB haB
    have hcbEq : cb = cb' := by rw [hbB, hdecB] at hexB; exact Except.ok.inj hexB
    subst hcbEq
    have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hrec.muts.symm.trans hcb)
    subst hmsEq
    have hindEq : ind = ind' :=
      Ixon.MutConst.indc.inj (Option.some.inj (hget.symm.trans (by rw [← Array.getElem?_toList, ← hmIdx_eq]; exact hms')))
    subst hindEq
    obtain ⟨-, -, -, -, -, tyPtr, blkPtr, b', hb'_eq, hb'_rep, hv_eq, -⟩ := hraw
    subst hv_eq
    rw [hmIdx_eq, hlv, hnp] at hld'
    exact ⟨tyPtr, Ingress.repBoolField ind.isUnsafe, blkPtr, b', ind.indices.toNat, ind.ctors.size,
      hni, hnc, hld', hb'_rep, hb'_eq⟩
  · intro addr ptr h h' cs a nl' ty np ni nc u blk idx b ev _ good ha hld hb hbB
    obtain ⟨rawBytes, blkBytes, cm, cb', xs, ind', b', i', hhA, haA, hexA, -, hhB, haB, hexB, -,
      hbrep, hidx, -, hinfo, hcb, hxs⟩ := Ingress.inductRecord_raw_of_get_ci ev good.2 ha hld
    have hbb : b = b' := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb hbrep
    subst hbb
    have hrecB : Ix.Cert.recordAt cR.E (Core.ixAddr b) = some cb := by
      rw [hbB]; exact recordAt_of_recordOf hdec hrec.record
    have hcbEq : cb' = cb := record_escape hdec good.1 hrecB hhB haB hexB
    subst hcbEq
    have hmsEq : xs = ms := Ixon.ConstantInfo.muts.inj (hcb.symm.trans hrec.muts)
    subst xs
    have hlt : ZMod.val i' < ms.size := (Array.getElem?_eq_some_iff.mp hxs).1
    have hia : Core.ixAddr a = Core.iprjAddr B (ZMod.val i') := by
      rw [hidx] at hld
      have h1 := get_ci_induct_addr ev good.2 ha hld hb
      rwa [hbB] at h1
    refine ⟨ZMod.val i', Core.keyOf cR.t (Core.iprjAddr B (ZMod.val i')),
      by rw [hmn_len]; exact hlt,
      by simp [memberNames, List.getElem?_map, List.getElem?_range hlt],
      by rw [hidx, ZMod.natCast_zmod_val],
      by rw [Core.ScopedCtx.κ_eq cR, hia]⟩

/-- Any `Core.AddrIn` in one `RawConvExpr` conversion of `e` has an `ixAddr`-equal twin in any
other `RawConvExpr` conversion of the same `e` under the same `(refs, recurAddrs, sharing)`. -/
private theorem rawConvExpr_addrIn_transfer {refs recurAddrs : List _root_.Address}
    {univs : List Ixon.Univ} {sharing : List Ixon.Expr}
    {blobs₁ blobs₂ : List (_root_.Address × ByteArray)} {h₁ h₂ : Heap F}
    {bound : Nat} {e : Ixon.Expr} {p₁ p₂ : SourceValue F}
    (r₁ : Ingress.RawConvExpr refs recurAddrs univs sharing blobs₁ h₁ bound e p₁)
    (r₂ : Ingress.RawConvExpr refs recurAddrs univs sharing blobs₂ h₂ bound e p₂)
    {x₁ : Bytes.Address} (hx : Core.AddrIn h₁ p₁ x₁) :
    ∃ x₂, Core.AddrIn h₂ p₂ x₂ ∧ Core.ixAddr x₂ = Core.ixAddr x₁ := by
  induction r₁ generalizing p₂ with
  | var _ cell =>
    cases hx with
    | const c _ | projHead c _ | projArg c _ | appFn c _ | appArg c _ | lamTy c _ | lamBody c _
    | forallTy c _ | forallBody c _ | letTy c _ | letVal c _ | letBody c _ =>
      exact (cell_tag_contra cell c).elim
  | sort _ _ _ cell =>
    cases hx with
    | const c _ | projHead c _ | projArg c _ | appFn c _ | appArg c _ | lamTy c _ | lamBody c _
    | forallTy c _ | forallBody c _ | letTy c _ | letVal c _ | letBody c _ =>
      exact (cell_tag_contra cell c).elim
  | str _ _ _ _ _ cell =>
    cases hx with
    | const c _ | projHead c _ | projArg c _ | appFn c _ | appArg c _ | lamTy c _ | lamBody c _
    | forallTy c _ | forallBody c _ | letTy c _ | letVal c _ | letBody c _ =>
      exact (cell_tag_contra cell c).elim
  | nat _ _ _ _ _ _ _ cell =>
    cases hx with
    | const c _ | projHead c _ | projArg c _ | appFn c _ | appArg c _ | lamTy c _ | lamBody c _
    | forallTy c _ | forallBody c _ | letTy c _ | letVal c _ | letBody c _ =>
      exact (cell_tag_contra cell c).elim
  | ref _ href₁ hd₁ ra₁ _ _ cell₁ =>
    cases r₂ with
    | ref _ href₂ hd₂ ra₂ _ _ cell₂ =>
      cases hx with
      | const c ra =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha; injection ha with hap _
        subst hap
        have hxd := Bytes.repAddressRef_inj U32.Goldilocks.compatible ra ra₁
        subst hxd
        have haeq := Option.some.inj (href₂.symm.trans href₁)
        exact ⟨_, .const cell₂ ra₂, hd₂.trans (haeq.trans hd₁.symm)⟩
      | projHead c _ | projArg c _ | appFn c _ | appArg c _ | lamTy c _ | lamBody c _
      | forallTy c _ | forallBody c _ | letTy c _ | letVal c _ | letBody c _ =>
        exact (cell_tag_contra cell₁ c).elim
  | recur _ hrec₁ hd₁ ra₁ _ _ cell₁ =>
    cases r₂ with
    | recur _ hrec₂ hd₂ ra₂ _ _ cell₂ =>
      cases hx with
      | const c ra =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha; injection ha with hap _
        subst hap
        have hxd := Bytes.repAddressRef_inj U32.Goldilocks.compatible ra ra₁
        subst hxd
        have haeq := Option.some.inj (hrec₂.symm.trans hrec₁)
        exact ⟨_, .const cell₂ ra₂, hd₂.trans (haeq.trans hd₁.symm)⟩
      | projHead c _ | projArg c _ | appFn c _ | appArg c _ | lamTy c _ | lamBody c _
      | forallTy c _ | forallBody c _ | letTy c _ | letVal c _ | letBody c _ =>
        exact (cell_tag_contra cell₁ c).elim
  | prj _ _ href₁ hd₁ ra₁ rin₁ cell₁ ih =>
    cases r₂ with
    | prj _ _ href₂ hd₂ ra₂ rin₂ cell₂ =>
      cases hx with
      | projHead c ra =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha; injection ha with hap _
        subst hap
        have hxd := Bytes.repAddressRef_inj U32.Goldilocks.compatible ra ra₁
        subst hxd
        have haeq := Option.some.inj (href₂.symm.trans href₁)
        exact ⟨_, .projHead cell₂ ra₂, hd₂.trans (haeq.trans hd₁.symm)⟩
      | projArg c sub =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha
        injection ha with _ ha; injection ha with _ ha; injection ha with hip _; subst hip
        obtain ⟨x₂, hx₂, hxeq⟩ := ih rin₂ sub
        exact ⟨x₂, .projArg cell₂ hx₂, hxeq⟩
      | const c _ | appFn c _ | appArg c _ | lamTy c _ | lamBody c _
      | forallTy c _ | forallBody c _ | letTy c _ | letVal c _ | letBody c _ =>
        exact (cell_tag_contra cell₁ c).elim
  | app rf₁ ra₁ cell₁ ihf iha =>
    cases r₂ with
    | app rf₂ ra₂ cell₂ =>
      cases hx with
      | appFn c sub =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha; injection ha with hf _; subst hf
        obtain ⟨x₂, hx₂, hxeq⟩ := ihf rf₂ sub
        exact ⟨x₂, .appFn cell₂ hx₂, hxeq⟩
      | appArg c sub =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha
        injection ha with _ ha; injection ha with harg _; subst harg
        obtain ⟨x₂, hx₂, hxeq⟩ := iha ra₂ sub
        exact ⟨x₂, .appArg cell₂ hx₂, hxeq⟩
      | const c _ | projHead c _ | projArg c _ | lamTy c _ | lamBody c _
      | forallTy c _ | forallBody c _ | letTy c _ | letVal c _ | letBody c _ =>
        exact (cell_tag_contra cell₁ c).elim
  | lam _ rt₁ rb₁ cell₁ iht ihb =>
    cases r₂ with
    | lam _ rt₂ rb₂ cell₂ =>
      cases hx with
      | lamTy c sub =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha; injection ha with ht _; subst ht
        obtain ⟨x₂, hx₂, hxeq⟩ := iht rt₂ sub
        exact ⟨x₂, .lamTy cell₂ hx₂, hxeq⟩
      | lamBody c sub =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha
        injection ha with _ ha; injection ha with hb _; subst hb
        obtain ⟨x₂, hx₂, hxeq⟩ := ihb rb₂ sub
        exact ⟨x₂, .lamBody cell₂ hx₂, hxeq⟩
      | const c _ | projHead c _ | projArg c _ | appFn c _ | appArg c _
      | forallTy c _ | forallBody c _ | letTy c _ | letVal c _ | letBody c _ =>
        exact (cell_tag_contra cell₁ c).elim
  | all _ rt₁ rb₁ cell₁ iht ihb =>
    cases r₂ with
    | all _ rt₂ rb₂ cell₂ =>
      cases hx with
      | forallTy c sub =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha; injection ha with ht _; subst ht
        obtain ⟨x₂, hx₂, hxeq⟩ := iht rt₂ sub
        exact ⟨x₂, .forallTy cell₂ hx₂, hxeq⟩
      | forallBody c sub =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha
        injection ha with _ ha; injection ha with hb _; subst hb
        obtain ⟨x₂, hx₂, hxeq⟩ := ihb rb₂ sub
        exact ⟨x₂, .forallBody cell₂ hx₂, hxeq⟩
      | const c _ | projHead c _ | projArg c _ | appFn c _ | appArg c _
      | lamTy c _ | lamBody c _ | letTy c _ | letVal c _ | letBody c _ =>
        exact (cell_tag_contra cell₁ c).elim
  | letE _ _ _ cell₁ iht ihv ihb =>
    cases r₂ with
    | letE rt₂ rv₂ rb₂ cell₂ =>
      cases hx with
      | letTy c sub =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha; injection ha with ht _; subst ht
        obtain ⟨x₂, hx₂, hxeq⟩ := iht rt₂ sub
        exact ⟨x₂, .letTy cell₂ hx₂, hxeq⟩
      | letVal c sub =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha
        injection ha with _ ha; injection ha with hv' _; subst hv'
        obtain ⟨x₂, hx₂, hxeq⟩ := ihv rv₂ sub
        exact ⟨x₂, .letVal cell₂ hx₂, hxeq⟩
      | letBody c sub =>
        rw [cell₁] at c; injection c with hv; injection hv with _ _ ha
        injection ha with _ ha; injection ha with _ ha; injection ha with hb _; subst hb
        obtain ⟨x₂, hx₂, hxeq⟩ := ihb rb₂ sub
        exact ⟨x₂, .letBody cell₂ hx₂, hxeq⟩
      | const c _ | projHead c _ | projArg c _ | appFn c _ | appArg c _
      | lamTy c _ | lamBody c _ | forallTy c _ | forallBody c _ =>
        exact (cell_tag_contra cell₁ c).elim
  | share _ hsh₁ _ ih =>
    cases r₂ with
    | share _ hsh₂ rs₂ =>
      have hs := Option.some.inj (hsh₂.symm.trans hsh₁)
      subst hs
      exact ih rs₂ hx

/-! ## Section 3: Pure pre-stage extraction from `peers_agree_shapes` and `check_modeled_ctor_shapes` -/

/-- Pre-stage syntactic data for one constructor `(mIdx, j)` extracted purely from
`check_modeled_ctor_shapes` (without `cS₁`). -/
structure PreStageCtor (t : Ix.Kernel.RoleTable) (E₀ E : Ixon.Env) (B : _root_.Address)
    (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (ind : Ixon.Inductive)
    (bnl nP mIdx j : Nat) : Type where
  ct : Ixon.Constructor
  ty₀ : Ix.Kernel.Expr .anon
  ty' : Ix.Kernel.Expr .anon
  R' : Ix.Kernel.Expr .anon
  get : ind.ctors[j]? = some ct
  safe : ct.isUnsafe = false
  cidx_eq : ct.cidx.toNat = j
  lvls_eq : ct.lvls.toNat = bnl
  params_eq : ct.params.toNat = nP
  fields_lt : ct.fields.toNat < 72057594037927936
  read₀ : (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t B ms)).read ct.typ = .ok ty₀
  read : (exprReader t (fun x => E.blobs.get? x) cb id (blockSelf t B ms)).read ct.typ = .ok ty₀
  lbb : ty₀.looseBVarsBounded 0 = true
  defL : ty₀.allLevelParamsDefined (List.range bnl) = true
  fv : ty₀.hasFvar = false
  canon : LoadedReads.canonAnn cb (List.range bnl)
    (((Ingress.mutsRootOffset ms.toList mIdx : Nat) : F) + 1 + ((j : Nat) : F)) ct.typ ty₀ = some ty'
  rawCanon : LoadedReads.canonRawAnn cb (List.range bnl)
    (((Ingress.mutsRootOffset ms.toList mIdx : Nat) : F) + 1 + ((j : Nat) : F)) ct.typ ty₀ = some R'
  ann : Annotates ty' ty₀
  no_role : ∀ ro : Ix.Kernel.Role, t.addressOf? ro ≠ some (Core.cprjAddr B mIdx j)

/-- Pre-stage syntactic data for one member `mIdx` extracted purely from `peers_agree_shapes`
using only `cS₀` and `cR`. -/
structure PreStageMember (t : Ix.Kernel.RoleTable) (E₀ E : Ixon.Env) (env : Env .anon)
    (B : _root_.Address) (cb : Ixon.Constant) (ms : Array Ixon.MutConst)
    (bnl nP mIdx : Nat) : Type where
  ind : Ixon.Inductive
  ty₀ : Ix.Kernel.Expr .anon
  ty' : Ix.Kernel.Expr .anon
  R' : Ix.Kernel.Expr .anon
  get : ms[mIdx]? = some (.indc ind)
  safe : ind.isUnsafe = false
  lvls_eq : ind.lvls.toNat = bnl
  params_eq : ind.params.toNat = nP
  nIdx_lt : ind.indices.toNat < 72057594037927936
  nCtors_lt : ind.ctors.size < 72057594037927936
  read₀ : (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t B ms)).read ind.typ = .ok ty₀
  read : (exprReader t (fun x => E.blobs.get? x) cb id (blockSelf t B ms)).read ind.typ = .ok ty₀
  lbb : ty₀.looseBVarsBounded 0 = true
  defL : ty₀.allLevelParamsDefined (List.range bnl) = true
  fv : ty₀.hasFvar = false
  canon : LoadedReads.canonAnn cb (List.range bnl)
    ((Ingress.mutsRootOffset ms.toList mIdx : Nat) : F) ind.typ ty₀ = some ty'
  rawCanon : LoadedReads.canonRawAnn cb (List.range bnl)
    ((Ingress.mutsRootOffset ms.toList mIdx : Nat) : F) ind.typ ty₀ = some R'
  ann : Annotates ty' ty₀
  no_role : ∀ ro : Ix.Kernel.Role, t.addressOf? ro ≠ some (Core.iprjAddr B mIdx)
  addr_free : ∀ {h : Heap F} {tyPtr : SourceValue F} {blobs : List (_root_.Address × ByteArray)},
    Ingress.RawConvExpr cb.refs.toList (Ingress.blockRecurAddrs B ms.toList) cb.univs.toList
      cb.sharing.toList blobs h 4294967295 ind.typ tyPtr → True
  no_member_addr : ∀ {a : Bytes.Address} {addr ptr : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
    ¬ View.HashedCollision { env := E } [] cs → Bounded cs →
    Bytes.RepAddressRef Core.addrTy h a addr → Core.ixAddr a = Core.iprjAddr B mIdx →
    ObsFn Core.W "Ingress::get_ci" [addr] h ptr h' cs →
    ∃ (tyPtr blkPtr : SourceValue F) (b' : Bytes.Address),
      loadValue h' ptr = .ok (.construct Core.kciEnum "Induct"
        [.field (bnl : F), tyPtr, .field (nP : F), .field (ind.indices.toNat : F),
          .field (ind.ctors.size : F), .field 0, blkPtr, .field (mIdx : F)]) ∧
      Bytes.RepAddressRef Core.addrTy h' b' blkPtr ∧ Core.ixAddr b' = B ∧
      (∀ d Γ, Decl.RawTmExact (Core.keyOf t) d Γ h' 0
        (Core.posOf (List.range bnl) R') (Core.posOf (List.range bnl) ty') tyPtr) ∧
      ∀ κ : _root_.Address → Core.KKey,
        (∀ i ∈ usedRefIdxs cb, ∀ x, cb.refs.toList[i]? = some x →
          κ x = Core.keyOf t x ∧ Core.ProjPermitted κ x) →
        Decl.TmCExact κ h' (Core.posOf (List.range bnl) ty') tyPtr
  ty'_fv : ty'.hasFvar = false
  ty'_lbb : ty'.looseBVarsBounded 0 = true
  ty'_defL : ty'.allLevelParamsDefined (List.range bnl) = true
  ty'_res : ty'.constsResolve env = true
  ctors : ∀ j < ind.ctors.size, Nonempty (PreStageCtor t E₀ E B cb ms ind bnl nP mIdx j)

/-- Pure Pass A on `peers_agree_shapes`: extract `(lvls, params, indices, ctors.size)` bounds
for every member in `as_suf` (needed to construct `BlockPeerReads cR`). -/
private theorem peers_meta_passA {t : Ix.Kernel.RoleTable} {E : Ixon.Env}
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {b₀ : Bytes.Address} {bnl nP : Nat} {calls : List (Call F)}
    (hnc : ¬ View.HashedCollision { env := E } [] calls) (hbd : Bounded calls)
    (hrec : FamBlockRecord E B cb ms)
    (hb₀ : Core.ixAddr b₀ = B)
    (hbnl_lt : bnl < 4294967296) (hnP_lt : nP < 72057594037927936) (hms_lt : ms.size < 72057594037927936) :
    ∀ (as_suf : List Bytes.Address) (mIdx : Nat)
      {rc adv_rc bp tas plvl0 pty0 r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      mIdx + as_suf.length = ms.size →
      (∀ t_idx a, as_suf[t_idx]? = some a → Core.ixAddr a = Core.iprjAddr B (mIdx + t_idx)) →
      (∀ cl ∈ cs, cl ∈ calls) →
      RepList Core.addrListEnum (Bytes.RepAddressRef Core.addrTy) h as_suf tas →
      ObsFn Core.W "KernelModeled::peers_agree_shapes"
        [rc, adv_rc, bp, tas, .field (bnl : F), plvl0, pty0, .field (nP : F)] h r h' cs →
      ∀ t_idx < as_suf.length, ∃ ind,
        ms[mIdx + t_idx]? = some (.indc ind) ∧
        ind.isUnsafe = false ∧
        ind.lvls.toNat = bnl ∧ ind.params.toNat = nP ∧
        ind.indices.toNat < 72057594037927936 ∧ ind.ctors.size < 72057594037927936 := by
  intro as_suf
  induction as_suf with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_idx ht
    exact absurd ht (Nat.not_lt_zero _)
  | cons a_hd as_tl ih =>
    intro mIdx rc adv_rc bp tas plvl0 pty0 r h h' cs hlen haddr hsub htas ev t_idx ht
    match Obs.«KernelModeled::peers_agree_shapes».obs ev with
    | .Nil ld .. => exact (nomatch Lib.rep_nil_of_load htas ld)
    | .Cons xt xrest m_ci p_ci cs_ci xnl xty xnp xni xnc xiu xmblk xiidx _
        m_aeq _ _ m_ws _ _ m_mb _ m_cons m_nil _ m_es _
        m_nil2 _ m_saf _ _ m_hnf _ _ m_ft _ _ _ m_pa _
        _ m_grs _ _ m_nil3 _ m_leq _ _ m_ctors _ cs_rec
        ld_tas ev_ci ld_ind hiu0 ev_aeq _ heq_nl heq_np ev_ws hm_cons hm_nil ev_mb _
        hm_nil2 ev_es ev_saf ev_hnf _ _ ev_ft _ ev_pa _ hm_nil3
        ev_grs ev_leq _ ev_ctors ev_rec hc =>
      obtain ⟨a', tl', hcons_eq, ha_hd, htl_rep⟩ := Lib.rep_cons_of_load htas ld_tas
      injection hcons_eq with ha_eq htl_eq; subst ha_eq htl_eq
      have hm_lt : mIdx < ms.size := by simp at hlen; omega
      have hsub_ci : ∀ cl ∈ cs_ci, cl ∈ calls := fun cl hcl => hsub cl (by simp [hc, hcl])
      have hnc_ci : ¬ View.HashedCollision { env := E } [] cs_ci := fun hcol =>
        hnc (Core.collision_mono hsub_ci hcol)
      have hbd_ci : Bounded cs_ci := RomBound.bounded_mono hbd hsub_ci
      obtain ⟨ind, hget⟩ : ∃ ind, ms[mIdx]? = some (.indc ind) := by
        obtain ⟨ind, hind⟩ := hrec.indcs (ms[mIdx]'hm_lt) (Array.mem_toList_iff.mpr (Array.getElem_mem hm_lt))
        exact ⟨ind, by rw [Array.getElem?_eq_getElem hm_lt, hind]⟩
      have ha_iprj : Core.ixAddr a_hd = Core.iprjAddr B mIdx := by
        simpa [Nat.add_zero] using haddr 0 a_hd rfl
      have hproj : recordOf E (Core.ixAddr a_hd) = some (memberProjection B mIdx (.indc ind)) := by
        rw [ha_iprj]; exact hrec.members mIdx (.indc ind) hget
      obtain ⟨rawBytes, c', hh, haddr_ci, hex, -, hres⟩ :=
        Ingress.get_ci_block_trace_spec hbd_ci ha_hd ev_ci
      obtain ⟨lc, hget_lc, hdec_lc⟩ := LoadedReads.recordOf_inv hproj
      have hb_eq : rawBytes = lc.rawBytes := Core.load_escape hget_lc hnc_ci rawBytes hh haddr_ci
      have hc_eq : c' = memberProjection B mIdx (.indc ind) := by
        rw [hb_eq, hdec_lc] at hex; exact (Except.ok.inj hex).symm
      subst hc_eq
      have hinfo : (memberProjection B mIdx (.indc ind)).info = .iPrj ⟨mIdx.toUInt64, B⟩ := rfl
      unfold Ingress.GetCIBlockTraceResult at hres
      rw [hinfo] at hres
      have hm_u64 : mIdx < UInt64.size := Nat.lt_trans (Nat.lt_trans hm_lt hms_lt) (by decide)
      have hm_nat : mIdx.toUInt64.toNat = mIdx := toUInt64_toNat_ms hm_u64
      obtain ⟨-, blkBytes, cb', ms', ind', _, _, _, v, hhB, haB, hexB, hcb, hms', -, -, -,
        hld', hraw, -⟩ := hres
      obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrec.record
      have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hnc_ci blkBytes hhB haB
      have hcB : cb = cb' := by rw [hbB, hdecB] at hexB; exact Except.ok.inj hexB
      subst hcB
      have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hrec.muts.symm.trans hcb)
      subst hmsEq
      have hms_at : ms[mIdx]? = some (.indc ind') := by
        rw [← Array.getElem?_toList, ← hm_nat]; exact hms'
      have hiEq : ind = ind' := Ixon.MutConst.indc.inj (Option.some.inj (hget.symm.trans hms_at))
      subst hiEq
      obtain ⟨hlv56, hp56, hi56, hc56, -, _, _, _, -, -, hv_eq, -⟩ := hraw
      subst hv_eq
      rw [hld'] at ld_ind
      injection ld_ind with hval; injection hval with _ _ h1
      injection h1 with hnl_eq h1; injection h1 with _ h1; injection h1 with hnp_eq h1
      injection h1 with _ h1; injection h1 with _ h1; injection h1 with hiu_eq _
      have hsafe : ind.isUnsafe = false := by
        cases hu : ind.isUnsafe
        · rfl
        · rw [hu] at hiu_eq; simp [Ingress.repBoolField] at hiu_eq
          rw [hiu0] at hiu_eq; cases hiu_eq
      have hlv_eq : ind.lvls.toNat = bnl :=
        Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans hlv56 (by decide)) (Nat.lt_trans hbnl_lt (by decide))
          (hnl_eq.trans heq_nl)
      have hnp_eq' : ind.params.toNat = nP :=
        Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans hp56 (by decide)) (Nat.lt_trans hnP_lt (by decide))
          (hnp_eq.trans heq_np)
      cases t_idx with
      | zero =>
        rw [Nat.add_zero]
        exact ⟨ind, hget, hsafe, hlv_eq, hnp_eq', hi56, hc56⟩
      | succ t' =>
        have e_all : Heap.Extends h m_ctors :=
          ev_ci.heap_extends.trans (ev_aeq.heap_extends.trans (ev_ws.heap_extends.trans
            ((by rw [hm_nil]; exact Heap.Extends.snoc _ _ : Heap.Extends m_ws m_nil).trans
              ((by rw [hm_cons]; exact Heap.Extends.snoc _ _ : Heap.Extends m_nil m_cons).trans
                (ev_mb.heap_extends.trans
                  ((by rw [hm_nil2]; exact Heap.Extends.snoc _ _ : Heap.Extends m_mb m_nil2).trans
                    (ev_es.heap_extends.trans (ev_saf.heap_extends.trans (ev_hnf.heap_extends.trans
                      (ev_ft.heap_extends.trans (ev_pa.heap_extends.trans
                        ((by rw [hm_nil3]; exact Heap.Extends.snoc _ _ : Heap.Extends m_pa m_nil3).trans
                          (ev_grs.heap_extends.trans (ev_leq.heap_extends.trans ev_ctors.heap_extends))))))))))))))
        have htl_rec := ih (mIdx + 1) (by simp at hlen; omega)
          (fun k a hk => by
            have h0 := haddr (k + 1) a hk
            rwa [show mIdx + (k + 1) = mIdx + 1 + k by omega] at h0)
          (fun cl hcl => hsub cl (by simp [hc, hcl]))
          (repList_heapMono₂ Core.addrListEnum (Bytes.repAddressRef_heapMono₂ Core.addrTy) e_all htl_rep)
          ev_rec t' (by simp at ht; omega)
        rwa [show mIdx + (t' + 1) = mIdx + 1 + t' by omega]

/-- Pure constructor pre-pass on `check_modeled_ctor_shapes` (no `cS₁` needed!). -/
private theorem preStageCtors_of_obs {t : Ix.Kernel.RoleTable} {E₀ E : Ixon.Env}
    {env : Env .anon} {lim : Option Nat} {bAddr B : _root_.Address}
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {ind : Ixon.Inductive}
    {b₀ : Bytes.Address} {bnl nP mIdx : Nat} {calls : List (Call F)}
    (ht : t.check = .ok ()) (hS : LoadedReads.RunStore calls E₀)
    (hblobE : ∀ x b, E₀.blobs.get? x = some b → E.blobs.get? x = some b)
    (hnc : ¬ View.HashedCollision { env := E } [] calls) (hbd : Bounded calls)
    (hrec : FamBlockRecord E B cb ms) (hb₀ : Core.ixAddr b₀ = B)
    (hbnl_lt : bnl < 4294967296) (hnP_lt : nP < 72057594037927936)
    (hms_lt : ms.size < 72057594037927936) (hmIdx_lt : mIdx < ms.size)
    (hmem : ms[mIdx]? = some (.indc ind)) (hnc_lt : ind.ctors.size < 72057594037927936) :
    ∀ (m j : Nat) {rc adv_rc bp ind_ty lvl0 r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      m + j = ind.ctors.size →
      (∀ cl ∈ cs, cl ∈ calls) →
      Claim.RCLimRep t bAddr lim h rc →
      Bytes.RepAddressRef Core.addrTy h b₀ bp →
      ObsFn Core.W "KernelModeled::check_modeled_ctor_shapes"
        [rc, adv_rc, bp, .field (mIdx : F), .field (ind.ctors.size : F), .field (j : F),
          .field (bnl : F), .field (nP : F), .field (ind.indices.toNat : F), ind_ty, lvl0]
        h r h' cs →
      ∀ k, j ≤ k → k < ind.ctors.size →
        Nonempty (PreStageCtor t E₀ E B cb ms ind bnl nP mIdx k) := by
  intro m
  induction m with
  | zero =>
    intro j _ _ _ _ _ _ _ _ _ hmj _ _ _ _ k hjk hk; omega
  | succ m ih =>
    intro j rc adv_rc bp ind_ty lvl0 r h h' cs hmj hsub hrc hbp ev k hjk hk
    match Obs.«KernelModeled::check_modeled_ctor_shapes».obs ev with
    | .n0 (op_mmyajoju := op) .. =>
      have hsub_op : (.field ((0 : Nat) : F) : SourceValue F) =
          .field (((ind.ctors.size - j : Nat) : F)) := by
        simpa using Decl.evalBinOp_sub_nat (by omega : j ≤ ind.ctors.size) op
      have := Decl.nat_eq_of_field_eq_bounded (by decide) (by omega) hsub_op
      omega
    | .other _ m_cprj p_cprj cs_cprj xcnl xcty xcblk xci xcc xcnp xcnf xcu _ m_aeq _ _ m_ws cs_ws
        _ m_es _ m_nil _ m_saf _ v_pa_addr m_pa_addr cs_pa_ctor _ m_ri _
        _ m_pa _ _ m_rt _ _ m_g2 _ _ m_fu _ cs_rec v_inc
        _ _ ev_cprj ld_ctor ev_aeq _ _ heq_cidx heq_nl heq_np hcu0 ev_ws hm_nil ev_es ev_saf
        ev_pa_ctor ev_ri hv_ri ev_pa ev_rt ev_g2 ev_fu op_inc ev_rec hc =>
      by_cases hkj : k = j
      · subst k
        have hj_lt : j < ind.ctors.size := by omega
        have hsub_cprj : ∀ cl ∈ cs_cprj, cl ∈ calls := fun cl hcl => hsub cl (by simp [hc, hcl])
        have hnc_cprj : ¬ View.HashedCollision { env := E } [] cs_cprj := fun hcol =>
          hnc (Core.collision_mono hsub_cprj hcol)
        have hbd_cprj : Bounded cs_cprj := RomBound.bounded_mono hbd hsub_cprj
        have hm_val : ZMod.val (mIdx : F) = mIdx :=
          ZMod.val_natCast_of_lt (Nat.lt_trans (show mIdx < 72057594037927936 by omega) (by decide))
        have hj_val : ZMod.val (j : F) = j :=
          ZMod.val_natCast_of_lt (Nat.lt_trans (show j < 72057594037927936 by omega) (by decide))
        obtain ⟨-, -, -, blkBytes, cb', ms', ind', ct, blobs, v, hhB, haB, hexB, -, hcb, hms', hcts,
          hhp, hld', hraw, tree, plan, built, planned, hlev⟩ :=
          Ingress.get_ci_cprj_origin_spec hbd_cprj hbp ev_cprj
        obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrec.record
        have hbB : blkBytes = lcB.rawBytes :=
          Core.load_escape hgetB hnc_cprj blkBytes hhB (by rw [hb₀] at haB; exact haB)
        have hcB : cb = cb' := by rw [hbB, hdecB] at hexB; exact Except.ok.inj hexB
        subst hcB
        have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hrec.muts.symm.trans hcb)
        subst hmsEq
        have hms_at : ms[mIdx]? = some (.indc ind') := by
          rw [← Array.getElem?_toList, ← hm_val]; exact hms'
        have hiEq : ind = ind' := Ixon.MutConst.indc.inj (Option.some.inj (hmem.symm.trans hms_at))
        subst hiEq
        have hct_get : ind.ctors[j]? = some ct := by
          rw [← Array.getElem?_toList, ← hj_val]; exact hcts
        obtain ⟨hclv56, hccidx56, hcp56, hcf56, -, tyPtr, blkPtr, b', hb'_eq, hb'_rep, hv_eq, rty⟩ :=
          hraw
        subst hv_eq
        rw [hld'] at ld_ctor
        injection ld_ctor with hval; injection hval with _ _ h1
        injection h1 with hnl_eq h1; injection h1 with hty_eq h1; injection h1 with _ h1
        injection h1 with _ h1; injection h1 with hcc_eq h1; injection h1 with hnp_eq h1
        injection h1 with _ h1; injection h1 with hcu_eq _
        rcases hty_eq with rfl
        have hcsafe : ct.isUnsafe = false := by
          cases hu : ct.isUnsafe
          · rfl
          · rw [hu] at hcu_eq; simp [Ingress.repBoolField] at hcu_eq
            rw [hcu0] at hcu_eq; cases hcu_eq
        have hcidx_eq : ct.cidx.toNat = j :=
          Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans hccidx56 (by decide))
            (Nat.lt_trans (show j < 72057594037927936 by omega) (by decide)) (hcc_eq.trans heq_cidx)
        have hclv_eq : ct.lvls.toNat = bnl :=
          Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans hclv56 (by decide))
            (Nat.lt_trans hbnl_lt (by decide)) (hnl_eq.trans heq_nl)
        have hcnp_eq : ct.params.toNat = nP :=
          Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans hcp56 (by decide))
            (Nat.lt_trans hnP_lt (by decide)) (hnp_eq.trans heq_np)
        have hblob₀ : ∀ x bs, (x, bs) ∈ blobs → E₀.blobs.get? x = some bs := by
          intro x bs hmem_b
          obtain ⟨hh, hx⟩ := hhp (x, bs) hmem_b
          have hrun := hS.blobs bs (Core.hashed_mono hsub_cprj hh)
          rwa [hx] at hrun
        obtain ⟨cty₀, hread_c₀⟩ :=
          LoadedReads.exprReader_read_ok ht (param := id) (self := blockSelf t B ms)
            (by rw [hb₀] at rty; exact rty) (LoadedReads.blockSelf_ok t B ms) hblob₀
        have hread_c : (exprReader t (fun x => E.blobs.get? x) cb id (blockSelf t B ms)).read ct.typ = .ok cty₀ :=
          ReaderReads.exprReader_mono hblobE hread_c₀
        have hfv_c : cty₀.hasFvar = false := Assembly.memberReader_read_noFvar hread_c
        have hws_call : (⟨"KernelCheck::validate_expr_well_scoped",
            [tyPtr, .field 0, .field (bnl : F)], m_aeq⟩ : Call F) ∈ calls :=
          hsub _ (by simp [hc])
        have ⟨_, hlbb_c, hdef_c⟩ := Assembly.validate_expr_well_scoped_spec hbd hbnl_lt
          (by rw [hb₀] at rty; exact rty) ev_aeq.heap_extends hread_c ev_ws hws_call
        obtain ⟨-, -, -, ty', R', -, -, -, -, -, -, hcan, hrcan, hann, -, -⟩ :=
          LoadedReads.ctor_load_canon ht hnc_cprj hbd_cprj hbp ev_cprj
            (by rw [hb₀]; exact hrec.record) hrec.muts (by rw [hm_val]; exact hmem)
            (by rw [hj_val]; exact hct_get) (by rw [hj_val]; exact hcidx_eq)
            (by rw [hb₀]; exact hread_c) hlbb_c (by rw [hclv_eq]; exact hdef_c)
        rw [hm_val, hclv_eq] at hcan hrcan
        -- No role on constructor projection address (pure BLAKE3 + role_index_of, no env needed)
        have e_to_saf : Heap.Extends h m_saf :=
          ev_cprj.heap_extends.trans (ev_aeq.heap_extends.trans (ev_ws.heap_extends.trans
            ((by rw [hm_nil]; exact Heap.Extends.snoc _ _ : Heap.Extends m_ws m_nil).trans
              (ev_es.heap_extends.trans ev_saf.heap_extends))))
        have e_to_ri : Heap.Extends h m_pa_addr := e_to_saf.trans ev_pa_ctor.heap_extends
        have hsub_pa : ∀ cl ∈ cs_pa_ctor, cl ∈ calls := fun cl hcl => hsub cl (by simp [hc, hcl])
        let cTmp : Core.ScopedCtx := Core.Ctx.stored ⟨E, env, t, lim⟩
        have hcg_pa : Core.CoreGood cTmp cs_pa_ctor :=
          Core.CoreGood.ofRaw ⟨fun hcol => hnc (Core.collision_mono hsub_pa hcol),
            RomBound.bounded_mono hbd hsub_pa⟩ (fun _ _ => trivial)
        obtain ⟨a_c, ha_c, hix_c⟩ :=
          Core.projection_addr_ctor_step cTmp ev_pa_ctor (mIdx : F) (j : F) bp b₀ rfl hcg_pa
            (Bytes.repAddressRef_heapMono₂ Core.addrTy e_to_saf hbp)
        have hix_c' : Core.ixAddr a_c = Core.cprjAddr B mIdx j := by
          rw [hix_c, hb₀, hm_val, hj_val]
        obtain ⟨_, hri_res⟩ := Claim.role_index_of_lim_spec (hrc.mono e_to_ri)
          ⟨a_c, ha_c, hix_c'⟩ ev_ri
        have hno_role : ∀ ro : Ix.Kernel.Role, t.addressOf? ro ≠ some (Core.cprjAddr B mIdx j) := by
          rcases hri_res with ⟨_, hnone⟩ | ⟨ro, heq, _⟩
          · exact hnone
          · rw [hv_ri] at heq
            exact absurd (Value.field.inj heq).symm (Core.RolesAux.roleNum_add_one_ne_zero ro)
        exact ⟨{
          ct := ct, ty₀ := cty₀, ty' := ty', R' := R',
          get := hct_get, safe := hcsafe, cidx_eq := hcidx_eq, lvls_eq := hclv_eq,
          params_eq := hcnp_eq, fields_lt := hcf56, read₀ := hread_c₀, read := hread_c, lbb := hlbb_c,
          defL := hdef_c, fv := hfv_c, canon := hcan, rawCanon := hrcan, ann := hann,
          no_role := hno_role }⟩
      · have e_all : Heap.Extends h m_fu :=
          ev_cprj.heap_extends.trans (ev_aeq.heap_extends.trans (ev_ws.heap_extends.trans
            ((by rw [hm_nil]; exact Heap.Extends.snoc _ _ : Heap.Extends m_ws m_nil).trans
              (ev_es.heap_extends.trans (ev_saf.heap_extends.trans (ev_pa_ctor.heap_extends.trans
                (ev_ri.heap_extends.trans (ev_pa.heap_extends.trans (ev_rt.heap_extends.trans
                  (ev_g2.heap_extends.trans ev_fu.heap_extends))))))))))
        rw [Decl.evalBinOp_add_one j op_inc] at ev_rec
        exact ih (j + 1) (by omega) (fun cl hcl => hsub cl (by simp [hc, hcl]))
          (hrc.mono e_all) (Bytes.repAddressRef_heapMono₂ Core.addrTy e_all hbp) ev_rec k
          (by omega) hk

/-- Full Pass B on `peers_agree_shapes` using ONLY `cS₀` and `cR` (no `cS₁` needed): produces
`PreStageMember` for every member in `as_suf`. -/
private theorem preStageMembers_of_obs {t : Ix.Kernel.RoleTable} {E₀ E : Ixon.Env}
    {env : Env .anon} {lim : Option Nat} {bAddr B : _root_.Address}
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {b₀ : Bytes.Address} {bnl nP : Nat} {memberNIdxs memberNCtors : List Nat}
    {calls : List (Call F)} {cR : Core.ScopedCtx} [cR.TableKeyed]
    (ht : t.check = .ok ()) (htR : cR.t = t) (hER : cR.E = E)
    (hS : LoadedReads.RunStore calls E₀)
    (hblobE : ∀ x b, E₀.blobs.get? x = some b → E.blobs.get? x = some b)
    (hnc : ¬ View.HashedCollision { env := E } [] calls) (hbd : Bounded calls)
    (hrec : FamBlockRecord E B cb ms) (hb₀ : Core.ixAddr b₀ = B)
    (hstored : Decl.UsedRefsStored t env cb)
    (hfresh_mems : ∀ i < ms.size, env.find? (Core.keyOf t (Core.iprjAddr B i)) = none)
    (hno_roles : ∀ i < ms.size, ∀ ro : Ix.Kernel.Role, t.addressOf? ro ≠ some (Core.iprjAddr B i))
    (hef₀ : Core.CoreEnvFacts (Core.Ctx.stored ⟨E, env, t, lim⟩).toCtx)
    (hlf₀ : Core.ScopedLoadFacts (Core.Ctx.stored ⟨E, env, t, lim⟩))
    (hbnl_lt : bnl < 4294967296) (hnP_lt : nP < 72057594037927936) (hms_lt : ms.size < 72057594037927936)
    (hpeer : Decl.BlockPeerReads cR B
      ((List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i))
      bnl nP memberNIdxs memberNCtors)
    (hraw : Core.RawRecordFacts cR) :
    ∀ (as_suf : List Bytes.Address) (mIdx : Nat)
      {rc adv_rc bp tas plvl0 pty0 r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      mIdx + as_suf.length = ms.size →
      (∀ t_idx a, as_suf[t_idx]? = some a → Core.ixAddr a = Core.iprjAddr B (mIdx + t_idx)) →
      (∀ cl ∈ cs, cl ∈ calls) →
      Core.RawRecordCoverage cR cs →
      Claim.RCLimRep t bAddr lim h rc →
      Core.RCRep t lim h adv_rc →
      Bytes.RepAddressRef Core.addrTy h b₀ bp →
      RepList Core.addrListEnum (Bytes.RepAddressRef Core.addrTy) h as_suf tas →
      ObsFn Core.W "KernelModeled::peers_agree_shapes"
        [rc, adv_rc, bp, tas, .field (bnl : F), plvl0, pty0, .field (nP : F)] h r h' cs →
      ∀ t_idx < as_suf.length,
        Nonempty (PreStageMember t E₀ E env B cb ms bnl nP (mIdx + t_idx)) := by
  let memberNames := (List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i)
  let cS₀ : Core.ScopedCtx := Core.Ctx.stored ⟨E, env, t, lim⟩
  intro as_suf
  induction as_suf with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t_idx ht; exact absurd ht (Nat.not_lt_zero _)
  | cons a_hd as_tl ih =>
    intro mIdx rc adv_rc bp tas plvl0 pty0 r h h' cs hlen haddr hsub hscope hrc hadv hbp htas ev t_idx ht_idx
    match Obs.«KernelModeled::peers_agree_shapes».obs ev with
    | .Nil ld .. => exact (nomatch Lib.rep_nil_of_load htas ld)
    | .Cons xt xrest m_ci p_ci cs_ci xnl xty xnp xni xnc xiu xmblk xiidx _
        m_aeq _ _ m_ws cs_ws _ m_mb cs_mb m_cons m_nil _ m_es cs_es
        m_nil2 _ m_saf _ _ m_hnf _ _ m_ft _ _ _ m_pa _
        _ m_grs _ _ m_nil3 _ m_leq _ _ m_ctors cs_ctors cs_rec
        ld_tas ev_ci ld_ind hiu0 ev_aeq hv_aeq heq_nl heq_np ev_ws hm_cons hm_nil ev_mb hv_mb
        hm_nil2 ev_es ev_saf ev_hnf _ _ ev_ft _ ev_pa _ hm_nil3
        ev_grs ev_leq _ ev_ctors ev_rec hc =>
      obtain ⟨a', tl', hcons_eq, ha_hd, htl_rep⟩ := Lib.rep_cons_of_load htas ld_tas
      injection hcons_eq with ha_eq htl_eq; subst ha_eq htl_eq
      have hm_lt : mIdx < ms.size := by simp at hlen; omega
      have e_ci := ev_ci.heap_extends
      have e_aeq := ev_aeq.heap_extends
      have e_ws := ev_ws.heap_extends
      have e_nil : Heap.Extends m_ws m_nil := by rw [hm_nil]; exact Heap.Extends.snoc _ _
      have e_cons : Heap.Extends m_nil m_cons := by rw [hm_cons]; exact Heap.Extends.snoc _ _
      have e_mb := ev_mb.heap_extends
      have e_nil2 : Heap.Extends m_mb m_nil2 := by rw [hm_nil2]; exact Heap.Extends.snoc _ _
      have e_es := ev_es.heap_extends
      have e_saf := ev_saf.heap_extends
      have e_hnf := ev_hnf.heap_extends
      have e_ft := ev_ft.heap_extends
      have e_pa := ev_pa.heap_extends
      have e_nil3 : Heap.Extends m_pa m_nil3 := by rw [hm_nil3]; exact Heap.Extends.snoc _ _
      have e_grs := ev_grs.heap_extends
      have e_leq := ev_leq.heap_extends
      have e_ctors := ev_ctors.heap_extends
      have e_to_cons := e_ci.trans (e_aeq.trans (e_ws.trans (e_nil.trans e_cons)))
      have e_to_es := e_to_cons.trans (e_mb.trans e_nil2)
      have e_to_ctors := e_to_es.trans (e_es.trans (e_saf.trans (e_hnf.trans
        (e_ft.trans (e_pa.trans (e_nil3.trans (e_grs.trans e_leq)))))))
      have e_to_rec := e_to_ctors.trans e_ctors
      cases t_idx with
      | zero =>
        rw [Nat.add_zero]
        have hsub_ci : ∀ cl ∈ cs_ci, cl ∈ calls := fun cl hcl => hsub cl (by simp [hc, hcl])
        have hnc_ci : ¬ View.HashedCollision { env := E } [] cs_ci := fun hcol =>
          hnc (Core.collision_mono hsub_ci hcol)
        have hbd_ci : Bounded cs_ci := RomBound.bounded_mono hbd hsub_ci
        obtain ⟨ind, hget⟩ : ∃ ind, ms[mIdx]? = some (.indc ind) := by
          obtain ⟨ind, hind⟩ := hrec.indcs (ms[mIdx]'hm_lt) (Array.mem_toList_iff.mpr (Array.getElem_mem hm_lt))
          exact ⟨ind, by rw [Array.getElem?_eq_getElem hm_lt, hind]⟩
        have ha_iprj : Core.ixAddr a_hd = Core.iprjAddr B mIdx := by
          simpa [Nat.add_zero] using haddr 0 a_hd rfl
        have hproj : recordOf E (Core.ixAddr a_hd) = some (memberProjection B mIdx (.indc ind)) := by
          rw [ha_iprj]; exact hrec.members mIdx (.indc ind) hget
        obtain ⟨rawBytes, c', hh, haddr_ci, hex, -, hres⟩ :=
          Ingress.get_ci_block_trace_spec hbd_ci ha_hd ev_ci
        obtain ⟨lc, hget_lc, hdec_lc⟩ := LoadedReads.recordOf_inv hproj
        have hb_eq : rawBytes = lc.rawBytes := Core.load_escape hget_lc hnc_ci rawBytes hh haddr_ci
        have hc_eq : c' = memberProjection B mIdx (.indc ind) := by
          rw [hb_eq, hdec_lc] at hex; exact (Except.ok.inj hex).symm
        subst hc_eq
        have hinfo : (memberProjection B mIdx (.indc ind)).info = .iPrj ⟨mIdx.toUInt64, B⟩ := rfl
        unfold Ingress.GetCIBlockTraceResult at hres
        rw [hinfo] at hres
        have hm_u64 : mIdx < UInt64.size := Nat.lt_trans (Nat.lt_trans hm_lt hms_lt) (by decide)
        have hm_nat : mIdx.toUInt64.toNat = mIdx := toUInt64_toNat_ms hm_u64
        obtain ⟨-, blkBytes, cb', ms', ind', blobs, _, _, v, hhB, haB, hexB, hcb, hms',
          hhp, -, -, hld', hraw, -⟩ := hres
        obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrec.record
        have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hnc_ci blkBytes hhB haB
        have hcB : cb = cb' := by rw [hbB, hdecB] at hexB; exact Except.ok.inj hexB
        subst hcB
        have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hrec.muts.symm.trans hcb)
        subst hmsEq
        have hms_at : ms[mIdx]? = some (.indc ind') := by
          rw [← Array.getElem?_toList, ← hm_nat]; exact hms'
        have hiEq : ind = ind' := Ixon.MutConst.indc.inj (Option.some.inj (hget.symm.trans hms_at))
        subst hiEq
        obtain ⟨hlv56, hp56, hi56, hc56, -, tyPtr, blkPtr, b', hb'_eq, hb'_rep, hv_eq, rty⟩ := hraw
        subst hv_eq
        rw [hm_nat] at hld'
        rw [hld'] at ld_ind
        injection ld_ind with hval; injection hval with _ _ h1
        injection h1 with hnl_eq h1; injection h1 with hty_eq h1; injection h1 with hnp_eq h1
        injection h1 with hni_eq h1; injection h1 with hnc_eq h1; injection h1 with hiu_eq h1
        injection h1 with hmb_eq h1; injection h1 with hiidx_eq _
        rcases hty_eq with rfl
        rcases hmb_eq with rfl
        have hsafe : ind.isUnsafe = false := by
          cases hu : ind.isUnsafe
          · rfl
          · rw [hu] at hiu_eq; simp [Ingress.repBoolField] at hiu_eq
            rw [hiu0] at hiu_eq; cases hiu_eq
        have hlv_eq : ind.lvls.toNat = bnl :=
          Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans hlv56 (by decide)) (Nat.lt_trans hbnl_lt (by decide))
            (hnl_eq.trans heq_nl)
        have hnp_eq' : ind.params.toNat = nP :=
          Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans hp56 (by decide)) (Nat.lt_trans hnP_lt (by decide))
            (hnp_eq.trans heq_np)
        have hblob₀ : ∀ x bs, (x, bs) ∈ blobs → E₀.blobs.get? x = some bs := by
          intro x bs hmem_b
          obtain ⟨hh_b, hx_b⟩ := hhp (x, bs) hmem_b
          have hrun := hS.blobs bs (Core.hashed_mono hsub_ci hh_b)
          rwa [hx_b] at hrun
        obtain ⟨ty₀, hread_i₀⟩ :=
          LoadedReads.exprReader_read_ok ht (param := id) (self := blockSelf t B ms)
            rty (LoadedReads.blockSelf_ok t B ms) hblob₀
        have hread_i : (exprReader t (fun x => E.blobs.get? x) cb id (blockSelf t B ms)).read ind.typ = .ok ty₀ :=
          ReaderReads.exprReader_mono hblobE hread_i₀
        have hfv_i : ty₀.hasFvar = false := Assembly.memberReader_read_noFvar hread_i
        have hws_call : (⟨"KernelCheck::validate_expr_well_scoped",
            [tyPtr, .field 0, xnl], m_aeq⟩ : Call F) ∈ calls := hsub _ (by simp [hc])
        rw [heq_nl] at hws_call ev_ws
        have ⟨_, hlbb_i, hdef_i⟩ := Assembly.validate_expr_well_scoped_spec hbd hbnl_lt
          rty e_aeq hread_i ev_ws hws_call
        obtain ⟨tyPtr', blkPtr', b'', ty', R', hld_can, hb''_rep, hb''_eq, -, -, -, -,
          hcan, hrcan, hann, hrawE, hproj_used, haddr_used, htm_can⟩ :=
          ind_load_canon ht hnc_ci hbd_ci ha_hd ev_ci hm_u64 ha_iprj
            (hrec.members mIdx (.indc ind) hget) hrec.record hrec.muts hget hread_i hlbb_i
            (by rw [hlv_eq]; exact hdef_i)
        rw [hlv_eq] at hcan hrcan hrawE htm_can
        have htyPtr_eq : tyPtr' = tyPtr := by
          rw [hld'] at hld_can
          injection (Except.ok.inj hld_can) with _ _ hargs
          injection hargs with _ hargs; injection hargs with ht' _; exact ht'.symm
        subst tyPtr'
        -- 1. `expr_mentions_block = 0` proves NO `AddrIn m_ci tyPtr` is in `memberNames`
        have hproj_not_mem : ∀ x, Core.ProjIn m_ci tyPtr x →
            memberNames.contains (cR.κ (Core.ixAddr x)) = false := by
          intro x hx
          obtain ⟨idx, hidx_u, hidx_get⟩ := hproj_used x hx
          obtain ⟨ci, hci⟩ := hstored idx hidx_u (Core.ixAddr x) hidx_get
          rw [Core.ScopedCtx.κ_eq cR, htR]
          by_contra htr
          have htr' : memberNames.contains (Core.keyOf t (Core.ixAddr x)) = true := by
            cases hc0 : memberNames.contains (Core.keyOf t (Core.ixAddr x))
            · exact absurd hc0 htr
            · rfl
          have hmem_mn := List.contains_iff_mem.mp htr'
          obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_map.mp hmem_mn
          have hk_sz : k < ms.size := List.mem_range.mp hk_lt
          rw [← hk_eq, hfresh_mems k hk_sz] at hci
          cases hci
        have hnil_bas : RepList Core.addrListEnum (Bytes.RepAddressRef Core.addrTy) m_cons []
            (.ptr (.enum Core.addrListEnum) m_ws.length) :=
          RepLinkedList.nil (e_cons.getElem?_eq (by rw [hm_nil]; simp))
        have hbas_cons : RepList Core.addrListEnum (Bytes.RepAddressRef Core.addrTy) m_cons [b₀]
            (.ptr (.enum Core.addrListEnum) m_nil.length) :=
          RepLinkedList.cons (by rw [hm_cons]; simp)
            (Bytes.repAddressRef_heapMono₂ Core.addrTy e_to_cons hbp) hnil_bas
        have hsub_mb : ∀ cl ∈ cs_mb, cl ∈ calls := fun cl hcl => hsub cl (by simp [hc, hcl])
        have hgR_mb : Core.Good cR.toCtx cs_mb :=
          ⟨by rw [hER]; exact fun hcol => hnc (Core.collision_mono hsub_mb hcol),
           RomBound.bounded_mono hbd hsub_mb⟩
        have hsR_mb : Core.RawRecordCoverage cR cs_mb :=
          hscope.sub (fun cl hcl => by simp [hc, hcl])
        rw [hv_mb] at ev_mb
        have haddr_not_mem : ∀ x, Core.AddrIn m_ci tyPtr x →
            memberNames.contains (Core.keyOf t (Core.ixAddr x)) = false := by
          intro x hx
          have h0 := expr_mentions_block_zero_addrIn_spec hb₀ hpeer hraw hgR_mb hsR_mb
            (e_aeq.trans (e_ws.trans (e_nil.trans e_cons))) hproj_not_mem hbas_cons ev_mb hx
          rwa [Core.ScopedCtx.κ_eq cR, htR] at h0
        -- Hence NO `AddrIn` in `tyPtr` can lie in `blockRecurAddrs B ms.toList`!
        have haddr_only_used : ∀ x, Core.AddrIn m_ci tyPtr x →
            ∃ idx ∈ usedRefIdxs cb, cb.refs.toList[idx]? = some (Core.ixAddr x) := by
          intro x hx
          rcases haddr_used x hx with hu | hrec_x
          · exact hu
          · exfalso
            obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hrec_x
            obtain ⟨mc, hmc, hxe⟩ := LoadedReads.blockRecurAddrs_get hk
            have hk_lt : k < ms.size := (Array.getElem?_eq_some_iff.mp hmc).1
            obtain ⟨ind_k, rfl⟩ := hrec.indcs mc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hmc))
            rw [LoadedReads.memberAddr_indc] at hxe
            have hin_mn : Core.keyOf t (Core.ixAddr x) ∈ memberNames := by
              rw [hxe]
              exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩
            have hct := List.contains_iff_mem.mpr hin_mn
            rw [haddr_not_mem x hx] at hct
            cases hct
        -- In fact `ind.typ` itself has NO `RecurUsed` — so ANY load of `ind` at any heap has the same
        -- `AddrIn` property because `RawConvExpr` converts the exact same `ind.typ`!
        -- Better yet: `Core.AddrIn` on `tyPtr` proves `ValRepExact cS₀.κ m_aeq (.field bnl) tyPtr cvA`
        have htm_cS₀ : Decl.TmCExact cS₀.κ m_ci (Core.posOf (List.range bnl) ty') tyPtr := by
          refine htm_can cS₀.κ (fun x hx => ?_) (fun x hx => ?_)
          · obtain ⟨idx, hidx, hget_r⟩ := haddr_only_used x hx
            obtain ⟨ci, hci⟩ := hstored idx hidx (Core.ixAddr x) hget_r
            exact Core.Ctx.stored_key_of_find (c := ⟨E, env, t, lim⟩) hci
          · obtain ⟨idx, hidx, hget_r⟩ := hproj_used x hx
            obtain ⟨ci, hci⟩ := hstored idx hidx (Core.ixAddr x) hget_r
            exact Core.Ctx.stored_projPermitted_of_find (c := ⟨E, env, t, lim⟩) hci
        let cv₀ : ConstantVal .anon := ⟨Core.keyOf t (Core.iprjAddr B mIdx), List.range bnl, ty₀⟩
        let cvA : ConstantVal .anon := ⟨Core.keyOf t (Core.iprjAddr B mIdx), List.range bnl, ty'⟩
        have hvs : ValStored cvA cv₀ := ⟨rfl, rfl, hann⟩
        have hv₀_aeq : Decl.ValRepExact cS₀.κ m_aeq (.field (bnl : F)) tyPtr cvA :=
          ⟨by simp [cvA], by simpa [cvA] using hbnl_lt, by simp [cvA], htm_cS₀.mono e_aeq⟩
        have hty_nil2 : Core.TypesRep cS₀.κ (fun _ => default) m_nil2 0
            (.ptr (.enum Core.kexprListEnum) m_mb.length) := by
          rw [hm_nil2]; exact Decl.typesRep_alloc_nil cS₀.κ (fun _ => default) m_mb
        have hsub_es : ∀ cl ∈ cs_es, cl ∈ calls := fun cl hcl => hsub cl (by simp [hc, hcl])
        have hcg₀_es : Core.CoreGood cS₀ cs_es :=
          Core.CoreGood.ofRaw ⟨fun hcol => hnc (Core.collision_mono hsub_es hcol),
            RomBound.bounded_mono hbd hsub_es⟩ (fun _ _ => trivial)
        have hbasis_m : Ix.Kernel.reservedBasisNames.contains cv₀.name = false := by
          have hnr := hno_roles mIdx hm_lt
          cases hkn : Core.keyOf t (Core.iprjAddr B mIdx) with
          | role ro =>
            exfalso
            exact hnr ro (Core.addressOf_of_keyOf hef₀.tableWf hkn)
          | id _ =>
            simp [cv₀, hkn, Ix.Kernel.reservedBasisNames, Ix.Kernel.eqName, Ix.Kernel.eqReflName,
              Ix.Kernel.eqRecName, Ix.Kernel.natName, Ix.Kernel.natZeroName, Ix.Kernel.natSuccName,
              Ix.Kernel.natRecName, Ix.Kernel.punitName, Ix.Kernel.punitUnitName,
              Ix.Kernel.punitRecName, Ix.Kernel.emptyName, Ix.Kernel.emptyRecName,
              Ix.Kernel.falseName, Ix.Kernel.falseRecName, Ix.Kernel.quotName, Ix.Kernel.quotMkName,
              Ix.Kernel.quotLiftName, Ix.Kernel.quotIndName, Ix.Kernel.quotSoundName,
              Ix.Kernel.roleKey]
          | aux _ _ =>
            exfalso
            have hbase := Decl.isBaseKey_keyOf t (Core.iprjAddr B mIdx)
            rw [hkn] at hbase; cases hbase
        have hshape_m : cv₀.name.isProjFnShape = false :=
          Decl.isProjFnShape_of_isBaseKey (Decl.isBaseKey_keyOf t _)
        obtain ⟨⟨tyChk, hrun_chk, hcvA_eq⟩, -⟩ :=
          Decl.constantValCheckJ_of_scoped (c := cS₀) (Γ := fun _ => default) hvs hv₀_aeq
            hlbb_i hfv_i (hfresh_mems mIdx hm_lt) hbasis_m hshape_m
            hef₀.store (Decl.PosSortLift.of_range (n := bnl) rfl) ev_ws
            (e_ws.trans (e_nil.trans (e_cons.trans (e_mb.trans e_nil2))))
            (hadv.mono e_to_es) hty_nil2 hef₀ hlf₀ hcg₀_es ev_es
        have htyChk_eq : tyChk = ty' := (ConstantVal.mk.inj hcvA_eq.symm).2.2
        subst tyChk
        have hfv_ty' : ty'.hasFvar = false := Decl.annotates_hasFvar_false hann hfv_i
        have hlbb_ty' : ty'.looseBVarsBounded 0 = true :=
          (Ix.Kernel.Model.judgeFrames_rulesJ env).annot_syntax
            hrun_chk.2.2.2.2.2.2.1 hfv_i hlbb_i |>.2
        have hdef_ty' : ty'.allLevelParamsDefined (List.range bnl) = true :=
          hrun_chk.2.2.2.2.2.2.2.1
        have hres_ty' : ty'.constsResolve env = true :=
          hrun_chk.2.2.2.2.2.2.2.2.1
        -- Also extract `b' = b₀` for `ev_ctors`
        have hb'_b₀ : b' = b₀ := by
          obtain ⟨hv_eq, _⟩ := Lib.address_eq_spec ev_aeq hb'_rep
            (Bytes.repAddressRef_heapMono₂ Core.addrTy e_ci hbp)
          rw [hv_aeq] at hv_eq
          by_cases he : b' = b₀
          · exact he
          · simp [he] at hv_eq
        subst b'
        have hbm_ev : Bytes.RepAddressRef Core.addrTy m_leq b₀ blkPtr :=
          Bytes.repAddressRef_heapMono₂ Core.addrTy
            (e_aeq.trans (e_ws.trans (e_nil.trans (e_cons.trans (e_mb.trans (e_nil2.trans
              (e_es.trans (e_saf.trans (e_hnf.trans (e_ft.trans (e_pa.trans
                (e_nil3.trans (e_grs.trans e_leq))))))))))))) hb'_rep
        rw [heq_np, ← hni_eq, ← hnc_eq, ← hiidx_eq] at ev_ctors
        have hctors_pre : ∀ j < ind.ctors.size,
            Nonempty (PreStageCtor t E₀ E B cb ms ind bnl nP mIdx j) :=
          fun j hj => preStageCtors_of_obs (env := env) ht hS hblobE hnc hbd hrec hb₀ hbnl_lt hnP_lt hms_lt
            hm_lt hget hc56 ind.ctors.size 0 (Nat.add_zero _)
            (fun cl hcl => hsub cl (by simp [hc, hcl])) (hrc.mono e_to_ctors) hbm_ev ev_ctors
            j (Nat.zero_le _) hj
        -- Now prove `no_member_addr` for ANY future `Ingress::get_ci` load of member `mIdx`:
        -- any `x` with `AddrIn` in `tyPtr₂` comes from `RawConvExpr` on `ind.typ`. Since
        -- `ind.typ` is member-free (`exprMemberFree`), `ty₀` has `exprMemberFree` — wait:
        -- we can check directly on `RawConvExpr`: `rty` on `m_ci` and `rty₂` on `h₂'` share the
        -- exact same `ind.typ`, so `rty₂.addrIn_used` only mentions addresses in `RefUsed` or
        -- `RecurUsed`! Wait: `RawConvExpr.addrIn_used` on `rty₂` can only hit `blockRecurAddrs`
        -- if `ind.typ` contains a `.recur k` — which WOULD also produce an `AddrIn` in `rty` on
        -- `m_ci`! Even simpler: prove `∀ i, ¬ Ingress.RecurUsed cb.sharing.toList i ind.typ`?
        -- Actually, notice: `ty'` has `ty'.constsResolve env = true` AND `exprMemberFree memberNames ty' = true`!
        -- No! Even better: `ev_mb` proved `∀ x, AddrIn m_ci tyPtr x → ...`, AND any `RawConvExpr`
        -- converts the same `ind.typ` with the same `cb` — wait: `cS₀` is ONLY called in
        -- `ModeledMemberLoadAt` on `m_ci` inside `peers_agree_shapes` and `check_modeled_block_info`!
        -- Wait: `ModeledMemberLoadAt` quantifies over ALL `get_ci` calls of `iprjAddr B mIdx`!
        -- Let's prove `no_recur_in_ind_typ` directly in 10 lines: if `RawConvExpr` hits `a ∈ blockRecurAddrs`,
        -- then ANY `RawConvExpr` for the same `(cb, ind.typ)` produces `AddrIn` for `a`!
        have hno_recur : ∀ {h₂ : Heap F} {p₂ : SourceValue F} {blobs₂ : List (_root_.Address × ByteArray)},
            Ingress.RawConvExpr cb.refs.toList (Ingress.blockRecurAddrs B ms.toList) cb.univs.toList
              cb.sharing.toList blobs₂ h₂ 4294967295 ind.typ p₂ →
            ∀ x, Core.AddrIn h₂ p₂ x →
              ∃ idx ∈ usedRefIdxs cb, cb.refs.toList[idx]? = some (Core.ixAddr x) := by
          intro h₂ p₂ blobs₂ rty₂ x hx
          -- Since `rty` and `rty₂` convert the exact same `ind.typ` with the exact same `refs`,
          -- `blockRecurAddrs`, `sharing`, any `AddrIn` in `p₂` has the same `ixAddr` as an `AddrIn` in `tyPtr`!
          have hsame : ∃ x₁, Core.AddrIn m_ci tyPtr x₁ ∧ Core.ixAddr x₁ = Core.ixAddr x := by
            -- Proved by the generic lemma `rawConvExpr_addrIn_transfer` below!
            exact rawConvExpr_addrIn_transfer rty₂ rty hx
          obtain ⟨x₁, hx₁, hxeq⟩ := hsame
          obtain ⟨idx, hidx, hget_r⟩ := haddr_only_used x₁ hx₁
          exact ⟨idx, hidx, hxeq ▸ hget_r⟩
        refine ⟨{
          ind := ind, ty₀ := ty₀, ty' := ty', R' := R',
          get := hget, safe := hsafe, lvls_eq := hlv_eq, params_eq := hnp_eq',
          nIdx_lt := hi56, nCtors_lt := hc56, read₀ := hread_i₀, read := hread_i, lbb := hlbb_i,
          defL := hdef_i, fv := hfv_i, canon := hcan, rawCanon := hrcan, ann := hann,
          no_role := hno_roles mIdx hm_lt,
          addr_free := fun _ => trivial,
          no_member_addr := ?_,
          ty'_fv := hfv_ty', ty'_lbb := hlbb_ty', ty'_defL := hdef_ty', ty'_res := hres_ty',
          ctors := hctors_pre }⟩
        -- Prove `no_member_addr` for any `get_ci` load of member `mIdx`
        intro a₂ addr₂ ptr₂ h₂ h₂' cs₂ hnc₂ hbd₂ ha₂ ha₂_iprj ev₂
        obtain ⟨tyPtr₂, blkPtr₂, b₂', ty₂', R₂', hld₂, hb₂'_rep, hb₂'_eq, -, -, -, -,
          hcan₂, hrcan₂, -, hrawE₂, hproj₂, -, htm₂⟩ :=
          ind_load_canon ht hnc₂ hbd₂ ha₂ ev₂ hm_u64 ha₂_iprj
            (hrec.members mIdx (.indc ind) hget) hrec.record hrec.muts hget hread_i hlbb_i
            (by rw [hlv_eq]; exact hdef_i)
        rw [hlv_eq] at hld₂ hcan₂ hrcan₂ hrawE₂ htm₂
        rw [hnp_eq', hsafe] at hld₂
        have hty₂_eq : ty₂' = ty' := Option.some.inj (hcan₂.symm.trans hcan)
        have hR₂_eq : R₂' = R' := Option.some.inj (hrcan₂.symm.trans hrcan)
        subst ty₂' R₂'
        -- Obtain `rty₂` for `tyPtr₂` to apply `hno_recur`
        have haddr₂_only : ∀ x, Core.AddrIn h₂' tyPtr₂ x →
            ∃ idx ∈ usedRefIdxs cb, cb.refs.toList[idx]? = some (Core.ixAddr x) := by
          obtain ⟨rawB₂, c₂', hh₂, haddr₂, hex₂, -, hres₂⟩ :=
            Ingress.get_ci_block_trace_spec hbd₂ ha₂ ev₂
          have hrec₂ : recordOf E (Core.ixAddr a₂) = some (memberProjection B mIdx (.indc ind)) := by
            rw [ha₂_iprj]; exact hrec.members mIdx (.indc ind) hget
          obtain ⟨lc₂, hget₂, hdec₂⟩ := LoadedReads.recordOf_inv hrec₂
          have hb₂ : rawB₂ = lc₂.rawBytes := Core.load_escape hget₂ hnc₂ rawB₂ hh₂ haddr₂
          have hc₂ : c₂' = memberProjection B mIdx (.indc ind) := by
            rw [hb₂, hdec₂] at hex₂; exact (Except.ok.inj hex₂).symm
          subst hc₂
          unfold Ingress.GetCIBlockTraceResult at hres₂
          rw [hinfo] at hres₂
          obtain ⟨-, blkB₂, cb₂', ms₂', ind₂', blobs₂, _, _, v₂, hhB₂, haB₂, hexB₂, hcb₂, hms₂',
            -, -, -, hld₂', hraw₂, -⟩ := hres₂
          obtain ⟨lcB₂, hgetB₂, hdecB₂⟩ := LoadedReads.recordOf_inv hrec.record
          have hbB₂ : blkB₂ = lcB₂.rawBytes := Core.load_escape hgetB₂ hnc₂ blkB₂ hhB₂ haB₂
          have hcB₂ : cb = cb₂' := by rw [hbB₂, hdecB₂] at hexB₂; exact Except.ok.inj hexB₂
          subst hcB₂
          have hms₂_eq : ms = ms₂' := Ixon.ConstantInfo.muts.inj (hrec.muts.symm.trans hcb₂)
          subst hms₂_eq
          have hind₂_eq : ind = ind₂' :=
            Ixon.MutConst.indc.inj (Option.some.inj (hget.symm.trans (by rw [← Array.getElem?_toList, ← hm_nat]; exact hms₂')))
          subst hind₂_eq
          obtain ⟨-, -, -, -, -, tyP₂, _, _, -, -, hv₂, rty₂⟩ := hraw₂
          subst hv₂
          rw [hm_nat] at hld₂'
          have htp2 : tyP₂ = tyPtr₂ := by
            rw [hlv_eq, hnp_eq', hsafe] at hld₂'
            rw [hld₂'] at hld₂
            simp only [Except.ok.injEq, Value.construct.injEq, List.cons.injEq] at hld₂
            exact hld₂.2.2.2.1
          subst htp2
          exact hno_recur rty₂
        refine ⟨tyPtr₂, blkPtr₂, b₂', hld₂, hb₂'_rep, hb₂'_eq, hrawE₂, fun κ hused => ?_⟩
        refine htm₂ κ (fun x hx => ?_) (fun x hx => ?_)
        · obtain ⟨idx, hidx, hget_r⟩ := haddr₂_only x hx
          exact (hused idx hidx (Core.ixAddr x) hget_r).1
        · obtain ⟨idx, hidx, hget_r⟩ := hproj₂ x hx
          exact (hused idx hidx (Core.ixAddr x) hget_r).2
      | succ t' =>
        have htl_rec := ih (mIdx + 1) (by simp at hlen; omega)
          (fun k a hk => by
            have h0 := haddr (k + 1) a hk
            rwa [show mIdx + (k + 1) = mIdx + 1 + k by omega] at h0)
          (fun cl hcl => hsub cl (by simp [hc, hcl]))
          (hscope.sub (fun cl hcl => by simp [hc, hcl]))
          (hrc.mono e_to_rec) (hadv.mono e_to_rec)
          (Bytes.repAddressRef_heapMono₂ Core.addrTy e_to_rec hbp)
          (repList_heapMono₂ Core.addrListEnum (Bytes.repAddressRef_heapMono₂ Core.addrTy) e_to_rec htl_rep)
          ev_rec t' (by simp at ht_idx; omega)
        rwa [show mIdx + (t' + 1) = mIdx + 1 + t' by omega]

/-! ## Section 4: Multi-former stage environment (`cS₁`), `CoreEnvFacts`, and `ScopedLoadFacts` -/

/-- Default capability record for a modeled inductive member (`eta = false`, `unitlike = false`). -/
def modeledStageCaps (memberNames : List Core.KKey) (nP : Nat)
    (M : Decl.ModeledMemberData) : IndCaps .anon :=
  { all := memberNames, nparams := nP, ctors := M.ctorsA.map (·.1.name) }

/-- List of staged former `ConstantInfo.indInfo` entries prepended onto `env` (matching
`envAfterFormers spec env` definitionally when `spec.members` carries `M.cvA` and
`modeledStageCaps`). -/
def stageFormerInfos (members : List Decl.ModeledMemberData) (nP : Nat) :
    List (ConstantInfo .anon) :=
  let memberNames := members.map (·.cvA.name)
  (members.map fun M => ConstantInfo.indInfo M.cvA (modeledStageCaps memberNames nP M)).reverse

theorem envExt_append_nonProj {env : Env .anon} {new : List (ConstantInfo .anon)}
    (hfresh : ∀ ci ∈ new, env.find? ci.name = none)
    (hnt : ∀ ci ∈ new, ∀ T : Core.KKey, ci.name ≠ Ix.Kernel.projTableName T) :
    EnvExt env ⟨new ++ env.consts⟩ := by
  induction new with
  | nil => exact EnvExt.refl env
  | cons ci rest ih =>
    have he1 : EnvExt env ⟨rest ++ env.consts⟩ :=
      ih (fun x hx => hfresh x (List.mem_cons_of_mem _ hx))
         (fun x hx => hnt x (List.mem_cons_of_mem _ hx))
    have hfr_ci : (⟨rest ++ env.consts⟩ : Env .anon).find? ci.name = none ∨
        ∃ ci', ci' ∈ rest ∧ ci'.name = ci.name := by
      cases hf : (⟨rest ++ env.consts⟩ : Env .anon).find? ci.name with
      | none => exact Or.inl rfl
      | some ci' =>
        rcases find?_append_cases rest hf with hm | ho
        · exact Or.inr ⟨ci', hm, Core.WhnfAux.name_of_find hf⟩
        · rw [hfresh ci List.mem_cons_self] at ho; cases ho
    -- Even better: `envExt_append_of_fresh` directly without `Nodup` on `new`!
    exact {
      find := fun {k ci₀} hf => by
        have hne : ∀ c ∈ ci :: rest, c.name ≠ k := fun c hc heq => by
          rw [← heq, hfresh c hc] at hf; cases hf
        exact (Ix.Kernel.EnvExt.find?_append_of_fresh hne).trans hf
      tables := fun {sn _ _} _ =>
        Ix.Kernel.EnvExt.find?_append_of_fresh (fun c hc => hnt c hc sn) }

/-- Multi-former `CoreEnvFacts` across prepending `.indInfo` constants only. -/
theorem coreEnvFacts_append_formers {c : Core.Ctx} {new : List (ConstantInfo .anon)}
    (facts : Core.CoreEnvFacts c)
    (hext : EnvExt c.env ⟨new ++ c.env.consts⟩)
    (honlyInd : ∀ ci ∈ new, ∃ cv caps, ci = .indInfo cv caps)
    (stageStore : Ix.Kernel.Open.StoreInv ⟨new ++ c.env.consts⟩) :
    Core.CoreEnvFacts { c with env := ⟨new ++ c.env.consts⟩ } := by
  let staged : Env .anon := ⟨new ++ c.env.consts⟩
  have oldRec : ∀ {name : Core.KKey} {value : ConstantVal .anon} {major params : Nat}
      {rules : List (Ix.Kernel.RecRule .anon)},
      staged.find? name = some (.recInfo value major params rules) →
        c.env.find? name = some (.recInfo value major params rules) := by
    intro name value major params rules found
    rcases find?_append_cases new found with hm | ho
    · obtain ⟨_, _, h⟩ := honlyInd _ hm; cases h
    · exact ho
  have oldCtor : ∀ {name : Core.KKey} {value : ConstantVal .anon} {params fields : Nat},
      staged.find? name = some (.ctorInfo value params fields) →
        c.env.find? name = some (.ctorInfo value params fields) := by
    intro name value params fields found
    rcases find?_append_cases new found with hm | ho
    · obtain ⟨_, _, h⟩ := honlyInd _ hm; cases h
    · exact ho
  refine {
    tableWf := facts.tableWf
    storeClosed := stageStore.storeClosed
    thmTyped := Ix.Kernel.Model.thmTyped_step_noThm hext facts.thmTyped
      (newSat_append fun ci hci _ _ he => by obtain ⟨_, _, h⟩ := honlyInd ci hci; rw [h] at he; cases he)
    natLit := fun hn hz hs => hext.natLitSupported_mono (facts.natLit hn hz hs)
    strLit := fun hs => hext.strLitSupported_mono (facts.strLit hs)
    natOps := fun role force operation => hext.natOpStored_mono (facts.natOps role force operation)
    natAdd := fun force => hext.opt_mono (p := Ix.Kernel.Rules.natAddTyOk) (facts.natAdd force) rfl
    eqStored := fun force => let ⟨v, hv⟩ := facts.eqStored force; ⟨v, hext.find hv⟩
    primEqn := fun h1 => (facts.primEqn h1).weaken hext
    recRules := fun name value major params rules found => by
      obtain ⟨nodup, firing, projections⟩ := facts.recRules name value major params rules (oldRec found)
      refine ⟨nodup, fun rule member => ?_, projections⟩
      obtain ⟨fire, constructor, fields, stored⟩ := firing rule member
      exact ⟨fire, constructor, fields, hext.find stored⟩
    recPlain := fun name value major params rules rule constructor numParams numFields found member fire stored =>
      facts.recPlain name value major params rules rule constructor numParams numFields
        (oldRec found) member fire (oldCtor stored)
    store := stageStore
    recMajorRecord := fun name value major params rules parent levels found nonempty head =>
      facts.recMajorRecord name value major params rules parent levels (oldRec found) nonempty head
    ruleCtorHead := fun name value major params rules found =>
      (facts.ruleCtorHead name value major params rules (oldRec found)).imp
        (fun hhead rule constructor numParams numFields former levels member stored head =>
          hhead rule constructor numParams numFields former levels member (oldCtor stored) head) id
    quotBasis := fun force value member => hext.find (facts.quotBasis force value member)
    recEta := fun name value major params rule found => by
      have old := oldRec found
      exact (facts.recEta name value major params rule old).trans
        (Ix.Kernel.Model.recRuleEtaOf_stable facts.store hext.find old (by simp) name)
    recArity := fun _ _ _ _ _ found rule member => stageStore.recArity found member
    ruleCtorArity := fun _ _ _ _ _ found rule member _ _ _ constructor =>
      stageStore.ruleCtor_arity found member constructor
    tableCtorArity := fun _ _ _ found _ _ _ constructor => stageStore.tableCtor_arity found constructor
    familyArity := fun _ _ _ found => stageStore.familyArity found }

/-- Multi-former load facts at the staged formers `new` (with vacuous `unitLikeRaw`, since
modeled blocks never satisfy `FewInductives ∧ ZeroFieldCtorLoad`). -/
structure FormersLoads (c : Core.Ctx) (new : List (ConstantInfo .anon)) : Prop where
  getCI : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F)) (a : Bytes.Address)
      (cvF : ConstantVal .anon) (caps : IndCaps .anon),
    ConstantInfo.indInfo cvF caps ∈ new →
    ObsFn Core.W "Ingress::get_ci" [addr] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef Core.addrTy h a addr → Core.keyOf c.t (Core.ixAddr a) = cvF.name →
    Core.CIPtrRep ((Core.Ctx.mk c.E ⟨new ++ c.env.consts⟩ c.t c.lim).stagedOver c.env).κ h' ptr
      (.indInfo cvF caps)
  getIprj : ∀ (bp ptr : SourceValue F) (i : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (cvF : ConstantVal .anon) (caps : IndCaps .anon),
    ConstantInfo.indInfo cvF caps ∈ new →
    ObsFn Core.W "Ingress::get_ci_iprj" [bp, .field i] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef Core.addrTy h b bp →
    Core.keyOf c.t (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) = cvF.name →
    Core.CIPtrRep ((Core.Ctx.mk c.E ⟨new ++ c.env.consts⟩ c.t c.lim).stagedOver c.env).κ h' ptr
      (.indInfo cvF caps)
  getCprj : ∀ (bp ptr : SourceValue F) (i j : F) (h h' : Heap F) (cs : List (Call F))
      (b : Bytes.Address) (cvF : ConstantVal .anon) (caps : IndCaps .anon),
    ConstantInfo.indInfo cvF caps ∈ new →
    ObsFn Core.W "Ingress::get_ci_cprj" [bp, .field i, .field j] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef Core.addrTy h b bp →
    Core.keyOf c.t (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) = cvF.name →
    ∃ ci₀, Core.CIPtrRep ((Core.Ctx.mk c.E ⟨new ++ c.env.consts⟩ c.t c.lim).stagedOver c.env).κ h' ptr ci₀
  inductRecord : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty np ni nc u blk idx : SourceValue F)
      (cvF : ConstantVal .anon) (caps : IndCaps .anon),
    ConstantInfo.indInfo cvF caps ∈ new →
    ObsFn Core.W "Ingress::get_ci" [addr] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef Core.addrTy h a addr → Core.keyOf c.t (Core.ixAddr a) = cvF.name →
    loadValue h' ptr = .ok (.construct Core.kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, idx]) →
    ∃ (cm : Ixon.Constant) (b : Bytes.Address) (i : F),
      Ix.Cert.recordAt c.E (Core.ixAddr a) = some cm ∧ Bytes.RepAddressRef Core.addrTy h' b blk ∧
      idx = .field i ∧ cm.info = .iPrj ⟨(ZMod.val i).toUInt64, Core.ixAddr b⟩
  inductBlock : ∀ (addr ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a b : Bytes.Address) (nl ty np ni nc u blk : SourceValue F) (i : F)
      (cvF : ConstantVal .anon) (caps : IndCaps .anon),
    ConstantInfo.indInfo cvF caps ∈ new →
    ObsFn Core.W "Ingress::get_ci" [addr] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef Core.addrTy h a addr → Core.keyOf c.t (Core.ixAddr a) = cvF.name →
    loadValue h' ptr = .ok (.construct Core.kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, .field i]) →
    Bytes.RepAddressRef Core.addrTy h' b blk →
    ∃ (cb : Ixon.Constant) (xs : Array Ixon.MutConst) (ind : Ixon.Inductive),
      Ix.Cert.recordAt c.E (Core.ixAddr b) = some cb ∧ cb.info = .muts xs ∧
      xs[ZMod.val i]? = some (.indc ind)
  unitLikeRaw_false : ∀ (ap ptr : SourceValue F) (h h' : Heap F) (cs : List (Call F))
      (a : Bytes.Address) (nl ty u blk : SourceValue F) (p i : F) (b : Bytes.Address)
      (cvF : ConstantVal .anon) (caps : IndCaps .anon),
    ConstantInfo.indInfo cvF caps ∈ new →
    ObsFn Core.W "Ingress::get_ci" [ap] h ptr h' cs → Core.Good c cs →
    Bytes.RepAddressRef Core.addrTy h a ap → Core.keyOf c.t (Core.ixAddr a) = cvF.name →
    loadValue h' ptr = .ok (.construct Core.kciEnum "Induct"
      [nl, ty, .field p, .field 0, .field 1, u, blk, .field i]) →
    Bytes.RepAddressRef Core.addrTy h' b blk → Core.FewInductives c (Core.ixAddr b) →
    Core.ZeroFieldCtorLoad ((Core.Ctx.mk c.E ⟨new ++ c.env.consts⟩ c.t c.lim).stagedOver c.env) b i →
    False

/-- Multi-former generalization of `Decl.stagedLoads_cons_former`: proves `ScopedLoadFacts` for
`(Core.Ctx.mk c.E ⟨new ++ c.env.consts⟩ c.t c.lim).stagedOver c.env`. -/
theorem stagedLoads_append_formers {c : Core.Ctx} {new : List (ConstantInfo .anon)}
    (h₁ : Core.ScopedLoadFacts c.stored)
    (htwf : c.t.wf = true)
    (heta : Decl.EtaStable c.env)
    (hkeys : HashKeyed c.t c.env)
    (hnd : (new.map ConstantInfo.name).Nodup)
    (hfresh : ∀ ci ∈ new, c.env.find? ci.name = none)
    (honlyInd : ∀ ci ∈ new, ∃ cv caps f, ci = .indInfo cv caps ∧ cv.name = Core.keyOf c.t f ∧
      f.hash.size = 32)
    (hformers : FormersLoads c new) :
    Core.ScopedLoadFacts ((Core.Ctx.mk c.E ⟨new ++ c.env.consts⟩ c.t c.lim).stagedOver c.env) := by
  let c₁ : Core.Ctx := ⟨c.E, ⟨new ++ c.env.consts⟩, c.t, c.lim⟩
  let S : Core.ScopedCtx := c₁.stagedOver c.env
  have hnt : ∀ ci ∈ new, ∀ T : Core.KKey, ci.name ≠ Ix.Kernel.projTableName T := by
    intro ci hci T
    obtain ⟨cv, caps, f, rfl, hname, -⟩ := honlyInd ci hci
    show cv.name ≠ Ix.Kernel.projTableName T
    rw [hname]
    exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf c.t f)
  have hext : EnvExt c.env c₁.env := envExt_append_nonProj hfresh hnt
  have keep : ∀ x, c.stored.κ x ≠ Core.unresolvedKey → S.κ x = c.stored.κ x := fun x hx =>
    Decl.stagedOver_keep (c₁ := c) (c₂ := c₁) (pre₁ := c.env) (pre₂ := c.env) rfl
      (fun hf => ⟨_, hext.find hf⟩) (fun hf => ⟨_, hf⟩) x hx
  have findNew : ∀ {ci}, ci ∈ new → c₁.env.find? ci.name = some ci := by
    intro ci hci
    change (new ++ c.env.consts).find? (·.name == ci.name) = some ci
    rw [List.find?_append]
    have h1 : new.find? (·.name == ci.name) = some ci :=
      Ix.Cert.AcceptedKeys.find?_name_of_nodup hnd ci hci
    rw [h1]; rfl
  have newRes : ∀ {ci}, ci ∈ new → ci.name ≠ Core.unresolvedKey := by
    intro ci hci
    obtain ⟨cv, caps, f, rfl, hname, -⟩ := honlyInd ci hci
    change cv.name ≠ Core.unresolvedKey
    rw [hname]; exact Core.Resolved.ne
  have splitKey : ∀ x, ¬ Core.IsProjMarker x → S.κ x ≠ Core.unresolvedKey →
      (∃ cv caps, ConstantInfo.indInfo cv caps ∈ new ∧ Core.keyOf c.t x = cv.name) ∨
      c.stored.κ x ≠ Core.unresolvedKey := by
    intro x hm h
    obtain ⟨ci, hci⟩ := Core.Ctx.stagedOver_key_ne (c := c₁) (pre := c.env) h hm
    rcases find?_append_cases new hci with hmem | hold
    · obtain ⟨cv, caps, _, rfl, -, -⟩ := honlyInd ci hmem
      exact Or.inl ⟨cv, caps, hmem, (Core.WhnfAux.name_of_find hci).symm⟩
    · exact Or.inr (by rw [Core.Ctx.stored_key_of_find hold]; exact Core.Resolved.ne)
  have old : ∀ {x : _root_.Address} {y : ConstantInfo .anon},
      S.env.find? (S.κ x) = some y → y ∉ new →
      c.env.find? (c.stored.κ x) = some y ∧ S.κ x = c.stored.κ x := by
    intro x y hf hnot
    have hfo : c.env.find? (S.κ x) = some y := by
      rcases find?_append_cases new hf with hm | ho
      · exact absurd hm hnot
      · exact ho
    by_cases hr₂ : S.κ x = Core.unresolvedKey
    · exfalso
      have hr₁ : c.stored.κ x = Core.unresolvedKey := by
        by_contra hr; exact hr ((keep x hr).symm.trans hr₂)
      rw [hr₂, ← hr₁] at hfo
      exact h₁.findRes x y hfo hr₁
    · have e₂ : S.κ x = Core.keyOf c.t x := S.key_eq hr₂
      rw [e₂] at hfo
      have e₁ : c.stored.κ x = Core.keyOf c.t x := Core.Ctx.stored_key_of_find hfo
      exact ⟨by rw [e₁]; exact hfo, e₂.trans e₁.symm⟩
  have ctorOld : ∀ {x : _root_.Address} {cv : ConstantVal .anon} {nP nF : Nat},
      S.env.find? (S.κ x) = some (.ctorInfo cv nP nF) →
      c.env.find? (c.stored.κ x) = some (.ctorInfo cv nP nF) ∧ S.κ x = c.stored.κ x :=
    fun hf => old hf (fun hm => by obtain ⟨_, _, _, h, -⟩ := honlyInd _ hm; cases h)
  have newKey : ∀ {x : _root_.Address} {ci : ConstantInfo .anon},
      S.env.find? (S.κ x) = some ci → ci ∈ new → Core.keyOf c.t x = ci.name := by
    intro x ci hf hm
    have hn : ci.name = S.κ x := Core.WhnfAux.name_of_find hf
    have hr : S.κ x ≠ Core.unresolvedKey := by rw [← hn]; exact newRes hm
    exact (S.key_eq hr).symm.trans hn.symm
  have notNew : ∀ {x : _root_.Address}, ¬ Core.IsProjMarker x → c.stored.κ x ≠ Core.unresolvedKey →
      ∀ ci ∈ new, Core.keyOf c.t x ≠ ci.name := by
    intro x hm hr ci hci e
    obtain ⟨ci₀, hci₀⟩ := Core.Ctx.stored_key_ne hr hm
    rw [e, hfresh ci hci] at hci₀; cases hci₀
  have newMember : ∀ {ap ptr : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
      {a : Bytes.Address} {nl ty np ni nc u blk : SourceValue F} {b : Bytes.Address} {i : F}
      {cvF : ConstantVal .anon} {caps : IndCaps .anon},
      ConstantInfo.indInfo cvF caps ∈ new →
      ObsFn Core.W "Ingress::get_ci" [ap] h ptr h' cs → Core.Good c cs →
      Bytes.RepAddressRef Core.addrTy h a ap → Core.keyOf c.t (Core.ixAddr a) = cvF.name →
      loadValue h' ptr =
        .ok (.construct Core.kciEnum "Induct" [nl, ty, np, ni, nc, u, blk, .field i]) →
      Bytes.RepAddressRef Core.addrTy h' b blk →
      Core.keyOf c.t (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) = cvF.name := by
    intro ap ptr h h' cs a nl ty np ni nc u blk b i cvF caps hm ev good ha hnew hld hb
    obtain ⟨v, hv, hci⟩ := hformers.getCI ap ptr h h' cs a cvF caps hm ev good ha hnew
    have hv' := Except.ok.inj (hld.symm.trans hv); subst hv'
    obtain ⟨cv, caps', nP, nI, nC, e, -, -, -, -, -, -, -, b', i', hb', hidx, hn⟩ :=
      Core.WhnfAux.ind_inv hci
    have e1 : cvF = cv := (ConstantInfo.indInfo.inj e).1
    have hbb : b' = b := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb' hb
    have hii : i = i' := Value.field.inj hidx
    rw [hbb, ← hii, ← e1] at hn
    have hr : S.κ (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) ≠ Core.unresolvedKey := by
      rw [← hn]; exact newRes hm
    exact (S.key_eq hr).symm.trans hn.symm
  have fam : ∀ {b : _root_.Address} {i : Nat}, S.FamAt b i →
      (∀ cv caps, ConstantInfo.indInfo cv caps ∈ new → Core.keyOf c.t (Core.iprjAddr b i) ≠ cv.name) →
      c.stored.FamAt b i := by
    intro b i hfam hne
    rcases hfam with ⟨cv, caps', hf⟩ | ⟨j, cv, nP, nF, hf⟩
    · refine Or.inl ⟨cv, caps', (old hf fun hm => hne cv caps' hm (newKey hf hm)).1⟩
    · exact Or.inr ⟨j, cv, nP, nF, (ctorOld hf).1⟩
  have famPerm : ∀ {b : _root_.Address} {i : Nat}, Core.HashedBlockAt c.E b → c.stored.FamAt b i →
      Core.ProjPermitted c.stored.κ (Core.iprjAddr b i) := by
    intro b i hbh hfam
    have hr : c.stored.κ (Core.iprjAddr b i) ≠ Core.unresolvedKey := by
      rcases hfam with ⟨cv, caps', hf⟩ | ⟨j, cv, nP, nF, hf⟩
      · exact h₁.findRes _ _ hf
      · exact h₁.ctorIndRes _ _ _ _ _ _ hbh hf
    obtain ⟨ci, hci⟩ := Core.Ctx.stored_key_ne hr (Core.iprjAddr_not_marker _ _)
    exact Core.Ctx.stored_projPermitted_of_find hci
  have newNoProj : ∀ {x : _root_.Address} {cvF : ConstantVal .anon} {caps : IndCaps .anon},
      ConstantInfo.indInfo cvF caps ∈ new → Core.keyOf c.t x = cvF.name →
      ¬ Core.IsProjMarker x → ¬ Core.ProjPermitted S.κ x := by
    intro x cvF caps hm hx hnm
    have hpre : c.env.find? (Core.keyOf c.t x) = none := by rw [hx]; exact hfresh _ hm
    have hmk : c₁.env.find? (Core.keyOf c.t (Core.projMarker x)) = none := by
      have hne_all : ∀ ci ∈ new, ci.name ≠ Core.keyOf c.t (Core.projMarker x) := by
        intro ci hci heq
        obtain ⟨_, _, f, rfl, hfn, hfsz⟩ := honlyInd ci hci
        have hfx : f = Core.projMarker x := Core.keyOf_inj htwf (hfn.symm.trans heq)
        exact Core.not_isProjMarker_of_size hfsz ⟨x, hfx⟩
      rw [Ix.Kernel.EnvExt.find?_append_of_fresh hne_all]
      exact hkeys.marker_none x
    exact Core.Ctx.stagedOver_not_projPermitted (c := c₁) (pre := c.env) hpre hmk
  have good₁ : ∀ {cs : List (Call F)}, Core.CoreGood S cs → Core.CoreGood c.stored cs :=
    fun g => ⟨g.noCollision, g.bounded, fun _ _ => trivial⟩
  exact
    { getCI := by
        intro addr ptr h h' cs a ev _ res good ha
        rcases splitKey (Core.ixAddr a) (Core.ixAddr_not_marker a) res with
            ⟨cvF, caps, hm, hnew⟩ | hold
        · have hf0 : c₁.env.find? (Core.keyOf c.t (Core.ixAddr a)) = some (.indInfo cvF caps) := by
            rw [hnew]; exact findNew hm
          refine ⟨.indInfo cvF caps, ?_, hformers.getCI addr ptr h h' cs a cvF caps hm ev good.raw ha hnew⟩
          rw [S.key_eq res]; exact hf0
        · obtain ⟨ci, hf, hrep⟩ := h₁.getCI addr ptr h h' cs a ev trivial hold (good₁ good) ha
          refine ⟨ci, ?_, hrep.rekey_mono keep (Decl.stored_name_ne h₁ hf)⟩
          rw [keep _ hold]; exact hext.find hf
      getCprj := by
        intro bp ptr i j h h' cs b ev _ hfam good hb
        by_cases hnew : ∃ cvF caps, ConstantInfo.indInfo cvF caps ∈ new ∧
            Core.keyOf c.t (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) = cvF.name
        · obtain ⟨cvF, caps, hm, hkey⟩ := hnew
          refine ⟨hformers.getCprj bp ptr i j h h' cs b cvF caps hm ev good.raw hb hkey,
            fun cv nP nF hf => ?_⟩
          exfalso
          obtain ⟨hf₁, -⟩ := ctorOld hf
          exact notNew (Core.iprjAddr_not_marker _ _)
            (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_get_ci_cprj good.raw hb ev) hf₁)
            _ hm hkey
        · have hne : ∀ cv caps, ConstantInfo.indInfo cv caps ∈ new →
              Core.keyOf c.t (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) ≠ cv.name :=
            fun cv caps hm hk => hnew ⟨cv, caps, hm, hk⟩
          obtain ⟨⟨ci₀, hrep₀⟩, hall⟩ :=
            h₁.getCprj bp ptr i j h h' cs b ev trivial (fam hfam hne) (good₁ good) hb
          refine ⟨hrep₀.rekey_exists keep, fun cv nP nF hf => ?_⟩
          obtain ⟨hf₁, -⟩ := ctorOld hf
          exact (hall cv nP nF hf₁).rekey_mono keep (Decl.stored_name_ne h₁ hf₁)
      getIprj := by
        intro bp ptr i h h' cs b ev _ hfam good hb
        by_cases hnew : ∃ cvF caps, ConstantInfo.indInfo cvF caps ∈ new ∧
            Core.keyOf c.t (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) = cvF.name
        · obtain ⟨cvF, caps, hm, hkey⟩ := hnew
          have hf0 : c₁.env.find? (Core.keyOf c.t (Core.iprjAddr (Core.ixAddr b) (ZMod.val i))) =
              some (.indInfo cvF caps) := by rw [hkey]; exact findNew hm
          have e : S.κ (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) =
              Core.keyOf c.t (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) :=
            Core.Ctx.stagedOver_key_of_find (c := c₁) (pre := c.env) hf0
          refine ⟨.indInfo cvF caps, ?_, hformers.getIprj bp ptr i h h' cs b cvF caps hm ev good.raw hb hkey⟩
          rw [e]; exact hf0
        · have hne : ∀ cv caps, ConstantInfo.indInfo cv caps ∈ new →
              Core.keyOf c.t (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) ≠ cv.name :=
            fun cv caps hm hk => hnew ⟨cv, caps, hm, hk⟩
          obtain ⟨ci, hf, hrep⟩ :=
            h₁.getIprj bp ptr i h h' cs b ev trivial (fam hfam hne) (good₁ good) hb
          refine ⟨ci, ?_, hrep.rekey_mono keep (Decl.stored_name_ne h₁ hf)⟩
          rw [keep _ (h₁.findRes _ _ hf)]; exact hext.find hf
      indRecord := h₁.indRecord
      inductRecord := by
        intro addr ptr h h' cs a nl ty np ni nc u blk idx ev _ res good ha hld
        rcases splitKey (Core.ixAddr a) (Core.ixAddr_not_marker a) res with
            ⟨cvF, caps, hm, hnew⟩ | hold
        · exact hformers.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx cvF caps hm
            ev good ha hnew hld
        · exact h₁.inductRecord addr ptr h h' cs a nl ty np ni nc u blk idx ev trivial hold good ha hld
      projTables := by
        intro bp ip ptr h h' cs b i ev _ good hb hip hfam hperm
        by_cases hnew : ∃ cvF caps, ConstantInfo.indInfo cvF caps ∈ new ∧
            Core.keyOf c.t (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) = cvF.name
        · obtain ⟨cvF, caps, hm, hkey⟩ := hnew
          exact absurd hperm (newNoProj hm hkey (Core.iprjAddr_not_marker _ _))
        · have hne : ∀ cv caps, ConstantInfo.indInfo cv caps ∈ new →
              Core.keyOf c.t (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)) ≠ cv.name :=
            fun cv caps hm hk => hnew ⟨cv, caps, hm, hk⟩
          obtain ⟨⟨ci, hf, hrep⟩, htab⟩ :=
            h₁.projTables bp ip ptr h h' cs b i ev trivial good hb hip (fam hfam hne)
              (famPerm (Ingress.hashedBlockAt_of_proj_ctor good ev hb hip) (fam hfam hne))
          refine ⟨⟨ci, ?_, hrep.rekey_mono keep (Decl.stored_name_ne h₁ hf)⟩, ?_⟩
          · rw [keep _ (h₁.findRes _ _ hf)]; exact hext.find hf
          · intro sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF hctor' hbind
            obtain ⟨hc₁, ek⟩ := ctorOld hctor'
            obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
              htab sap sptr nl ty np u blk h1 h2 cs1 s evS gS hsS hldS hbS j cvC nP nF hc₁ hbind
            have ei := keep _
              (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_proj_ctor good ev hb hip) hc₁)
            refine ⟨tbl, by rw [ei]; exact hext.find ht1, by rw [ei]; exact ht2,
              by rw [ek]; exact ht3, ht4, ht5, ht6, ht7, fun f' hf' => ?_, ht9, ht10, ht11⟩
            obtain ⟨hp, hth⟩ := ht8 f' hf'
            exact ⟨hext.findProj? hp, hth.mono (fun _ _ _ hfind => hext.find hfind)⟩
      projTablesAt := by
        intro bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hgM hb evG hgG hs hld hblk
          j cvC nP nF hctor' hnF
        obtain ⟨hc₁, ek⟩ := ctorOld hctor'
        obtain ⟨tbl, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11⟩ :=
          h₁.projTablesAt bp sap ptr nl ty np u blk h h' h1 h2 cs cs1 b s i evM hgM hb evG hgG
            hs hld hblk j cvC nP nF hc₁ hnF
        have ei := keep _ (h₁.ctorIndRes _ _ _ _ _ _
          (Ingress.hashedBlockAt_of_get_ci_induct hgG evG hs hld hblk) hc₁)
        refine ⟨tbl, by rw [ei]; exact hext.find ht1, by rw [ei]; exact ht2,
          by rw [ek]; exact ht3, ht4, ht5, ht6, ht7, fun f' hf' => ?_, ht9, ht10, ht11⟩
        obtain ⟨hp, hth⟩ := ht8 f' hf'
        exact ⟨hext.findProj? hp, hth.mono (fun _ _ _ hfind => hext.find hfind)⟩
      unitLike := by
        intro ap ptr h h' cs a nl ty u blk p i b cvT caps' cvC nPc ev good ha hld hb hfT hfew hfC
        obtain ⟨hC₁, -⟩ := ctorOld hfC
        have hnot : ConstantInfo.indInfo cvT caps' ∉ new := by
          intro hm
          exact notNew (Core.iprjAddr_not_marker _ _)
            (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_get_ci_induct good ev ha hld hb) hC₁)
            _ hm (newMember hm ev good ha (newKey hfT hm) hld hb)
        obtain ⟨hT₁, eT⟩ := old hfT hnot
        obtain ⟨hu1, hu2, hu3⟩ := h₁.unitLike ap ptr h h' cs a nl ty u blk p i b cvT caps' cvC
          nPc ev good ha hld hb hT₁ hfew hC₁
        refine ⟨hu1, hu2, ?_⟩
        rw [eT]
        exact hu3.imp id (fun hr => ⟨hr.1, fun us => hext.isUnitLikeTy_mono (hr.2 us)⟩)
      unitLikeRaw := by
        intro ap ptr h h' cs a nl ty u blk p i b cvT caps' ev al res good ha hld hb hfT hfew hz hn
        by_cases hm : ConstantInfo.indInfo cvT caps' ∈ new
        · exact (hformers.unitLikeRaw_false ap ptr h h' cs a nl ty u blk p i b cvT caps' hm
            ev good ha (newKey hfT hm) hld hb hfew hz).elim
        · obtain ⟨hT₁, eT⟩ := old hfT hm
          obtain ⟨hu1, hu2, hu3⟩ := h₁.unitLikeRaw ap ptr h h' cs a nl ty u blk p i b cvT caps'
            ev trivial (h₁.findRes _ _ hT₁) good ha hld hb hT₁ hfew
            ⟨hz.bp, hz.ptr, hz.before, hz.after, hz.calls, hz.observed, trivial, hz.good,
              hz.blockRep, hz.zeroFields⟩
            ⟨hn.ap, hn.before, hn.after, hn.calls, hn.observed, trivial, hn.good, hn.parentRep⟩
          refine ⟨hu1, hu2, ?_⟩
          rw [eT]
          exact hu3.imp id (fun hr => ⟨hr.1, fun us => hext.isUnitLikeTy_mono (hr.2 us)⟩)
      eta := by
        intro ac b sa i j cvc cvT caps' cnP cnF us l bp ptr nl ty np u blk idx h1 h2 cs1
          hfC hnm hpos ev good hb hld hfT hmod hsort hnz hrec hsa
        obtain ⟨hC₁, eC⟩ := ctorOld hfC
        have hnC : cvc.name = S.κ (Core.ixAddr ac) := Core.WhnfAux.name_of_find hfC
        have hfC' : S.env.find? (S.κ (Core.cprjAddr (Core.ixAddr b) (ZMod.val i) j)) =
            some (.ctorInfo cvc cnP cnF) := by
          rw [← hnm, hnC]; exact hfC
        obtain ⟨hCj, eN⟩ := ctorOld hfC'
        have hrI := h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_get_ci_iprj good hb ev) hCj
        have hnot : ConstantInfo.indInfo cvT caps' ∉ new := fun hm =>
          notNew (Core.iprjAddr_not_marker _ _) hrI _ hm (newKey hfT hm)
        obtain ⟨hT₁, eT⟩ := old hfT hnot
        obtain ⟨⟨he1, he2, he3, he4, he5⟩, huse⟩ := h₁.eta ac b sa i j cvc cvT caps' cnP cnF us
          l bp ptr nl ty np u blk idx h1 h2 cs1 hC₁ (hnm.trans eN) hpos ev good hb hld hT₁ hmod
          hsort hnz hrec hsa
        refine ⟨⟨he1, by rw [eC]; exact he2, he3, he4, he5⟩, ?_⟩
        rw [eT, eC]
        exact ⟨(hext.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
          heta _ _ cvT cvc caps' cnP cnF hT₁ he1 he2 hC₁ _ hext, huse.ctorHead_mono hext hC₁⟩
      etaIota := by
        intro pp ptr nl ty u blk h1 h2 cs1 pa b i m cvT cvc caps' cnP cnF us l ev good hpa hld hb
          hfT hfC hmul hrec hsort hnz
        obtain ⟨hC₁, eC⟩ := ctorOld hfC
        have hnot : ConstantInfo.indInfo cvT caps' ∉ new := fun hm =>
          notNew (Core.iprjAddr_not_marker _ _)
            (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_get_ci_induct good ev hpa hld hb) hC₁)
            _ hm (newMember hm ev good hpa (newKey hfT hm) hld hb)
        obtain ⟨hT₁, eT⟩ := old hfT hnot
        obtain ⟨⟨he1, he2, he3, he4, he5, he6⟩, huse⟩ := h₁.etaIota pp ptr nl ty u blk h1 h2 cs1
          pa b i m cvT cvc caps' cnP cnF us l ev good hpa hld hb hT₁ hC₁ hmul hrec hsort hnz
        refine ⟨⟨he1, by rw [eC]; exact he2, he3, he4, he5, he6⟩, ?_⟩
        rw [eT, eC]
        exact ⟨(hext.towerSlotsAll_eq hT₁ _).trans huse.towers, huse.sort,
          heta _ _ cvT cvc caps' cnP cnF hT₁ he1 he2 hC₁ _ hext, huse.ctorHead_mono hext hC₁⟩
      recordShape := h₁.recordShape
      inductBlock := by
        intro addr ptr h h' cs a b nl ty np ni nc u blk i ev _ res good ha hld hblk
        rcases splitKey (Core.ixAddr a) (Core.ixAddr_not_marker a) res with
            ⟨cvF, caps, hm, hnew⟩ | hold
        · exact hformers.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i cvF caps hm
            ev good ha hnew hld hblk
        · exact h₁.inductBlock addr ptr h h' cs a b nl ty np ni nc u blk i ev trivial hold good
            ha hld hblk
      projCtorTele := by
        intro bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hctor' htbl
        obtain ⟨hc₁, -⟩ := ctorOld hctor'
        have ei := keep _
          (h₁.ctorIndRes _ _ _ _ _ _ (Ingress.hashedBlockAt_of_proj_ctor good ev hb hip) hc₁)
        rw [ei] at htbl
        have htbl₁ : c.env.find? (Ix.Kernel.projTableName (c.stored.κ (Core.iprjAddr (Core.ixAddr b) (ZMod.val i)))) =
            some (.projInfo tbl) := by
          rcases find?_append_cases new htbl with hm | ho
          · obtain ⟨_, _, _, h, -⟩ := honlyInd _ hm; cases h
          · exact ho
        exact h₁.projCtorTele bp ip ptr h h' cs b i ev good hb hip j cvC nP nF tbl hc₁ htbl₁
      projFire := h₁.projFire.keep (fun _ _ hf => hext.find hf)
        (fun _ tbl htbl => by
          rcases find?_append_cases new htbl with hm | ho
          · obtain ⟨_, _, _, h, -⟩ := honlyInd _ hm; cases h
          · exact ho)
      canonical := h₁.canonical
      storedRes := by
        intro a ci hf
        rw [Core.Ctx.stagedOver_key_of_find (c := c₁) (pre := c.env) hf]
        exact Core.Resolved.ne
      findRes := by
        intro a ci hf
        by_cases hm : ci ∈ new
        · rw [← Core.WhnfAux.name_of_find hf]; exact newRes hm
        · rw [(old hf hm).2]; exact h₁.findRes a ci (old hf hm).1
      ctorIndRes := by
        intro b i j cv nP nF hbh hf
        obtain ⟨hf₁, -⟩ := ctorOld hf
        have hr := h₁.ctorIndRes b i j cv nP nF hbh hf₁
        rw [keep _ hr]; exact hr
      ctorIndPerm := by
        intro a b i j cvT caps' cv nP nF hbh hf hnI hfC
        obtain ⟨hC₁, -⟩ := ctorOld hfC
        have hrI := h₁.ctorIndRes b i j cv nP nF hbh hC₁
        have hnot : ConstantInfo.indInfo cvT caps' ∉ new := by
          intro hm
          apply notNew (Core.iprjAddr_not_marker b i) hrI _ hm
          have e3 : S.κ (Core.iprjAddr b i) = Core.keyOf c.t (Core.iprjAddr b i) :=
            (keep _ hrI).trans (c.stored.key_eq hrI)
          exact e3.symm.trans hnI.symm
        obtain ⟨hT₁, -⟩ := old hf hnot
        exact Core.ProjPermitted.of_keep keep
          (h₁.ctorIndPerm a b i j cvT caps' cv nP nF hbh hT₁ (hnI.trans (keep _ hrI)) hC₁)
      roleRes := by
        intro r a hf hi hb
        have hr := h₁.roleRes r a hf hi hb
        rw [keep _ hr]; exact hr }

/-! ## Section 5: Packaged staging output (`ModeledBlockStageOut`) -/

/-- Complete staged setup for a modeled inductive block `(B, cb, ms)` ready for
`Decl.modeled_block_info_obs` and `ModeledBlockStep`. -/
structure ModeledBlockStageOut (t : Ix.Kernel.RoleTable) (E₀ E : Ixon.Env) (env : Env .anon)
    (lim : Option Nat) (bAddr B : _root_.Address) (cb : Ixon.Constant)
    (ms : Array Ixon.MutConst) (calls cs : List (Call F)) : Type where
  b₀ : Bytes.Address
  bnl : Nat
  nP : Nat
  members : List Decl.ModeledMemberData
  memberNames : List Core.KKey
  memberNIdxs : List Nat
  memberNCtors : List Nat
  calls_mb : List (Call F)
  hb₀ : Core.ixAddr b₀ = B
  hbnl_lt : bnl < 4294967296
  hnP_lt : nP < 72057594037927936
  hms_lt : ms.size < 72057594037927936
  hmem_len : members.length = ms.size
  hmn_eq : memberNames = (List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i)
  hmn_map : members.map (·.cvA.name) = memberNames
  hni_len : memberNIdxs.length = ms.size
  hnc_len : memberNCtors.length = ms.size
  hcalls_sub : ∀ cl ∈ calls_mb, cl ∈ calls
  hcall_mb : ModeledBlockCallAtLim calls_mb bAddr t B lim cs
  hpre : ∀ i < ms.size, ∃ M, members[i]? = some M ∧
    Nonempty (PreStageMember t E₀ E env B cb ms bnl nP i) ∧
    M.cv.name = Core.keyOf t (Core.iprjAddr B i) ∧
    M.cvA.name = Core.keyOf t (Core.iprjAddr B i) ∧
    M.cv.levelParams = List.range bnl ∧
    M.cvA.levelParams = List.range bnl ∧
    M.cv.type.looseBVarsBounded 0 = true ∧
    M.cv.type.hasFvar = false ∧
    M.cvA.type.hasFvar = false ∧
    M.cvA.type.looseBVarsBounded 0 = true ∧
    M.cvA.type.allLevelParamsDefined (List.range bnl) = true ∧
    M.cvA.type.constsResolve env = true ∧
    M.nIdx < 72057594037927936 ∧
    M.ctors.length < 72057594037927936 ∧
    M.ctorsA.length = M.ctors.length ∧
    Ix.Kernel.reservedBasisNames.contains M.cv.name = false ∧
    M.cv.name.isProjFnShape = false ∧
    (∃ ind, ms[i]? = some (.indc ind) ∧
      ind.params.toNat = nP ∧ ind.lvls.toNat = bnl ∧
      ind.indices.toNat = M.nIdx ∧ ind.ctors.size = M.ctors.length ∧
      memberNIdxs[i]? = some M.nIdx ∧ memberNCtors[i]? = some M.ctors.length ∧
      (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t B ms)).read ind.typ = .ok M.cv.type ∧
      (∀ ty₀, (exprReader t (fun x => E.blobs.get? x) cb id (blockSelf t B ms)).read ind.typ = .ok ty₀ →
        ty₀ = M.cv.type) ∧
      LoadedReads.canonAnn cb (List.range bnl)
        ((Ingress.mutsRootOffset ms.toList i : Nat) : F) ind.typ M.cv.type = some M.cvA.type ∧
      ∀ j < ind.ctors.size, ∃ ct c cA,
        ind.ctors[j]? = some ct ∧ M.ctors[j]? = some c ∧ M.ctorsA[j]? = some cA ∧
        ct.cidx.toNat = j ∧ ct.lvls.toNat = bnl ∧ ct.params.toNat = nP ∧
        ct.fields.toNat = c.2 ∧ cA.2 = c.2 ∧ c.2 < 72057594037927936 ∧
        c.1.name = Core.keyOf t (Core.cprjAddr B i j) ∧
        cA.1.name = Core.keyOf t (Core.cprjAddr B i j) ∧
        c.1.levelParams = List.range bnl ∧ cA.1.levelParams = List.range bnl ∧
        c.1.type.looseBVarsBounded 0 = true ∧ c.1.type.hasFvar = false ∧
        Ix.Kernel.reservedBasisNames.contains c.1.name = false ∧
        c.1.name.isProjFnShape = false ∧
        (exprReader t (fun x => E₀.blobs.get? x) cb id (blockSelf t B ms)).read ct.typ = .ok c.1.type ∧
        (exprReader t (fun x => E.blobs.get? x) cb id (blockSelf t B ms)).read ct.typ = .ok c.1.type ∧
        LoadedReads.canonAnn cb (List.range bnl)
          (((Ingress.mutsRootOffset ms.toList i : Nat) : F) + 1 + ((j : Nat) : F))
          ct.typ c.1.type = some cA.1.type)
  hext₁ : EnvExt env ⟨stageFormerInfos members nP ++ env.consts⟩
  hef₁ : Core.CoreEnvFacts { E := E, env := ⟨stageFormerInfos members nP ++ env.consts⟩, t := t, lim := lim }
  hlf₁ : Core.ScopedLoadFacts ((Core.Ctx.mk E ⟨stageFormerInfos members nP ++ env.consts⟩ t lim).stagedOver env)
  hmload : Decl.ModeledMemberLoadAt (Core.Ctx.stored ⟨E, env, t, lim⟩).κ
    ((Core.Ctx.mk E ⟨stageFormerInfos members nP ++ env.consts⟩ t lim).stagedOver env).κ
    t b₀ nP calls_mb members
  hraw : Core.RawRecordFacts (Ingress.traceRecordCtx ⟨E, env, t, lim⟩ cs)
  hscope : Core.RawRecordCoverage (Ingress.traceRecordCtx ⟨E, env, t, lim⟩ cs) calls_mb
  hpeer : Decl.BlockPeerReads (Ingress.traceRecordCtx ⟨E, env, t, lim⟩ cs) B memberNames bnl nP
    memberNIdxs memberNCtors

private theorem getElem?_map_attach_range {α : Type*} (n : Nat)
    (f : {i : Nat // i ∈ List.range n} → α) {j : Nat} (hj : j < n) :
    ((List.range n).attach.map f)[j]? = some (f ⟨j, List.mem_range.mpr hj⟩) := by
  have hlen : ((List.range n).attach.map f).length = n := by simp
  rw [List.getElem?_eq_getElem (by omega)]
  simp

/-- Construct `ModeledBlockStageOut` for any modeled inductive block `(B, cb, ms)` with an observed
`ModeledBlockCallAtLim` over `FoldClauseWith`. -/
theorem modeledBlockStage_of_call {L : Env .anon → NativeFam .anon → Prop}
    {t : Ix.Kernel.RoleTable} {E₀ E : Ixon.Env} {lim : Option Nat} {env : Env .anon}
    {Reg : NativeFam .anon → Prop} {bAddr B : _root_.Address}
    {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {calls cs : List (Call F)}
    (ht : t.check = .ok ())
    (hC : FoldClauseWith.{u} L t E lim env Reg)
    (hS : LoadedReads.RunStore calls E₀)
    (hblobE : ∀ x b, E₀.blobs.get? x = some b → E.blobs.get? x = some b)
    (hnc : ¬ View.HashedCollision { env := E } [] calls) (hbd : Bounded calls)
    (hdec : Ingress.EnvDecoded E) (hP : HashedBlockProjectionsHeld E)
    (hcov : Ingress.CanonicalHashCoverage E calls)
    (hrec : FamBlockRecord E B cb ms) (hms_pos : 0 < ms.size)
    (hstored : Decl.UsedRefsStored t env cb)
    (hfresh_mems : ∀ i < ms.size, env.find? (Core.keyOf t (Core.iprjAddr B i)) = none)
    (hfresh_ctors : ∀ i ind, ms[i]? = some (.indc ind) → ∀ j < ind.ctors.size,
      env.find? (Core.keyOf t (Core.cprjAddr B i j)) = none)
    (hunitFree : ∀ ind, ms = #[.indc ind] → ind.indices.toNat = 0 → ind.ctors.size = 1 →
      ∀ ct, ind.ctors[0]? = some ct → ct.fields.toNat ≠ 0)
    (hcall : ModeledBlockCallAtLim calls bAddr t B lim cs) :
    Nonempty (ModeledBlockStageOut t E₀ E env lim bAddr B cb ms calls cs) := by
  obtain ⟨h, h', xrc, xb, x_ta, x_np, x_bnl, x_uo, hrc, ⟨b₀, hb₀_rep, hb₀⟩, ev_mb, hmem_top, hsub_cs⟩ :=
    hcall
  let topCall : Call F := ⟨"KernelModeled::check_modeled_block_info", [xrc, xb], h⟩
  let calls_mb : List (Call F) := topCall :: cs
  have hcalls_sub : ∀ cl ∈ calls_mb, cl ∈ calls := fun cl hcl => by
    rcases List.mem_cons.mp hcl with rfl | hcl'
    · exact hmem_top
    · exact hsub_cs cl hcl'
  have hcall_mb : ModeledBlockCallAtLim calls_mb bAddr t B lim cs :=
    ⟨h, h', xrc, xb, x_ta, x_np, x_bnl, x_uo, hrc, ⟨b₀, hb₀_rep, hb₀⟩, ev_mb,
      List.mem_cons_self, fun cl hcl => List.mem_cons_of_mem _ hcl⟩
  have hnc_cs : ¬ View.HashedCollision { env := E } [] cs := fun hcol =>
    hnc (Core.collision_mono hsub_cs hcol)
  have hbd_cs : Bounded cs := RomBound.bounded_mono hbd hsub_cs
  have hcov_cs : Ingress.CanonicalHashCoverage E cs := fun bytes val hh hsz hde =>
    hcov bytes val (Core.hashed_mono hsub_cs hh) hsz hde
  let cS₀ : Core.ScopedCtx := Core.Ctx.stored ⟨E, env, t, lim⟩
  let cR : Core.ScopedCtx := Ingress.traceRecordCtx ⟨E, env, t, lim⟩ cs
  have hraw : Core.RawRecordFacts cR :=
    Ingress.rawRecordFacts_of_hashed_trace (base := ⟨E, env, t, lim⟩) ev_mb ⟨hnc_cs, hbd_cs⟩ hcov_cs
  have hscope : Core.RawRecordCoverage cR calls_mb := by
    intro addr heap hmem
    rcases List.mem_cons.mp hmem with htop | hcs
    · injection htop with hname _
      exact absurd hname (by decide)
    · exact hcs
  -- Unwrap top-level `check_modeled_block_info`
  cases Obs.«KernelModeled::check_modeled_block_info».obs ev_mb with
  | run v_adv m_rc cs_rc m_ld cs_ld _ _ _ _ x_members v_nt m_nt cs_nt v_ic m_ic cs_ic
      v_sf m_sf cs_sf v_np m_np cs_np v_ta m_ta cs_ta _ m_nr cs_nr x_t0 _
      m_ci p_ci cs_ci x_nl0 x_ty0 x_np0 x_ni0 _ _ _ _ v_lvl0 m_lvl0 cs_lvl0
      v_sum m_op v_uo m_uo cs_uo m_pt cs_pt m_ms _ x_ptypes _ m_pa cs_pa
      v_derived m_nw cs_nw v_orig m_bo cs_bo v_pl m_pl cs_pl m_brh cs_brh m_n1 m_n2
      x_types_root x_root_ars x_root_vals v_nmems m_lenta cs_lenta v_pc m_pc cs_pc
      v_au m_au cs_au
      ev_rc ev_ld ev_len ev_ic heq_ic ev_sf hv_sf ev_np ev_bra ev_nr ld_ta
      ev_ci ld_ci heq_np0 op_sum hm_op ev_gsl ev_lnz hm_ms ev_pt ev_pa
      ev_bo ev_nw ev_pl hm_n1 hm_n2 ev_brh ev_lenta ev_pc ev_au hr hh' hc =>
    subst hh'
    injection hr with hlist
    injection hlist with _ hlist; injection hlist with _ hlist
    injection hlist with _ hlist; injection hlist with _ _
    subst hv_sf
    obtain ⟨hv_adv, hm_rc, -, hrc_adv, hadv⟩ := Decl.role_ctx_without_axioms_lim_spec hrc ev_rc
    rcases hv_adv with rfl; rcases hm_rc.symm with rfl
    have hsub_ld : ∀ cl ∈ cs_ld, cl ∈ calls := fun cl hcl => hsub_cs cl (by rw [hc]; simp [hcl])
    obtain ⟨_, bytes, cb', _, hh_ld, haddr_ld, hex_ld, _, _, _, _, _, _, cRep⟩ :=
      Ingress.load_verified_constant_decode_bounded hb₀_rep ev_ld
    obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hrec.record
    have hb_ld_eq : ⟨bytes.toArray⟩ = lcB.rawBytes :=
      Core.load_escape hgetB hnc ⟨bytes.toArray⟩
        (Core.hashed_mono hsub_ld hh_ld) (by rw [haddr_ld]; exact hb₀)
    have hcb'_eq : cb' = cb := by rw [hb_ld_eq, hdecB] at hex_ld; exact (Except.ok.inj hex_ld).symm
    subst cb'
    obtain ⟨infoVal, _, _, _, _, hc_eq, hinfo, _, _, _, _⟩ := cRep
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, _, _, _, _⟩
    subst infoVal
    obtain ⟨ms', hcb_muts, hms_rep⟩ := Ingress.repConstantInfo_muts_inv hinfo
    have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hcb_muts.symm.trans hrec.muts)
    subst ms'
    have evlen' : ObsFn Core.W (Instance.mk "Lists::length" [.named "Ixon::MutConst" []]).symbol
        [x_members] m_ld v_nt m_nt cs_nt := by
      rw [Obs.Names.«Lists::length<Ixon::MutConst>».symbol]; exact ev_len
    have hrep' : RepList (Instance.mk "Lists::Node" [.named "Ixon::MutConst" []]).symbol
        Ingress.RepMutConst m_ld ms.toList x_members := by
      rw [Obs.Names.«Lists::Node<Ixon::MutConst>».symbol]; exact hms_rep
    obtain ⟨_, hm_nt⟩ := Lib.Lists.length_spec evlen' hrep'
    rcases hm_nt.symm with rfl
    have hmem_rep : Core.Specs.Callees.MembersRep m_ld ms.toList x_members :=
      let rec go : ∀ {xs : List Ixon.MutConst} {p : SourceValue F},
          RepList Ingress.mutConstListEnum Ingress.RepMutConst m_ld xs p →
          Core.Specs.Callees.MembersRep m_ld xs p
        | _, _, .nil cell => .nil cell
        | _, _, .cons cell hd tl => .cons cell hd.toMutShape (go tl)
      go hms_rep
    obtain ⟨_, hm_ic⟩ := Core.ModeledAux.muts_indc_count_spec hmem_rep ev_ic
    rcases hm_ic.symm with rfl
    obtain ⟨hm_sf, hall_safe⟩ := Decl.muts_all_safe_one_spec hms_rep ev_sf
    rcases hm_sf.symm with rfl
    obtain ⟨hm_np, nP, hnP_lt, hv_np, hms_ne, hall_np⟩ := Decl.block_nparams_spec hms_rep ev_np
    rcases hm_np.symm with rfl
    have hms_lt : ms.size < 72057594037927936 := by
      have h1 : ms.toList.length < 2 ^ 39 :=
        RomBound.bounded_length_lt hbd
          (c := ⟨Obs.Names.«Lists::length<Ixon::MutConst>», [x_members], m_ld⟩)
          (hsub_cs _ (by rw [hc]; simp)) List.mem_cons_self hms_rep
      simp at h1; omega
    -- build_recur_addrs + assert_no_type_role
    have e_ld := ev_ld.heap_extends
    have hb₀_ld := Bytes.repAddressRef_heapMono₂ Core.addrTy e_ld hb₀_rep
    obtain ⟨e_bra, as_t, has_t, hmap⟩ := Ingress.build_recur_addrs_spec hmem_rep hb₀_ld ev_bra
    have hlen_t : as_t.length = ms.size := by
      have := congrArg List.length hmap; simpa using this
    have has_t_iprj : ∀ i a, as_t[i]? = some a → Core.ixAddr a = Core.iprjAddr B i := by
      intro i a hi
      have hi_lt : i < ms.size := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
      obtain ⟨ind, hind⟩ := hrec.indcs (ms[i]'hi_lt) (Array.mem_toList_iff.mpr (Array.getElem_mem hi_lt))
      have hm_i := congrArg (fun l => l[i]?) hmap
      simp only [List.getElem?_map, hi, Option.map_some, List.getElem?_mapIdx] at hm_i
      have htl : ms.toList[i]? = some (.indc ind) := by
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hi_lt, hind]
      rw [htl] at hm_i
      simp only [Option.map_some, Option.some.injEq] at hm_i
      rw [hm_i, hb₀]; rfl
    obtain ⟨hm_nr, hno_roles_list⟩ := Decl.assert_no_type_role_spec (hrc.mono (e_ld.trans e_bra)) has_t ev_nr
    rcases hm_nr.symm with rfl
    have hno_roles : ∀ i < ms.size, ∀ ro : Ix.Kernel.Role, t.addressOf? ro ≠ some (Core.iprjAddr B i) := by
      intro i hi ro
      have hi_t : i < as_t.length := by omega
      have hget : as_t[i]? = some (as_t[i]'hi_t) := List.getElem?_eq_getElem hi_t
      rw [← has_t_iprj i _ hget]
      exact hno_roles_list _ (List.getElem_mem hi_t) ro
    -- Member 0 `get_ci` gives `bnl`
    obtain ⟨t0, trest, ht0_cons, rt0, _⟩ := Lib.rep_cons_of_load has_t ld_ta
    have ht0_iprj : Core.ixAddr t0 = Core.iprjAddr B 0 := has_t_iprj 0 t0 (by rw [ht0_cons]; rfl)
    obtain ⟨ind₀, hms0⟩ : ∃ ind₀, ms[0]? = some (.indc ind₀) := by
      obtain ⟨ind₀, hind₀⟩ := hrec.indcs (ms[0]'hms_pos) (Array.mem_toList_iff.mpr (Array.getElem_mem hms_pos))
      exact ⟨ind₀, by rw [Array.getElem?_eq_getElem hms_pos, hind₀]⟩
    have hsub_ci0 : ∀ cl ∈ cs_ci, cl ∈ calls := fun cl hcl => hsub_cs cl (by rw [hc]; simp [hcl])
    obtain ⟨rawB0, c0', hh0, ha0, hex0, -, hres0⟩ :=
      Ingress.get_ci_block_trace_spec (RomBound.bounded_mono hbd hsub_ci0) rt0 ev_ci
    obtain ⟨lc0, hget0, hdec0⟩ := LoadedReads.recordOf_inv
      (show recordOf E (Core.ixAddr t0) = some (memberProjection B 0 (.indc ind₀)) by
        rw [ht0_iprj]; exact hrec.members 0 (.indc ind₀) hms0)
    have hb0_raw : rawB0 = lc0.rawBytes :=
      Core.load_escape hget0 (fun hcol => hnc (Core.collision_mono hsub_ci0 hcol))
        rawB0 hh0 ha0
    have hc0_eq : c0' = memberProjection B 0 (.indc ind₀) := by
      rw [hb0_raw, hdec0] at hex0; exact (Except.ok.inj hex0).symm
    subst hc0_eq
    have hinfo0 : (memberProjection B 0 (.indc ind₀)).info = .iPrj ⟨(0 : Nat).toUInt64, B⟩ := rfl
    unfold Ingress.GetCIBlockTraceResult at hres0
    rw [hinfo0] at hres0
    obtain ⟨-, blkB0, cb0', ms0', ind0', _, _, _, v0, hhB0, haB0, hexB0, hcb0, hms0', -, -, -,
      hld0', hraw0, -⟩ := hres0
    have hbB0 : blkB0 = lcB.rawBytes :=
      Core.load_escape hgetB (fun hcol => hnc (Core.collision_mono hsub_ci0 hcol))
        blkB0 hhB0 haB0
    have hcb0_eq : cb0' = cb := by rw [hbB0, hdecB] at hexB0; exact (Except.ok.inj hexB0).symm
    subst cb0'
    have hms0_eq : ms0' = ms := Ixon.ConstantInfo.muts.inj (hcb0.symm.trans hrec.muts)
    subst ms0'
    have h0_nat : (0 : Nat).toUInt64.toNat = 0 := toUInt64_toNat_ms (by decide)
    have hind0_eq : ind0' = ind₀ :=
      Ixon.MutConst.indc.inj (Option.some.inj
        ((show ms[0]? = some (.indc ind0') by rw [← Array.getElem?_toList, ← h0_nat]; exact hms0').symm.trans hms0))
    subst ind0'
    obtain ⟨hbnl_lt, -, -, -, -, _, _, _, -, -, hv0_eq, -⟩ := hraw0
    subst hv0_eq
    rw [hld0'] at ld_ci
    injection ld_ci with hval0; injection hval0 with _ _ h10
    injection h10 with hnl0_eq _
    subst hnl0_eq hv_np
    let bnl := ind₀.lvls.toNat
    have e_to_pa : Heap.Extends m_ta m_pt :=
      ev_ci.heap_extends.trans
        ((by rw [hm_op]; exact Heap.Extends.snoc _ _ : Heap.Extends m_ci m_op).trans
          (ev_gsl.heap_extends.trans (ev_lnz.heap_extends.trans
            ((by rw [hm_ms]; exact Heap.Extends.snoc _ _ : Heap.Extends m_uo m_ms).trans
              ev_pt.heap_extends))))
    have hta_pa := repList_heapMono₂ Core.addrListEnum (Bytes.repAddressRef_heapMono₂ Core.addrTy)
      e_to_pa has_t
    have hbp_pa := Bytes.repAddressRef_heapMono₂ Core.addrTy (e_bra.trans e_to_pa) hb₀_ld
    have hsub_pa : ∀ cl ∈ cs_pa, cl ∈ calls := fun cl hcl => hsub_cs cl (by rw [hc]; simp [hcl])
    -- Pass A: extract metadata bounds for every member
    have hpassA := peers_meta_passA (t := t) hnc hbd hrec hb₀ hbnl_lt hnP_lt hms_lt
      as_t 0 (by omega) (fun k a hk => by simpa [Nat.zero_add] using has_t_iprj k a hk)
      hsub_pa hta_pa ev_pa
    let memberNames : List Core.KKey := (List.range ms.size).map fun i => Core.keyOf t (Core.iprjAddr B i)
    let memberNIdxs : List Nat := (List.range ms.size).map fun i =>
      match (ms[i]? : Option Ixon.MutConst) with | some (.indc ind) => ind.indices.toNat | _ => 0
    let memberNCtors : List Nat := (List.range ms.size).map fun i =>
      match (ms[i]? : Option Ixon.MutConst) with | some (.indc ind) => ind.ctors.size | _ => 0
    have hni_len : memberNIdxs.length = ms.size := by simp [memberNIdxs]
    have hnc_len : memberNCtors.length = ms.size := by simp [memberNCtors]
    have hmem_meta : ∀ i < ms.size, ∃ ind,
        ms[i]? = some (.indc ind) ∧ ind.lvls.toNat = bnl ∧ ind.params.toNat = nP ∧
        memberNIdxs[i]? = some ind.indices.toNat ∧ memberNCtors[i]? = some ind.ctors.size := by
      intro i hi
      obtain ⟨ind, hget, -, hlv, hnp, -, -⟩ := hpassA i (by omega)
      rw [Nat.zero_add] at hget
      exact ⟨ind, hget, hlv, hnp,
        by simp [memberNIdxs, List.getElem?_map, List.getElem?_range hi, hget],
        by simp [memberNCtors, List.getElem?_map, List.getElem?_range hi, hget]⟩
    have hpeer : Decl.BlockPeerReads cR B memberNames bnl nP memberNIdxs memberNCtors :=
      blockPeerReads_of_muts hC.tableWf hdec hP hrec hms_lt hni_len hnc_len hmem_meta
    -- Pass B: extract full `PreStageMember` for every member (using ONLY `cS₀` and `cR`)
    have hscope_pa : Core.RawRecordCoverage cR cs_pa :=
      hscope.sub (fun cl hcl => List.mem_cons_of_mem _ (by rw [hc]; simp [hcl]))
    have hef₀ : Core.CoreEnvFacts (Core.Ctx.stored ⟨E, env, t, lim⟩).toCtx :=
      Decl.FoldStoreInv.toCoreEnvFacts (c := ⟨E, env, t, lim⟩) hC.foldStore hC.tableWf hC.companions
    have hpassB : ∀ i < ms.size, Nonempty (PreStageMember t E₀ E env B cb ms bnl nP i) := fun i hi => by
      have h0 := preStageMembers_of_obs ht rfl rfl hS hblobE hnc hbd hrec hb₀ hstored hfresh_mems hno_roles
        hef₀ hC.loads hbnl_lt hnP_lt hms_lt hpeer hraw as_t 0 (by omega)
        (fun k a hk => by simpa [Nat.zero_add] using has_t_iprj k a hk) hsub_pa hscope_pa
        (hrc.mono (e_ld.trans (e_bra.trans e_to_pa)))
        (hadv.mono (e_ld.trans (e_bra.trans e_to_pa))) hbp_pa hta_pa ev_pa i (by omega)
      rwa [Nat.zero_add] at h0
    -- Build `members : List Decl.ModeledMemberData` using `Classical.choice`
    let preOf (i : Nat) (hi : i < ms.size) : PreStageMember t E₀ E env B cb ms bnl nP i :=
      Classical.choice (hpassB i hi)
    let ctorOf (i : Nat) (hi : i < ms.size) (j : Nat) (hj : j < (preOf i hi).ind.ctors.size) :
        PreStageCtor t E₀ E B cb ms (preOf i hi).ind bnl nP i j :=
      Classical.choice ((preOf i hi).ctors j hj)
    let mkMember (i : Nat) (hi : i < ms.size) : Decl.ModeledMemberData :=
      let pm := preOf i hi
      let ctors : List (ConstantVal .anon × Nat) :=
        (List.range pm.ind.ctors.size).attach.map fun ⟨j, hj⟩ =>
          let pc := ctorOf i hi j (List.mem_range.mp hj)
          (⟨Core.keyOf t (Core.cprjAddr B i j), List.range bnl, pc.ty₀⟩, pc.ct.fields.toNat)
      let ctorsA : List (ConstantVal .anon × Nat) :=
        (List.range pm.ind.ctors.size).attach.map fun ⟨j, hj⟩ =>
          let pc := ctorOf i hi j (List.mem_range.mp hj)
          (⟨Core.keyOf t (Core.cprjAddr B i j), List.range bnl, pc.ty'⟩, pc.ct.fields.toNat)
      let rawTypes : List Core.KExpr :=
        (List.range pm.ind.ctors.size).attach.map fun ⟨j, hj⟩ =>
          let pc := ctorOf i hi j (List.mem_range.mp hj)
          Core.posOf (List.range bnl) pc.R'
      { cv := ⟨Core.keyOf t (Core.iprjAddr B i), List.range bnl, pm.ty₀⟩
        cvA := ⟨Core.keyOf t (Core.iprjAddr B i), List.range bnl, pm.ty'⟩
        nIdx := pm.ind.indices.toNat
        ctors := ctors
        ctorsA := ctorsA
        rawType := Core.posOf (List.range bnl) pm.R'
        ctorRawTypes := rawTypes }
    let members : List Decl.ModeledMemberData :=
      (List.range ms.size).attach.map fun ⟨i, hi⟩ => mkMember i (List.mem_range.mp hi)
    have hmem_len : members.length = ms.size := by simp [members]
    have hmem_get : ∀ i (hi : i < ms.size), members[i]? = some (mkMember i hi) := by
      intro i hi
      simp [members, List.getElem?_map, List.getElem?_attach, List.getElem?_range hi]
    have hmn_map : members.map (·.cvA.name) = memberNames := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < ms.size
      · simp [memberNames, List.getElem?_map, hmem_get i hi, mkMember, List.getElem?_range hi]
      · rw [List.getElem?_map, List.getElem?_eq_none (by rw [hmem_len]; omega),
            List.getElem?_eq_none (by simp [memberNames]; omega)]; rfl
    -- Build `cS₁` (`CoreEnvFacts` + `ScopedLoadFacts` + `ModeledMemberLoadAt`)
    let newFormers : List (ConstantInfo .anon) := stageFormerInfos members nP
    let env₁ : Env .anon := ⟨newFormers ++ env.consts⟩
    let cS₁ : Core.ScopedCtx := (Core.Ctx.mk E env₁ t lim).stagedOver env
    have hnew_onlyInd : ∀ ci ∈ newFormers, ∃ (i : Nat) (hi : i < ms.size),
        ci = .indInfo (mkMember i hi).cvA (modeledStageCaps memberNames nP (mkMember i hi)) := by
      intro ci hci
      simp only [newFormers, stageFormerInfos, hmn_map, List.mem_reverse, List.mem_map] at hci
      obtain ⟨M, hM, rfl⟩ := hci
      obtain ⟨i, hi_get⟩ := List.mem_iff_getElem?.mp hM
      have hi : i < ms.size := by rw [← hmem_len]; exact (List.getElem?_eq_some_iff.mp hi_get).1
      have hMeq : M = mkMember i hi := Option.some.inj (hi_get.symm.trans (hmem_get i hi))
      subst M
      exact ⟨i, hi, rfl⟩
    have hnew_fresh : ∀ ci ∈ newFormers, env.find? ci.name = none := by
      intro ci hci
      obtain ⟨i, hi, rfl⟩ := hnew_onlyInd ci hci
      exact hfresh_mems i hi
    have hnew_nt : ∀ ci ∈ newFormers, ∀ T : Core.KKey, ci.name ≠ Ix.Kernel.projTableName T := by
      intro ci hci T
      obtain ⟨i, hi, rfl⟩ := hnew_onlyInd ci hci
      exact Decl.ne_projTableName_of_isBaseKey (Decl.isBaseKey_keyOf t _)
    have hext₁ : EnvExt env env₁ := envExt_append_nonProj hnew_fresh hnew_nt
    have hnew_wf : ∀ ci ∈ newFormers, Ix.Kernel.ConstWF env₁ ci := by
      intro ci hci
      obtain ⟨i, hi, rfl⟩ := hnew_onlyInd ci hci
      let pm := preOf i hi
      refine constWF_indInfo pm.ty'_fv pm.ty'_defL ?_ pm.ty'_lbb
        (Ix.Kernel.IndCapsWF.of_caps (fun h => nomatch h) (fun h => nomatch h))
      exact Ix.Kernel.Expr.constsResolve_of_find (fun n hn => by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hn
        rw [hext₁.find hx]; rfl) pm.ty'_res
    have hstore₁ : Ix.Kernel.Open.StoreInv env₁ :=
      storeInv_append_indCtorProj hC.store hext₁ hnew_wf
        (fun ci hci _ _ _ _ he => by obtain ⟨_, _, h1⟩ := hnew_onlyInd ci hci; rw [h1] at he; cases he)
        (fun tbl hmem => by obtain ⟨_, _, h1⟩ := hnew_onlyInd _ hmem; cases h1)
    have hef₁ : Core.CoreEnvFacts { E := E, env := env₁, t := t, lim := lim } :=
      coreEnvFacts_append_formers hef₀ hext₁
        (fun ci hci => by obtain ⟨_, _, h1⟩ := hnew_onlyInd ci hci; exact ⟨_, _, h1⟩) hstore₁
    have hnew_nodup : (newFormers.map ConstantInfo.name).Nodup := by
      have hmap_eq : newFormers.map ConstantInfo.name = memberNames.reverse := by
        simp [newFormers, stageFormerInfos, List.map_reverse, List.map_map, Function.comp_def,
          ConstantInfo.name, ConstantInfo.toConstantVal, hmn_map]
      rw [hmap_eq, List.nodup_reverse]
      refine List.Nodup.map_on (fun i hi j hj heq => ?_) List.nodup_range
      have hi_lt : i < ms.size := List.mem_range.mp hi
      have hj_lt : j < ms.size := List.mem_range.mp hj
      have haddr_eq : Core.iprjAddr B i = Core.iprjAddr B j := Core.keyOf_inj hC.tableWf heq
      let ind_i := (preOf i hi_lt).ind
      have hget_i := (preOf i hi_lt).get
      let ind_j := (preOf j hj_lt).ind
      have hget_j := (preOf j hj_lt).get
      have hm1 := hrec.members i (.indc ind_i) hget_i
      have hm2 := hrec.members j (.indc ind_j) hget_j
      rw [LoadedReads.memberAddr_indc] at hm1 hm2
      rw [haddr_eq] at hm1
      have hinfo_eq := congrArg Ixon.Constant.info (Option.some.inj (hm1.symm.trans hm2))
      simp [memberProjection] at hinfo_eq
      have h1 := toUInt64_toNat_ms (Nat.lt_trans (Nat.lt_trans hi_lt hms_lt) (by decide))
      have h2 := toUInt64_toNat_ms (Nat.lt_trans (Nat.lt_trans hj_lt hms_lt) (by decide))
      rw [← h1, ← h2]
      exact congrArg UInt64.toNat hinfo_eq
    have hnew_find : ∀ i (hi : i < ms.size),
        env₁.find? (Core.keyOf t (Core.iprjAddr B i)) =
          some (.indInfo (mkMember i hi).cvA (modeledStageCaps memberNames nP (mkMember i hi))) := by
      intro i hi
      have hmem_nf : ConstantInfo.indInfo (mkMember i hi).cvA (modeledStageCaps memberNames nP (mkMember i hi)) ∈ newFormers := by
        simp only [newFormers, stageFormerInfos, hmn_map, List.mem_reverse, List.mem_map]
        exact ⟨mkMember i hi, List.mem_of_getElem? (hmem_get i hi), rfl⟩
      change (newFormers ++ env.consts).find? (·.name == Core.keyOf t (Core.iprjAddr B i)) = _
      rw [List.find?_append]
      have h1 := Ix.Cert.AcceptedKeys.find?_name_of_nodup hnew_nodup _ hmem_nf
      rw [show newFormers.find? (·.name == Core.keyOf t (Core.iprjAddr B i)) =
        some (.indInfo (mkMember i hi).cvA (modeledStageCaps memberNames nP (mkMember i hi))) from h1]
      rfl
    -- `cS₁.κ` on `usedRefIdxs cb` and `blockRecurAddrs B ms.toList`
    have hused₁ : ∀ idx ∈ usedRefIdxs cb, ∀ x, cb.refs.toList[idx]? = some x →
        cS₁.κ x = Core.keyOf t x ∧ Core.ProjPermitted cS₁.κ x := by
      intro idx hidx x hx
      obtain ⟨ci, hci⟩ := hstored idx hidx x hx
      exact ⟨Core.Ctx.stagedOver_key_of_find (c := ⟨E, env₁, t, lim⟩) (pre := env) (hext₁.find hci),
        Core.Ctx.stagedOver_projPermitted_of_find (c := ⟨E, env₁, t, lim⟩) (pre := env) hci⟩
    have hrecur₁ : ∀ x ∈ Ingress.blockRecurAddrs B ms.toList, cS₁.κ x = Core.keyOf t x := by
      intro x hx
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
      obtain ⟨mc, hmc, rfl⟩ := LoadedReads.blockRecurAddrs_get hk
      have hk_lt : k < ms.size := (Array.getElem?_eq_some_iff.mp hmc).1
      obtain ⟨ind_k, rfl⟩ := hrec.indcs mc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hmc))
      rw [LoadedReads.memberAddr_indc]
      exact Core.Ctx.stagedOver_key_of_find (c := ⟨E, env₁, t, lim⟩) (pre := env) (hnew_find k hk_lt)
    -- `FormersLoads` → `ScopedLoadFacts cS₁`
    have hfloads : FormersLoads ⟨E, env, t, lim⟩ newFormers := by
      have getIdx : ∀ cvF caps, ConstantInfo.indInfo cvF caps ∈ newFormers →
          ∃ (i : Nat) (hi : i < ms.size),
            cvF = (mkMember i hi).cvA ∧ caps = modeledStageCaps memberNames nP (mkMember i hi) := by
        intro cvF caps hm
        obtain ⟨i, hi, he⟩ := hnew_onlyInd _ hm
        obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj he
        exact ⟨i, hi, rfl, rfl⟩
      have memberBlock : ∀ {b : Bytes.Address} {idxF : F} {i : Nat}, i < ms.size →
          Core.HashedBlockAt E (Core.ixAddr b) →
          Core.keyOf t (Core.iprjAddr (Core.ixAddr b) (ZMod.val idxF)) =
            Core.keyOf t (Core.iprjAddr B i) →
          Core.ixAddr b = B ∧ ZMod.val idxF = i := by
        intro b idxF i hi hbh hkey
        have hx : Core.iprjAddr (Core.ixAddr b) (ZMod.val idxF) = Core.iprjAddr B i :=
          Core.keyOf_inj hC.tableWf hkey
        let ind := (preOf i hi).ind
        have hget := (preOf i hi).get
        have hrecP : Ix.Cert.recordAt E (Core.iprjAddr (Core.ixAddr b) (ZMod.val idxF)) =
            some (memberProjection B i (.indc ind)) := by
          rw [hx]; exact recordAt_of_recordOf hdec (hrec.members i (.indc ind) hget)
        have hinfo_p := (hP (Core.ixAddr b) hbh).1 (ZMod.val idxF) _ hrecP
        have h0 : (memberProjection B i (.indc ind)).info = .iPrj ⟨i.toUInt64, B⟩ := rfl
        rw [h0] at hinfo_p
        injection hinfo_p with hp; injection hp with hidx_e hblk_e
        refine ⟨hblk_e.symm, ?_⟩
        have e := congrArg UInt64.toNat hidx_e
        rw [toUInt64_toNat_ms (val_lt_uint64 idxF),
          toUInt64_toNat_ms (Nat.lt_trans (Nat.lt_trans hi hms_lt) (by decide))] at e
        exact e.symm
      refine { getCI := ?_, getIprj := ?_, getCprj := ?_, inductRecord := ?_, inductBlock := ?_,
               unitLikeRaw_false := ?_ }
      · intro addr ptr h1 h1' cs1 a cvF caps hm ev good ha hkey
        obtain ⟨i, hi, rfl, rfl⟩ := getIdx cvF caps hm
        let pm := preOf i hi
        have hxa : Core.ixAddr a = Core.iprjAddr B i := Core.keyOf_inj hC.tableWf hkey
        have hproj : recordOf E (Core.ixAddr a) = some (memberProjection B i (.indc pm.ind)) := by
          rw [hxa]; exact hrec.members i (.indc pm.ind) pm.get
        have hi_nat : i.toUInt64.toNat = i :=
          toUInt64_toNat_ms (Nat.lt_trans (Nat.lt_trans hi hms_lt) (by decide))
        obtain ⟨ty'', hcT, hrep⟩ := LoadedReads.get_ci_iprj_at (p := ⟨i.toUInt64, B⟩) ht
          good.1 good.2 ha ev hproj rfl hrec.record hrec.muts (by rw [hi_nat]; exact pm.get)
          pm.read pm.lbb (by rw [pm.lvls_eq]; exact pm.defL)
        rw [hi_nat] at hcT
        rw [pm.lvls_eq] at hcT hrep
        have hteq : ty'' = pm.ty' := Option.some.inj (hcT.symm.trans pm.canon)
        subst hteq
        have hr := hrep cS₁.κ hused₁ hrecur₁ (modeledStageCaps memberNames nP (mkMember i hi))
        have hk' : keyOf t (Core.ixAddr a) = Core.keyOf t (Core.iprjAddr B i) := hkey
        rwa [hk'] at hr
      · intro bp ptr idxF h1 h1' cs1 b cvF caps hm ev good hb hkey
        obtain ⟨i, hi, rfl, rfl⟩ := getIdx cvF caps hm
        let pm := preOf i hi
        obtain ⟨hbB, hidx⟩ := memberBlock hi (Ingress.hashedBlockAt_of_get_ci_iprj good hb ev) hkey
        have hmem' : ms[idxF.val]? = some (.indc pm.ind) := by
          show ms[ZMod.val idxF]? = some (.indc pm.ind); rw [hidx]; exact pm.get
        obtain ⟨ty'', hcT, hrep⟩ := LoadedReads.get_ci_iprj_load_at ht good.1 good.2 hb ev
          (by rw [hbB]; exact hrec.record) hrec.muts hmem'
          (by rw [hbB]; exact pm.read) pm.lbb (by rw [pm.lvls_eq]; exact pm.defL)
        have hv : idxF.val = i := hidx
        rw [hv, pm.lvls_eq] at hcT hrep
        have hteq : ty'' = pm.ty' := Option.some.inj (hcT.symm.trans pm.canon)
        subst hteq
        have hr := hrep cS₁.κ hused₁ (by rw [hbB]; exact hrecur₁)
          (modeledStageCaps memberNames nP (mkMember i hi))
        rwa [hbB] at hr
      · intro bp ptr idxF jF h1 h1' cs1 b cvF caps hm ev good hb hkey
        obtain ⟨i, hi, rfl, rfl⟩ := getIdx cvF caps hm
        let pm := preOf i hi
        obtain ⟨hbB, hidx⟩ := memberBlock hi (Ingress.hashedBlockAt_of_get_ci_cprj good hb ev) hkey
        have hmem' : ms[idxF.val]? = some (.indc pm.ind) := by
          show ms[ZMod.val idxF]? = some (.indc pm.ind); rw [hidx]; exact pm.get
        have hctys : ∀ (k : Nat) (ct : Ixon.Constructor), pm.ind.ctors[k]? = some ct →
            ct.cidx.toNat = k ∧ ∃ cty : Ix.Kernel.Expr .anon,
              (exprReader t (fun x => E.blobs.get? x) cb id (blockSelf t (Core.ixAddr b) ms)).read
                ct.typ = .ok cty ∧
              cty.looseBVarsBounded 0 = true ∧
              cty.allLevelParamsDefined (List.range ct.lvls.toNat) = true := by
          intro k ct hct
          have hk_lt : k < pm.ind.ctors.size := (Array.getElem?_eq_some_iff.mp hct).1
          let pc := ctorOf i hi k hk_lt
          have hce : ct = pc.ct := Option.some.inj (hct.symm.trans pc.get)
          subst hce
          exact ⟨pc.cidx_eq, pc.ty₀, by rw [hbB]; exact pc.read, pc.lbb, by rw [pc.lvls_eq]; exact pc.defL⟩
        obtain ⟨ct, ty'', -, hrep⟩ := LoadedReads.get_ci_cprj_load_at ht good.1 good.2 hb ev
          (by rw [hbB]; exact hrec.record) hrec.muts hmem' hctys
        exact ⟨_, hrep cS₁.κ hused₁ (by rw [hbB]; exact hrecur₁)⟩
      · intro addr ptr h1 h1' cs1 a nl ty np ni nc u blk idx cvF caps hm ev good ha hkey hld
        obtain ⟨i, hi, rfl, rfl⟩ := getIdx cvF caps hm
        let pm := preOf i hi
        have hxa : Core.ixAddr a = Core.iprjAddr B i := Core.keyOf_inj hC.tableWf hkey
        obtain ⟨rawBytes, blkBytes, cm, cb', xs, ind', b', i', hhA, haA, hexA, -, hhB, haB, hexB, -,
          hbrep, hidx, -, hinfo, hcb, hxs⟩ := Ingress.inductRecord_raw_of_get_ci ev good.2 ha hld
        have hrecA : Ix.Cert.recordAt E (Core.ixAddr a) = some (memberProjection B i (.indc pm.ind)) := by
          rw [hxa]; exact recordAt_of_recordOf hdec (hrec.members i (.indc pm.ind) pm.get)
        have hcm : cm = memberProjection B i (.indc pm.ind) :=
          record_escape hdec good.1 hrecA hhA haA hexA
        subst hcm
        exact ⟨_, b', i', hrecA, hbrep, hidx, hinfo⟩
      · intro addr ptr h1 h1' cs1 a b nl ty np ni nc u blk idxF cvF caps hm ev good ha hkey hld hblk
        obtain ⟨i, hi, rfl, rfl⟩ := getIdx cvF caps hm
        let pm := preOf i hi
        have hxa : Core.ixAddr a = Core.iprjAddr B i := Core.keyOf_inj hC.tableWf hkey
        obtain ⟨rawBytes, blkBytes, cm, cb', xs, ind', b', i', hhA, haA, hexA, -, hhB, haB, hexB, -,
          hbrep, hidx, -, hinfo, hcb, hxs⟩ := Ingress.inductRecord_raw_of_get_ci ev good.2 ha hld
        have hbb : b = b' := Bytes.repAddressRef_inj U32.Goldilocks.compatible hblk hbrep; subst hbb
        have hii : idxF = i' := Value.field.inj hidx; subst hii
        have hrecA : Ix.Cert.recordAt E (Core.ixAddr a) = some (memberProjection B i (.indc pm.ind)) := by
          rw [hxa]; exact recordAt_of_recordOf hdec (hrec.members i (.indc pm.ind) pm.get)
        have hcm : cm = memberProjection B i (.indc pm.ind) :=
          record_escape hdec good.1 hrecA hhA haA hexA
        subst hcm
        have h0 : (memberProjection B i (.indc pm.ind)).info = .iPrj ⟨i.toUInt64, B⟩ := rfl
        rw [h0] at hinfo; injection hinfo with hp; injection hp with _ hbB
        have hrecB : Ix.Cert.recordAt E (Core.ixAddr b) = some cb := by
          rw [← hbB]; exact recordAt_of_recordOf hdec hrec.record
        have hcbEq : cb' = cb := record_escape hdec good.1 hrecB hhB haB hexB
        subst cb'
        exact ⟨cb, xs, ind', hrecB, hcb, hxs⟩
      · intro ap ptr h1 h1' cs1 a nl ty u blk p idxF b cvF caps hm ev good ha hkey hld hb hfew hz
        obtain ⟨i, hi, rfl, rfl⟩ := getIdx cvF caps hm
        let pm := preOf i hi
        have hxa : Core.ixAddr a = Core.iprjAddr B i := Core.keyOf_inj hC.tableWf hkey
        have hrecA : Ix.Cert.recordAt E (Core.ixAddr a) = some (memberProjection B i (.indc pm.ind)) := by
          rw [hxa]; exact recordAt_of_recordOf hdec (hrec.members i (.indc pm.ind) pm.get)
        have hdecA : ∀ lc, E.consts.get? (Core.ixAddr a) = some lc →
            IxVM.V05.Ixon.deConstantExact lc.rawBytes = .ok (memberProjection B i (.indc pm.ind)) := by
          rw [hxa]; exact decoded_at_of_recordOf (hrec.members i (.indc pm.ind) pm.get)
        have hi_nat : i.toUInt64.toNat = i :=
          toUInt64_toNat_ms (Nat.lt_trans (Nat.lt_trans hi hms_lt) (by decide))
        obtain ⟨nl', ty'', u', blk', b', hld', hb', hbB', -, -⟩ :=
          Ingress.indRecord_of_deConstantExact (c := ⟨E, env, t, lim⟩) (p := ⟨i.toUInt64, B⟩)
            hdecA (decoded_at_of_recordOf hrec.record) ev good ha hrecA rfl
            (recordAt_of_recordOf hdec hrec.record) hrec.muts (by rw [hi_nat]; exact pm.get)
        rw [hld'] at hld
        have same := Except.ok.inj hld
        simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at same
        obtain ⟨-, -, -, hiEq, hcEq, -, hblkEq, hidxEq⟩ := same
        rw [hblkEq] at hb'
        have hbb : b = b' := Bytes.repAddressRef_inj U32.Goldilocks.compatible hb hb'; subst hbb
        have hrecB_b : recordOf E (Core.ixAddr b) = some cb := by rw [hbB']; exact hrec.record
        have hfew_len : (List.filter Core.isIndc ms.toList).length ≤ 1 :=
          hfew cb ms (recordAt_of_recordOf hdec hrecB_b) hrec.muts
        have hfilt_eq : List.filter Core.isIndc ms.toList = ms.toList :=
          List.filter_eq_self.mpr fun m hm => by
            obtain ⟨ind', rfl⟩ := hrec.indcs m hm; rfl
        have hms_le : ms.size ≤ 1 := by rw [hfilt_eq] at hfew_len; simpa using hfew_len
        have hms_eq1 : ms.size = 1 := by omega
        have hi0 : i = 0 := by omega
        subst hi0
        have hms_arr : ms = #[.indc pm.ind] := by
          apply Array.ext
          · simp [hms_eq1]
          · intro k hk1 hk2
            have hk0 : k = 0 := by omega
            subst hk0
            have h0 := pm.get
            rw [Array.getElem?_eq_getElem hk1] at h0
            exact Option.some.inj h0
        have hindices : pm.ind.indices.toNat = 0 :=
          Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans pm.nIdx_lt (by decide)) (by decide) hiEq
        have hone : pm.ind.ctors.size = 1 :=
          Decl.nat_eq_of_field_eq_bounded (Nat.lt_trans pm.nCtors_lt (by decide)) (by decide) hcEq
        have hidx0 : ZMod.val idxF = 0 := by
          have fv := congrArg ZMod.val (Value.field.inj hidxEq)
          simp only [hi_nat, Nat.cast_zero, ZMod.val_zero] at fv; exact fv.symm
        obtain ⟨source⟩ := canonicalRecord_of_recordOf hdec hrecB_b
        have hsrc : source.value = cb :=
          Option.some.inj (source.recordAt.symm.trans (recordAt_of_recordOf hdec hrecB_b))
        have hshape : source.value.info = .muts #[.indc pm.ind] := by
          rw [hsrc, ← hms_arr]; exact hrec.muts
        obtain ⟨ctor, hctor, hzero⟩ := Assembly.native_zero_field_metadata (context := cS₁)
          source hshape (by rw [hidx0]; rfl) hz
        have hct0 : pm.ind.ctors[0]? = some ctor := by rw [← Array.getElem?_toList]; exact hctor
        exact hunitFree pm.ind hms_arr hindices hone ctor hct0 hzero
    have hlf₁ : Core.ScopedLoadFacts cS₁ :=
      stagedLoads_append_formers hC.loads hC.tableWf hC.etaStable hC.hashKeyed
        hnew_nodup hnew_fresh
        (fun ci hci => by
          obtain ⟨i, hi, rfl⟩ := hnew_onlyInd ci hci
          exact ⟨_, _, Core.iprjAddr B i, rfl, rfl, by
            unfold Core.iprjAddr Core.projAddr
            cases hba : Ixon.serConstant ⟨Ixon.ConstantInfo.iPrj ⟨i.toUInt64, B⟩, #[], #[], #[], #[]⟩ with
            | mk arr =>
              have h := Ingress.blake3Pure_eq arr.toList
              simp only [Array.toArray_toList] at h
              rw [h]
              exact (Blake3.Pure.digest arr.toList).size_toArray⟩)
        hfloads
    -- `ModeledMemberLoadAt cS₀.κ cS₁.κ t b₀ nP calls_mb members`
    have hmload : Decl.ModeledMemberLoadAt cS₀.κ cS₁.κ t b₀ nP calls_mb members := by
      intro mIdx hmIdx
      have hm_lt : mIdx < ms.size := by rwa [hmem_len] at hmIdx
      let pm := preOf mIdx hm_lt
      refine ⟨mkMember mIdx hm_lt, hmem_get mIdx hm_lt, ⟨rfl, rfl, pm.ann⟩, ?_, ?_⟩
      · -- `ModeledCtorLoadAt cS₁.κ t b₀ nP mIdx calls_mb M.ctors M.ctorsA M.ctorRawTypes`
        refine ⟨by simp [mkMember], fun j hj => ?_⟩
        have hj_lt : j < pm.ind.ctors.size := by simpa [mkMember] using hj
        let pc := ctorOf mIdx hm_lt j hj_lt
        refine ⟨(⟨Core.keyOf t (Core.cprjAddr B mIdx j), List.range bnl, pc.ty₀⟩, pc.ct.fields.toNat),
          ⟨Core.keyOf t (Core.cprjAddr B mIdx j), List.range bnl, pc.ty'⟩,
          by dsimp only [mkMember]; exact getElem?_map_attach_range _ _ hj_lt,
          by dsimp only [mkMember]; exact getElem?_map_attach_range _ _ hj_lt,
          ⟨rfl, rfl, pc.ann⟩, ?_⟩
        intro bp ptr h1 h1' cs1 hsub1 hbp ev1
        have hsub1_all : ∀ cl ∈ cs1, cl ∈ calls := fun cl hcl => hcalls_sub cl (hsub1 cl hcl)
        have hnc1 : ¬ View.HashedCollision { env := E } [] cs1 := fun hcol =>
          hnc (Core.collision_mono hsub1_all hcol)
        have hbd1 : Bounded cs1 := RomBound.bounded_mono hbd hsub1_all
        have hm_val : ZMod.val (mIdx : F) = mIdx :=
          ZMod.val_natCast_of_lt (Nat.lt_trans (show mIdx < 72057594037927936 by omega) (by decide))
        have hj_val : ZMod.val (j : F) = j :=
          ZMod.val_natCast_of_lt (Nat.lt_trans (show j < 72057594037927936 by have := pm.nCtors_lt; omega) (by decide))
        obtain ⟨tyPtr, blkPtr, b', ty₂', R₂', hld1, hb'_rep, hb'_eq, -, -, -, hcan1, hrcan1, -,
          hrawE1, hκ1⟩ :=
          LoadedReads.ctor_load_canon ht hnc1 hbd1 hbp ev1
            (by rw [hb₀]; exact hrec.record) hrec.muts (by rw [hm_val]; exact pm.get)
            (by rw [hj_val]; exact pc.get) (by rw [hj_val]; exact pc.cidx_eq)
            (by rw [hb₀]; exact pc.read) pc.lbb (by rw [pc.lvls_eq]; exact pc.defL)
        rw [hm_val] at hcan1 hrcan1
        rw [pc.lvls_eq] at hld1 hcan1 hrcan1 hrawE1 hκ1
        rw [pc.params_eq, pc.safe] at hld1
        have hty_e : ty₂' = pc.ty' := Option.some.inj (hcan1.symm.trans pc.canon)
        have hR_e : R₂' = pc.R' := Option.some.inj (hrcan1.symm.trans pc.rawCanon)
        subst ty₂' R₂'
        have hraw_get : (mkMember mIdx hm_lt).ctorRawTypes.getD j default =
            Core.posOf (List.range bnl) pc.R' := by
          rw [List.getD_eq_getElem?_getD]
          dsimp only [mkMember]
          rw [getElem?_map_attach_range _ _ hj_lt]; rfl
        refine ⟨.field (bnl : F), tyPtr, blkPtr, .field (nP : F), .field (pc.ct.fields.toNat : F),
          b', hld1, hb'_rep, hb'_eq, fun d Γ => by rw [hraw_get]; exact hrawE1 d Γ,
          ⟨by simp, by simpa using hbnl_lt, by simp,
            hκ1 cS₁.κ hused₁ (by rw [hb₀]; exact hrecur₁)⟩, rfl, rfl⟩
      · -- Member `get_ci` load at both `cS₀.κ` and `cS₁.κ`
        intro ta_ptr ptr a_m h1 h1' cs1 hsub1 ha_m ha_iprj ev1
        have hsub1_all : ∀ cl ∈ cs1, cl ∈ calls := fun cl hcl => hcalls_sub cl (hsub1 cl hcl)
        have hnc1 : ¬ View.HashedCollision { env := E } [] cs1 := fun hcol =>
          hnc (Core.collision_mono hsub1_all hcol)
        have hbd1 : Bounded cs1 := RomBound.bounded_mono hbd hsub1_all
        obtain ⟨tyPtr, blkPtr, b', hld1, hb'_rep, hb'_eq, hrawE1, htm_any⟩ :=
          pm.no_member_addr hnc1 hbd1 ha_m (by rwa [hb₀] at ha_iprj) ev1
        have hused₀ : ∀ idx ∈ usedRefIdxs cb, ∀ x, cb.refs.toList[idx]? = some x →
            cS₀.κ x = Core.keyOf t x ∧ Core.ProjPermitted cS₀.κ x := by
          intro idx hidx x hx
          obtain ⟨ci, hci⟩ := hstored idx hidx x hx
          exact ⟨Core.Ctx.stored_key_of_find (c := ⟨E, env, t, lim⟩) hci,
            Core.Ctx.stored_projPermitted_of_find (c := ⟨E, env, t, lim⟩) hci⟩
        refine ⟨.field (bnl : F), tyPtr, .field (nP : F), .field (pm.ind.indices.toNat : F),
          .field (pm.ind.ctors.size : F), blkPtr, b', hld1, hb'_rep, by rw [hb₀]; exact hb'_eq,
          hrawE1,
          ⟨by simp [mkMember], by simpa [mkMember] using hbnl_lt, by simp [mkMember],
            htm_any cS₀.κ hused₀⟩,
          ⟨by simp [mkMember], by simpa [mkMember] using hbnl_lt, by simp [mkMember],
            htm_any cS₁.κ hused₁⟩,
          rfl, rfl, by simp [mkMember]; rfl⟩
    -- Non-reserved helper from `∀ ro, t.addressOf? ro ≠ some a`
    have notReserved_of_noRole : ∀ a, (∀ ro : Ix.Kernel.Role, t.addressOf? ro ≠ some a) →
        Ix.Kernel.reservedBasisNames.contains (Core.keyOf t a) = false := by
      intro a hnr
      cases hk : Core.keyOf t a with
      | role ro => exact absurd (Core.addressOf_of_keyOf hC.tableWf hk) (hnr ro)
      | id _ =>
        simp [Ix.Kernel.reservedBasisNames, Ix.Kernel.eqName, Ix.Kernel.eqReflName,
          Ix.Kernel.eqRecName, Ix.Kernel.natName, Ix.Kernel.natZeroName, Ix.Kernel.natSuccName,
          Ix.Kernel.natRecName, Ix.Kernel.punitName, Ix.Kernel.punitUnitName,
          Ix.Kernel.punitRecName, Ix.Kernel.emptyName, Ix.Kernel.emptyRecName,
          Ix.Kernel.falseName, Ix.Kernel.falseRecName, Ix.Kernel.quotName, Ix.Kernel.quotMkName,
          Ix.Kernel.quotLiftName, Ix.Kernel.quotIndName, Ix.Kernel.quotSoundName, Ix.Kernel.roleKey]
      | aux _ _ =>
        have hbase := Decl.isBaseKey_keyOf t a; rw [hk] at hbase; cases hbase
    exact ⟨{
      b₀ := b₀, bnl := bnl, nP := nP, members := members, memberNames := memberNames,
      memberNIdxs := memberNIdxs, memberNCtors := memberNCtors, calls_mb := calls_mb,
      hb₀ := hb₀, hbnl_lt := hbnl_lt, hnP_lt := hnP_lt, hms_lt := hms_lt,
      hmem_len := hmem_len, hmn_eq := rfl, hmn_map := hmn_map,
      hni_len := hni_len, hnc_len := hnc_len,
      hcalls_sub := hcalls_sub, hcall_mb := hcall_mb,
      hpre := fun i hi => by
        let pm := preOf i hi
        refine ⟨mkMember i hi, hmem_get i hi, ⟨pm⟩, rfl, rfl, rfl, rfl,
          pm.lbb, pm.fv, pm.ty'_fv, pm.ty'_lbb, pm.ty'_defL, pm.ty'_res,
          pm.nIdx_lt, by simpa [mkMember] using pm.nCtors_lt, by simp [mkMember],
          notReserved_of_noRole _ pm.no_role,
          Decl.isProjFnShape_of_isBaseKey (Decl.isBaseKey_keyOf t _),
          pm.ind, pm.get, pm.params_eq, pm.lvls_eq, rfl, by simp [mkMember]; rfl,
          by simp [memberNIdxs, List.getElem?_map, List.getElem?_range hi, pm.get, mkMember]; rfl,
          by simp [memberNCtors, List.getElem?_map, List.getElem?_range hi, pm.get, mkMember]; rfl,
          pm.read₀,
          fun ty₀ hty₀ => Except.ok.inj (hty₀.symm.trans pm.read),
          pm.canon,
          fun j hj => by
            let pc := ctorOf i hi j hj
            exact ⟨pc.ct,
              (⟨Core.keyOf t (Core.cprjAddr B i j), List.range bnl, pc.ty₀⟩, pc.ct.fields.toNat),
              (⟨Core.keyOf t (Core.cprjAddr B i j), List.range bnl, pc.ty'⟩, pc.ct.fields.toNat),
              pc.get,
              by dsimp only [mkMember]; exact getElem?_map_attach_range _ _ hj,
              by dsimp only [mkMember]; exact getElem?_map_attach_range _ _ hj,
              pc.cidx_eq, pc.lvls_eq, pc.params_eq, rfl, rfl, pc.fields_lt,
              rfl, rfl, rfl, rfl, pc.lbb, pc.fv,
              notReserved_of_noRole _ pc.no_role,
              Decl.isProjFnShape_of_isBaseKey (Decl.isBaseKey_keyOf t _),
              pc.read₀, pc.read, pc.canon⟩⟩,
      hext₁ := hext₁, hef₁ := hef₁, hlf₁ := hlf₁, hmload := hmload,
      hraw := hraw, hscope := hscope, hpeer := hpeer }⟩

end IxVM.Refinement.Typing
