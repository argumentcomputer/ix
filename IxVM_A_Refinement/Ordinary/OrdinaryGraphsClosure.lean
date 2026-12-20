import IxVM_A_Refinement.Ordinary.OrdinaryGraphs
import IxVM_A_Refinement.Ordinary.OriginalRows
import IxVM_A_Refinement.Ordinary.PhysicalRows
import IxVM_A_Refinement.Ordinary.SiblingRows
import IxVM_A_Refinement.Binding.MemberFamilyKey
import IxVM_A_Refinement.Binding.BlockSafety
import IxVM_A_Refinement.Binding.StoreLevelsBasis
import IxVM_A_Refinement.RoleVal.OpOrderScan
import IxVM_A_Refinement.RoleVal.GroupWalkOrder
import IxVM_A_Refinement.RoleVal.BoundSafety
import IxVM_A_Refinement.RoleVal.AxiomRecordLim
import IxVM_A_Refinement.StatementRel.LoadedReadsTrace
import IxVM_A_Refinement.Assembly.ProjSafe
import IxVM_A_Refinement.Claim.TopCheckFacts
import IxVM_A_Refinement.Claim.RefSafety
import IxVM_A_Refinement.Claim.RefSafetyExcept
import IxVM_A_Refinement.Decl.UniformPrefixInv
import IxVM_A_Refinement.Binding.FamilyReconCons
import IxVM_A_Refinement.Decl.LateWrapRel
import IxVM_A_Refinement.Ordinary.Stage4Closure

/-! # Unconditional Closure of Ordinary Graph, Binding-Group, and Twin Obligations

Discharges the graph, binding-group, and twin-recursor obligations over `UniformEnvInv`
with no residual hypotheses and no channel-7 dependencies:

1. **Section 1 (`checkFamilyCallAt_ind0_motiveCarrier0`, `ordinary_famInj_uncond`,
   `ordinary_famFresh_uncond`)**: extracts the 0-th inductive member projection,
   `UsedRef E₀ rb (Core.iprjAddr B 0)`, and `Binding.FamilyOf.motiveCarrierAt crb rc0 0 fuel`
   directly from `CheckFamilyCallAt` via `RawConvExpr` + `KernelModeled::check_carriers`,
   discharging `famInj` and `famFresh` unconditionally for both the typing half and binding groups.
2. **Section 2 (`WalkTop`, `ordinaryFamGraph_of_walkTop_uncond`)**: defines the call-tracked
   topological closure `WalkTop` of `seeds` under `UsedRef`, `owner`, and minimum-call modeled
   family references, discharging `TopGraph` and `OrdinaryFamGraph` with unconditional acyclicity
   via `minWalkSize`.
-/

universe u

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue evalBinOp)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel ScopedCtx ixAddr addrTy addrListEnum)
open IxVM.Refinement.Core (BaseSeams.exprRefIdxs BaseSeams.mutRefIdxs BaseSeams.usedRefIdxs
  BaseSeams.addr BaseSeams.addr_mono)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open IxVM.Refinement.StoreInhabit (basisStore basisRows)
open IxVM.Refinement.Binding (RoleUnitAt)
open IxVM.Refinement.Binding.FamilyOf (unshare node peel domOf lastDom spineHead refHeadAt
  motiveCarrierAt motiveCarrierAt_mono motiveCarrierAt_unique)
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

private theorem blockRoute_true_of_modeledObs_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    {A : _root_.Address} {bp r : SV} {h h' : Heap F} {cs : List (Call F)} {b : Bytes.Address}
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (hbound : Bounded calls)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (ev : ObsFn Obs.W "KernelModeled::block_is_modeled" [bp] h r h' cs)
    (hr : r ≠ .field 0)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hb : Bytes.RepAddressRef Core.addrTy h b bp)
    (hbA : Core.ixAddr b = A) :
    Route.blockRoute E₀ A = some true := by
  have hnc : ¬ View.HashedCollision { env := E₀ } [] cs :=
    fun hc => hnoCol (Core.collision_mono hsub hc)
  have hbd : Bounded cs := Core.bounded_sub hsub hbound
  have hag := Route.block_is_modeled_agrees (E := E₀) hnc hbd hb ev
  have hcanon : Ingress.CanonicalHashCoverage E₀ cs := by
    intro bytes value hh hsz hex
    obtain ⟨lc, hget, hraw, hcached⟩ :=
      hcov bytes value (Core.hashed_mono hsub hh) hsz
        (Ingress.deConstant_of_deConstantExact hex) hex
    exact ⟨⟨lc, value, hget, hcached, by rw [hraw]; exact hex⟩, rfl⟩
  obtain ⟨v, hv⟩ := hag.known hcanon
  have hrv := hag.value v hv
  cases v with
  | true => rwa [hbA] at hv
  | false => exact (hr (hrv.trans Route.bit_false)).elim

private theorem hmodeled_of_blockRoute_true_ogc {E₀ : Ixon.Env} {b₀ : Bytes.Address}
    (hroute : Route.blockRoute E₀ (Core.ixAddr b₀) = some true) :
    ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn Obs.W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef Core.addrTy h b bp → Core.ixAddr b = Core.ixAddr b₀ → False := by
  intro bp h h' cs b ev hnc hbd hb hbEq
  have hag := Route.block_is_modeled_agrees (E := E₀) hnc hbd hb ev
  have hval := hag.value true (by rw [hbEq]; exact hroute)
  rw [Route.bit_true] at hval
  exact absurd (Aiur.Value.field.inj hval) (by decide)

private theorem hmodeled_of_modeledObs_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    {b₀ : Bytes.Address} {bp r : SV} {h h' : Heap F}
    {cs : List (Call F)} {b : Bytes.Address}
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (hbound : Bounded calls)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (ev : ObsFn Obs.W "KernelModeled::block_is_modeled" [bp] h r h' cs)
    (hr : r ≠ .field 0)
    (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hb : Bytes.RepAddressRef Core.addrTy h b bp)
    (hbEq : Core.ixAddr b = Core.ixAddr b₀) :
    ∀ (bp' : SV) (h₁ h₁' : Heap F) (cs' : List (Call F)) (b' : Bytes.Address),
      ObsFn Obs.W "KernelModeled::block_is_modeled" [bp'] h₁ (.field 0) h₁' cs' →
      ¬ View.HashedCollision { env := E₀ } [] cs' → Bounded cs' →
      Bytes.RepAddressRef Core.addrTy h₁ b' bp' → Core.ixAddr b' = Core.ixAddr b₀ → False := by
  have hroute : Route.blockRoute E₀ (Core.ixAddr b₀) = some true :=
    blockRoute_true_of_modeledObs_ogc hnoCol hbound hcov ev hr hsub hb hbEq
  exact hmodeled_of_blockRoute_true_ogc hroute

private theorem modeledObs_of_famCallsModeled_gate_ogc
    {calls : List (Call F)} {A : _root_.Address}
    {rcBlk ptrBlk : SV} {hBlkStart : Heap F} {b₀ : ByteAddr}
    (hcallMem : (⟨"KernelModeled::check_modeled_block", [rcBlk, ptrBlk], hBlkStart⟩ : Call F) ∈ calls)
    (hownerRef : Bytes.RepAddressRef Core.addrTy hBlkStart b₀ ptrBlk)
    (hownerEq : Core.ixAddr b₀ = A)
    (hobs : ∀ fname args h, (⟨fname, args, h⟩ : Call F) ∈ calls →
      ∃ r h' cs, (∀ c' ∈ cs, c' ∈ calls) ∧ ObsFn Obs.W fname args h r h' cs)
    (hfamMod : FamCallsModeled calls) :
    ∃ (bp r_mod : SV) (m_mod m_mod' : Heap F) (cs_mod : List (Call F)) (b : Bytes.Address),
      ObsFn Obs.W "KernelModeled::block_is_modeled" [bp] m_mod r_mod m_mod' cs_mod ∧
      r_mod ≠ .field 0 ∧
      Bytes.RepAddressRef Core.addrTy m_mod b bp ∧
      Core.ixAddr b = A ∧
      ∀ cl ∈ cs_mod, cl ∈ calls := by
  obtain ⟨rBlk, hBlkEnd, csBlk, hsubBlk, evBlk⟩ :=
    hobs "KernelModeled::check_modeled_block" [rcBlk, ptrBlk] hBlkStart hcallMem
  match Obs.«KernelModeled::check_modeled_block».obs evBlk with
  | .run (v_duavfotk := loc) (m_dndliurh := hLoc) (ev_wnggyske := evLoc) (hc80 := hcBlk) .. =>
    have hcfMem : (⟨"KernelModeled::check_family", [rcBlk, ptrBlk, loc], hLoc⟩ : Call F) ∈ calls :=
      hsubBlk _ (by rw [hcBlk]; simp)
    have hownerMid : Bytes.RepAddressRef Core.addrTy hLoc b₀ ptrBlk :=
      Bytes.repAddressRef_heapMono₂ Core.addrTy evLoc.heap_extends hownerRef
    obtain ⟨r_mod, m_mod, m_mod', cs_mod, ev_mod, hne_mod, hb_mod, hsub_mod⟩ :=
      hfamMod _ _ _ _ b₀ hcfMem hownerMid
    exact ⟨ptrBlk, r_mod, m_mod, m_mod', cs_mod, b₀,
      ev_mod, hne_mod, hb_mod, hownerEq, hsub_mod⟩

/-! ## Section 1: `motiveCarrierAt`, `UsedRef E₀ rb (iprjAddr B 0)`, `famInj`, and `famFresh` -/

private theorem role_ctx_without_axioms_eq_ogc {t : RoleTable} {b : _root_.Address} {lim : Option Nat}
    {h m : Heap F} {rc clean : SV} {cs : List (Call F)}
    (context : Claim.RCLimRep t b lim h rc)
    (seen : ObsFn Obs.W "KernelRoles::role_ctx_without_axioms" [rc] h clean m cs) :
    clean = rc := by
  obtain ⟨_, _, ⟨_, _, _, ld⟩ | ⟨_, ld⟩⟩ := context.cases
  all_goals
    cases Obs.«KernelRoles::role_ctx_without_axioms».obs seen <;> first
      | assumption
      | rename_i last; simp_all

section CodecIPrj

open Ixon.Verify.Codec Ixon.Verify.Codec.ConstantTables Ixon.Verify.Codec.NonrecursiveConstant

private theorem tag0Bytes_size_le9_og (v : UInt64) : (tag0Bytes v).size ≤ 9 := by
  unfold tag0Bytes
  rw [tagNBytes_size]
  unfold Ixon.tagNByteWidth
  repeat' split
  all_goals omega

theorem serConstant_iprj_size_lt_og (i : UInt64) (b : ByteAddr) :
    (Ixon.serConstant ⟨.iPrj ⟨i, Core.ixAddr b⟩, #[], #[], #[], #[]⟩).size <
      4294967296 := by
  have hb : AddressWireWF (Core.ixAddr b) := b.size_toArray
  have hcwf : NonrecursiveConstantWireWF
      ⟨.iPrj ⟨i, Core.ixAddr b⟩, #[], #[], #[], #[]⟩ :=
    { info := .iPrj hb
      sharingCount := by show (#[] : Array Ixon.Expr).size < UInt64.size; decide
      sharingEntries := by simp
      refsCount := by show (#[] : Array _root_.Address).size < UInt64.size; decide
      refsEntries := by simp
      univsCount := by show (#[] : Array Ixon.Univ).size < UInt64.size; decide
      univsEntries := by simp
      binders := by simp [Ixon.bindersWireWF] }
  have hser : Ixon.serConstant ⟨.iPrj ⟨i, Core.ixAddr b⟩, #[], #[], #[], #[]⟩ =
      nonrecursiveConstantBytes ⟨.iPrj ⟨i, Core.ixAddr b⟩, #[], #[], #[], #[]⟩ := by
    unfold Ixon.serConstant
    exact (putConstant_writes_nonrecursive _ hcwf).runPut
  have hbytes : nonrecursiveConstantBytes
      ⟨.iPrj ⟨i, Core.ixAddr b⟩, #[], #[], #[], #[]⟩ =
      tag4Bytes Ixon.Constant.FLAG Ixon.ConstantInfo.CONST_IPRJ ++
        (tag0Bytes i ++ (Core.ixAddr b).hash) ++
        tag0Bytes 0 ++ ByteArray.empty ++ tag0Bytes 0 ++ ByteArray.empty ++
        tag0Bytes 0 ++ ByteArray.empty ++ bindersBytes #[] := rfl
  rw [hser, hbytes]
  have h1 := tag0Bytes_size_le9_og i
  have ht4 : (tag4Bytes Ixon.Constant.FLAG Ixon.ConstantInfo.CONST_IPRJ).size = 1 := by decide
  have ht0 : (tag0Bytes 0).size = 1 := by decide
  have hbd0 : (bindersBytes #[]).size = 1 := by decide
  have hh : (Core.ixAddr b).hash.size = 32 := hb
  simp only [ByteArray.size_append, ByteArray.size_empty]
  omega

end CodecIPrj

private theorem rawConvExpr_mono_bound {refs recurAddrs : List _root_.Address}
    {univs : List Ixon.Univ} {sharing : List Ixon.Expr}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {b₁ b₂ : Nat}
    {e : Ixon.Expr} {kp : SV} (hle : b₁ ≤ b₂)
    (raw : Ingress.RawConvExpr refs recurAddrs univs sharing blobs h b₁ e kp) :
    Ingress.RawConvExpr refs recurAddrs univs sharing blobs h b₂ e kp := by
  induction raw with
  | var hidx cell => exact .var hidx cell
  | sort huIdx hu rl cell => exact .sort huIdx hu rl cell
  | ref hrIdx href hd ra hls rls cell => exact .ref hrIdx href hd ra hls rls cell
  | recur hrIdx hrec hd ra hls rls cell => exact .recur hrIdx hrec hd ra hls rls cell
  | prj htIdx hfIdx href hd ra _ cell ih => exact .prj htIdx hfIdx href hd ra (ih hle) cell
  | str hbIdx href hmem rbs hs cell => exact .str hbIdx href hmem rbs hs cell
  | nat hbIdx href hmem hcanon rlimbs hlast hval cell =>
    exact .nat hbIdx href hmem hcanon rlimbs hlast hval cell
  | app _ _ cell ihf iha => exact .app (ihf hle) (iha hle) cell
  | lam rl _ _ cell iht ihb => exact .lam rl (iht hle) (ihb hle) cell
  | all rl _ _ cell iht ihb => exact .all rl (iht hle) (ihb hle) cell
  | letE _ _ _ cell iht ihv ihb => exact .letE (iht hle) (ihv hle) (ihb hle) cell
  | share hidx hsh rs _ => exact .share (Nat.lt_of_lt_of_le hidx hle) hsh rs

/-- Unshares a `RawConvExpr` term along `Binding.FamilyOf.unshare`, preserving ref-index provenance
within `exprRefIdxs e` or `crb.sharing`. -/
private theorem rawConvExpr_unshare {crb : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {bound : Nat}
    {e : Ixon.Expr} {kp : SV}
    (raw : Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
      blobs h bound e kp) :
    ∀ n, (∀ i, e = .share i → i.toNat < n) →
      ∃ b' e', unshare crb n e = e' ∧
        (∀ i, e' ≠ .share i) ∧
        Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
          blobs h b' e' kp ∧
        (∀ k, k ∈ BaseSeams.exprRefIdxs e' →
          k ∈ BaseSeams.exprRefIdxs e ∨ k ∈ crb.sharing.toList.flatMap BaseSeams.exprRefIdxs) := by
  induction raw with
  | share hidx hsh rs ih =>
    rename_i b0 idx s kp0
    intro n hn
    have hlt : idx.toNat < n := hn idx rfl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hshArr : crb.sharing[idx.toNat]? = some s := by
      rwa [← Array.getElem?_toList]
    have hrec : ∀ i', s = .share i' → i'.toNat < m := by
      intro i' hs
      subst hs
      cases rs with
      | share hi' _ _ => omega
    obtain ⟨b', e', hunsh, hne, hraw', hrefs⟩ := ih m hrec
    refine ⟨b', e', ?_, hne, hraw', fun k hk => ?_⟩
    · simp only [unshare, hshArr, hunsh]
    · right
      rcases hrefs k hk with hkS | hkSh
      · exact List.mem_flatMap.mpr ⟨s, List.mem_of_getElem? hsh, hkS⟩
      · exact hkSh
  | var hidx cell =>
    intro n _
    refine ⟨0, _, ?_, (fun _ h => by cases h), .var hidx cell, fun _ hk => Or.inl hk⟩
    cases n <;> rfl
  | sort huIdx hu rl cell =>
    intro n _
    refine ⟨0, _, ?_, (fun _ h => by cases h), .sort huIdx hu rl cell, fun _ hk => Or.inl hk⟩
    cases n <;> rfl
  | ref hrIdx href hd ra hls rls cell =>
    intro n _
    refine ⟨0, _, ?_, (fun _ h => by cases h), .ref hrIdx href hd ra hls rls cell, fun _ hk => Or.inl hk⟩
    cases n <;> rfl
  | recur hrIdx hrec hd ra hls rls cell =>
    intro n _
    refine ⟨0, _, ?_, (fun _ h => by cases h), .recur hrIdx hrec hd ra hls rls cell, fun _ hk => Or.inl hk⟩
    cases n <;> rfl
  | prj htIdx hfIdx href hd ra rin cell _ =>
    intro n _
    refine ⟨_, _, ?_, (fun _ h => by cases h), .prj htIdx hfIdx href hd ra rin cell, fun _ hk => Or.inl hk⟩
    cases n <;> rfl
  | str hbIdx href hmem rbs hs cell =>
    intro n _
    refine ⟨0, _, ?_, (fun _ h => by cases h), .str hbIdx href hmem rbs hs cell, fun _ hk => Or.inl hk⟩
    cases n <;> rfl
  | nat hbIdx href hmem hcanon rlimbs hlast hval cell =>
    intro n _
    refine ⟨0, _, ?_, (fun _ h => by cases h), .nat hbIdx href hmem hcanon rlimbs hlast hval cell, fun _ hk => Or.inl hk⟩
    cases n <;> rfl
  | app rf ra cell _ _ =>
    intro n _
    refine ⟨_, _, ?_, (fun _ h => by cases h), .app rf ra cell, fun _ hk => Or.inl hk⟩
    cases n <;> rfl
  | lam rl rt rb cell _ _ =>
    intro n _
    refine ⟨_, _, ?_, (fun _ h => by cases h), .lam rl rt rb cell, fun _ hk => Or.inl hk⟩
    cases n <;> rfl
  | all rl rt rb cell _ _ =>
    intro n _
    refine ⟨_, _, ?_, (fun _ h => by cases h), .all rl rt rb cell, fun _ hk => Or.inl hk⟩
    cases n <;> rfl
  | letE rt rv rb cell _ _ _ =>
    intro n _
    refine ⟨_, _, ?_, (fun _ h => by cases h), .letE rt rv rb cell, fun _ hk => Or.inl hk⟩
    cases n <;> rfl

private theorem rawConvExpr_node {crb : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {bound : Nat}
    {e : Ixon.Expr} {kp : SV}
    (raw : Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
      blobs h bound e kp) :
    ∃ b' e', node crb e = e' ∧
      (∀ i, e' ≠ .share i) ∧
      Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
        blobs h b' e' kp ∧
      (∀ k, k ∈ BaseSeams.exprRefIdxs e' →
        k ∈ BaseSeams.exprRefIdxs e ∨ k ∈ crb.sharing.toList.flatMap BaseSeams.exprRefIdxs) := by
  apply rawConvExpr_unshare raw (crb.sharing.size + 1)
  intro i hi
  subst hi
  cases raw with
  | share _ hsh _ =>
    have hlt : i.toNat < crb.sharing.toList.length := (List.getElem?_eq_some_iff.mp hsh).1
    rw [Array.length_toList] at hlt
    omega

private theorem rawConvExpr_forall_of_load {crb : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {bound : Nat}
    {e : Ixon.Expr} {kp td bd ld : SV}
    (raw : Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
      blobs h bound e kp)
    (hld : loadValue h kp = .ok (.construct Core.kexprEnum "Forall" [td, bd, ld])) :
    ∃ b' d b, node crb e = .all d b ∧
      Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
        blobs h b' d td ∧
      Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
        blobs h b' b bd ∧
      (∀ k, k ∈ BaseSeams.exprRefIdxs d ∨ k ∈ BaseSeams.exprRefIdxs b →
        k ∈ BaseSeams.exprRefIdxs e ∨ k ∈ crb.sharing.toList.flatMap BaseSeams.exprRefIdxs) := by
  obtain ⟨b', e', hnode, hne, hraw', hrefs⟩ := rawConvExpr_node raw
  cases hraw' with
  | all _ rt rb cell =>
    obtain ⟨-, hxs⟩ := Core.load_cell cell hld
    injection hxs with h1 hxs; injection hxs with h2 _
    subst h1 h2
    refine ⟨b', _, _, hnode, rt, rb, fun k hk => hrefs k ?_⟩
    simp only [BaseSeams.exprRefIdxs, List.mem_append]
    exact hk
  | share _ _ _ => exact (hne _ rfl).elim
  | var _ cell | sort _ _ _ cell | ref _ _ _ _ _ _ cell | recur _ _ _ _ _ _ cell
  | prj _ _ _ _ _ _ cell | str _ _ _ _ _ cell | nat _ _ _ _ _ _ _ cell | app _ _ cell
  | lam _ _ _ cell | letE _ _ _ cell =>
    exact (Core.load_cell_ne cell hld (by decide)).elim

private theorem rawConvExpr_not_forall_of_load {crb : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {bound : Nat}
    {e : Ixon.Expr} {kp v : SV}
    (raw : Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
      blobs h bound e kp)
    (hld : loadValue h kp = .ok v)
    (hne : ∀ xs, xs.length = 3 → v ≠ .construct Core.kexprEnum "Forall" xs) :
    ∀ d b, node crb e ≠ .all d b := by
  intro d b hnode
  obtain ⟨b', e', hnode', hneS, hraw', _⟩ := rawConvExpr_node raw
  rw [hnode] at hnode'
  subst e'
  cases hraw' with
  | all _ _ _ cell =>
    rw [Core.loadValue_enum_cell cell] at hld
    exact hne _ rfl (Except.ok.inj hld).symm

private theorem rawConvExpr_app_of_load {crb : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {bound : Nat}
    {e : Ixon.Expr} {kp fp ap : SV}
    (raw : Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
      blobs h bound e kp)
    (hld : loadValue h kp = .ok (.construct Core.kexprEnum "App" [fp, ap])) :
    ∃ b' f a, node crb e = .app f a ∧
      Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
        blobs h b' f fp ∧
      (∀ k, k ∈ BaseSeams.exprRefIdxs f →
        k ∈ BaseSeams.exprRefIdxs e ∨ k ∈ crb.sharing.toList.flatMap BaseSeams.exprRefIdxs) := by
  obtain ⟨b', e', hnode, hne, hraw', hrefs⟩ := rawConvExpr_node raw
  cases hraw' with
  | app rf _ cell =>
    obtain ⟨-, hxs⟩ := Core.load_cell cell hld
    injection hxs with h1 _
    subst h1
    refine ⟨b', _, _, hnode, rf, fun k hk => hrefs k ?_⟩
    simp only [BaseSeams.exprRefIdxs, List.mem_append]
    exact Or.inl hk
  | share _ _ _ => exact (hne _ rfl).elim
  | var _ cell | sort _ _ _ cell | ref _ _ _ _ _ _ cell | recur _ _ _ _ _ _ cell
  | prj _ _ _ _ _ _ cell | str _ _ _ _ _ cell | nat _ _ _ _ _ _ _ cell | all _ _ _ cell
  | lam _ _ _ cell | letE _ _ _ cell =>
    exact (Core.load_cell_ne cell hld (by decide)).elim

private theorem rawConvExpr_const_of_load {crb : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {bound : Nat}
    {e : Ixon.Expr} {kp ap lsp : SV}
    (raw : Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
      blobs h bound e kp)
    (hld : loadValue h kp = .ok (.construct Core.kexprEnum "Const" [ap, lsp])) :
    (∃ rIdx uIdxs d, node crb e = .ref rIdx uIdxs ∧
      crb.refs[rIdx.toNat]? = some (ixAddr d) ∧
      AddressRef h d ap ∧
      (rIdx.toNat ∈ BaseSeams.exprRefIdxs e ∨
        rIdx.toNat ∈ crb.sharing.toList.flatMap BaseSeams.exprRefIdxs)) ∨
    (∃ rIdx uIdxs d, node crb e = .recur rIdx uIdxs ∧
      recurAddrs[rIdx.toNat]? = some (ixAddr d) ∧
      AddressRef h d ap) := by
  obtain ⟨b', e', hnode, hne, hraw', hrefs⟩ := rawConvExpr_node raw
  cases hraw' with
  | ref _ href hd ra _ _ cell =>
    obtain ⟨-, hxs⟩ := Core.load_cell cell hld
    injection hxs with h1 _
    subst h1
    left
    refine ⟨_, _, _, hnode, ?_, ra, hrefs _ (by simp [BaseSeams.exprRefIdxs])⟩
    rw [← Array.getElem?_toList, href, hd]
  | recur _ hrec hd ra _ _ cell =>
    obtain ⟨-, hxs⟩ := Core.load_cell cell hld
    injection hxs with h1 _
    subst h1
    right
    exact ⟨_, _, _, hnode, hd ▸ hrec, ra⟩
  | share _ _ _ => exact (hne _ rfl).elim
  | var _ cell | sort _ _ _ cell | prj _ _ _ _ _ _ cell | str _ _ _ _ _ cell
  | nat _ _ _ _ _ _ _ cell | app _ _ cell | lam _ _ _ cell | all _ _ _ cell
  | letE _ _ _ cell =>
    exact (Core.load_cell_ne cell hld (by decide)).elim

private theorem peel_n_foralls_rawConv {crb : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} :
    ∀ (m : Nat) {n : F} {x_e r : SV} {h h' : Heap F} {cs : List (Call F)}
      {bound : Nat} {e : Ixon.Expr},
      ZMod.val n = m →
      Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
        blobs h bound e x_e →
      ObsFn Obs.W "KernelCheck::peel_n_foralls" [x_e, .field n] h r h' cs →
      h' = h ∧ ∃ b' e', peel crb m e = some e' ∧
        Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
          blobs h b' e' r ∧
        (∀ k, k ∈ BaseSeams.exprRefIdxs e' →
          k ∈ BaseSeams.exprRefIdxs e ∨ k ∈ crb.sharing.toList.flatMap BaseSeams.exprRefIdxs) := by
  intro m
  induction m with
  | zero =>
    intro n x_e r h h' cs bound e hval raw ev
    have hn0 : n = 0 := (ZMod.val_eq_zero n).mp hval
    subst hn0
    cases Obs.«KernelCheck::peel_n_foralls».obs ev with
    | n0 _ hr hh _ =>
      subst hr hh
      exact ⟨rfl, bound, e, rfl, raw, fun _ hk => Or.inl hk⟩
    | other _ _ _ _ _ hne _ _ _ _ => exact (hne rfl).elim
  | succ m ih =>
    intro n x_e r h h' cs bound e hval raw ev
    have hn0 : n ≠ 0 := by intro h0; subst h0; simp at hval
    cases Obs.«KernelCheck::peel_n_foralls».obs ev with
    | n0 hv _ _ _ => exact (hn0 (Aiur.Value.field.inj hv)).elim
    | other _ x_body _ _ v66 _ ld34 op87 ev64 _ =>
      obtain ⟨b₁, d, b, hnode, _, rb, hrefs1⟩ := rawConvExpr_forall_of_load raw ld34
      have hv66 : v66 = .field (n - 1) := by
        simp only [evalBinOp, Except.ok.injEq] at op87
        exact op87.symm
      subst hv66
      have hval' : ZMod.val (n - 1) = m := by
        have hs := Lib.val_sub_one hn0
        omega
      obtain ⟨rfl, b₂, e', hpeel, raw', hrefs2⟩ := ih hval' rb ev64
      refine ⟨rfl, b₂, e', ?_, raw', fun k hk => ?_⟩
      · simp only [peel, hnode, hpeel]
      · rcases hrefs2 k hk with hkB | hkSh
        · exact hrefs1 k (Or.inr hkB)
        · exact Or.inr hkSh

private theorem last_binder_dom_rawConv {crb : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} :
    ∀ {x r : SV} {h h' : Heap F} {cs : List (Call F)} {bound : Nat} {e : Ixon.Expr},
      Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
        blobs h bound e x →
      ObsFn Obs.W "KernelModeled::last_binder_dom" [x] h r h' cs →
      h' = h ∧ ∃ fuel b' e', lastDom crb fuel e = some e' ∧
        Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
          blobs h b' e' r ∧
        (∀ k, k ∈ BaseSeams.exprRefIdxs e' →
          k ∈ BaseSeams.exprRefIdxs e ∨ k ∈ crb.sharing.toList.flatMap BaseSeams.exprRefIdxs) := by
  have hmain : ∀ (fname : String) (args : List SV) (h : Heap F) (r : SV) (h' : Heap F)
      (cs : List (Call F)),
      ObsFn Obs.W fname args h r h' cs → fname = "KernelModeled::last_binder_dom" →
      ∀ (x : SV) (bound : Nat) (e : Ixon.Expr), args = [x] →
        Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
          blobs h bound e x →
        h' = h ∧ ∃ fuel b' e', lastDom crb fuel e = some e' ∧
          Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
            blobs h b' e' r ∧
          (∀ k, k ∈ BaseSeams.exprRefIdxs e' →
            k ∈ BaseSeams.exprRefIdxs e ∨ k ∈ crb.sharing.toList.flatMap BaseSeams.exprRefIdxs) :=
    ObsFn.strong_induction (world := Obs.W)
      (fun fname args h r h' cs => fname = "KernelModeled::last_binder_dom" →
        ∀ (x : SV) (bound : Nat) (e : Ixon.Expr), args = [x] →
          Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
            blobs h bound e x →
          h' = h ∧ ∃ fuel b' e', lastDom crb fuel e = some e' ∧
            Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
              blobs h b' e' r ∧
            (∀ k, k ∈ BaseSeams.exprRefIdxs e' →
              k ∈ BaseSeams.exprRefIdxs e ∨ k ∈ crb.sharing.toList.flatMap BaseSeams.exprRefIdxs))
      (fun fname args h r h' cs ev ih hfn x bound e hargs raw => by
        subst hfn hargs
        match Obs.«KernelModeled::last_binder_dom».obs ev with
        | .Forall (x_b := xb) (cs76 := cs76) (ld12 := ld12) (ld47 := ld47)
            (ev78 := evRec) (hc87 := hc) .. =>
          obtain ⟨b₁, d, b, hnode, _, rb, hrefs1⟩ := rawConvExpr_forall_of_load raw ld12
          obtain ⟨_, d2, b2, hnodeB, _, _, _⟩ := rawConvExpr_forall_of_load rb ld47
          have hlt : cs76.length < cs.length := by rw [hc]; simp
          obtain ⟨rfl, fuel, b₂, e', hldom, raw', hrefs2⟩ :=
            ih _ _ _ _ _ _ hlt evRec rfl xb b₁ b rfl rb
          refine ⟨rfl, fuel + 1, b₂, e', ?_, raw', fun k hk => ?_⟩
          · simp only [lastDom, hnode, hnodeB, hldom]
          · rcases hrefs2 k hk with hkB | hkSh
            · exact hrefs1 k (Or.inr hkB)
            · exact Or.inr hkSh
        | .other (ld12 := ld12) (ld47 := ld47) (hne88 := hne) (he93 := hr) (he94 := hh) .. =>
          subst hr hh
          obtain ⟨b₁, d, b, hnode, rd, rb, hrefs1⟩ := rawConvExpr_forall_of_load raw ld12
          have hnotAll : ∀ d2 b2, node crb b ≠ .all d2 b2 :=
            rawConvExpr_not_forall_of_load rb ld47 (fun xs hlen hv => hne xs hlen hv)
          refine ⟨rfl, 1, b₁, d, ?_, rd, fun k hk => hrefs1 k (Or.inl hk)⟩
          show lastDom crb (0 + 1) e = some d
          unfold lastDom
          rw [hnode]
          dsimp only
          cases hnb : node crb b <;> first | exact (hnotAll _ _ hnb).elim | rfl)
  intro x r h h' cs bound e raw ev
  exact hmain _ _ _ _ _ _ ev rfl x bound e rfl raw

private theorem spineChain_rawConv {crb : Ixon.Constant} {recurAddrs : List _root_.Address}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} :
    ∀ {e hd : SV} {ps : List SV},
      Core.SpineChain h e hd ps →
      ∀ {bound : Nat} {ex : Ixon.Expr},
        Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
          blobs h bound ex e →
        ∃ fuel b' eh, spineHead crb fuel ex = eh ∧ (∀ i, eh ≠ .share i) ∧
          Ingress.RawConvExpr crb.refs.toList recurAddrs crb.univs.toList crb.sharing.toList
            blobs h b' eh hd ∧
          (∀ k, k ∈ BaseSeams.exprRefIdxs eh →
            k ∈ BaseSeams.exprRefIdxs ex ∨ k ∈ crb.sharing.toList.flatMap BaseSeams.exprRefIdxs) := by
  intro e hd ps sc
  induction sc with
  | head _ =>
    intro bound ex raw
    obtain ⟨b', e', hnode, hneS, hraw', hrefs⟩ := rawConvExpr_node raw
    exact ⟨0, b', e', hnode, hneS, hraw', hrefs⟩
  | app ld _ ih =>
    intro bound ex raw
    obtain ⟨b₁, f, a, hnode, rf, hrefs1⟩ := rawConvExpr_app_of_load raw ld
    obtain ⟨fuel, b₂, eh, hsh, hneS, raw', hrefs2⟩ := ih rf
    refine ⟨fuel + 1, b₂, eh, ?_, hneS, raw', fun k hk => ?_⟩
    · simp only [spineHead, hnode, hsh]
    · rcases hrefs2 k hk with hkF | hkSh
      · exact hrefs1 k hkF
      · exact Or.inr hkSh

private theorem blockRecurAddrsAux_len (B : _root_.Address) :
    ∀ (k : Nat) (ms : List Ixon.MutConst),
      (Ingress.blockRecurAddrsAux B k ms).length = ms.length
  | _, [] => rfl
  | k, _ :: rest => by
    simp only [Ingress.blockRecurAddrsAux, List.length_cons, blockRecurAddrsAux_len B (k + 1) rest]

private theorem blockRecurAddrsAux_getElem? (B : _root_.Address) :
    ∀ (k : Nat) (ms : List Ixon.MutConst) (i : Nat) (m : Ixon.MutConst),
      ms[i]? = some m →
      (Ingress.blockRecurAddrsAux B k ms)[i]? =
        some (Core.projAddr (Core.Specs.Callees.memberProjInfo B (k + i) m))
  | _, [], _, _, h => by cases h
  | k, m₀ :: rest, 0, m, h => by
    have heq : m₀ = m := Option.some.inj h
    subst heq
    simp [Ingress.blockRecurAddrsAux, Core.projAddr, Core.Specs.Callees.memberProjInfo]
  | k, _ :: rest, i + 1, m, h => by
    simp only [Ingress.blockRecurAddrsAux, List.getElem?_cons_succ]
    have h1 := blockRecurAddrsAux_getElem? B (k + 1) rest i m h
    rwa [show k + 1 + i = k + (i + 1) by omega] at h1

/-- Extracts `motiveCarrierAt crb rc0 0 fuel = some (iprjAddr B 0)` and
`UsedRef E₀ rb (iprjAddr B 0)` directly from `KernelModeled::check_carriers` on slot 0's
`RawConvExpr` representation. -/
private theorem check_carriers_motiveCarrier0 {E₀ : Ixon.Env}
    {owner recAddr a0 : ByteAddr} {restO : List ByteAddr}
    {crb : Ixon.Constant} {rs : Array Ixon.MutConst} {rc0 : Ixon.Recursor}
    {blobs : List (_root_.Address × ByteArray)} {tyPtr origV rC : SV}
    {h h' : Heap F} {cs : List (Call F)} {bound : Nat}
    (hcrbE : recordOf E₀ (ixAddr recAddr) = some crb)
    (hmsR : crb.info = .muts rs)
    (hmr0 : rs[0]? = some (.recr rc0))
    (hrParams : rc0.params.toNat < 72057594037927936)
    (ha0Eq : ixAddr a0 = Core.iprjAddr (ixAddr owner) 0)
    (hrawTy : Ingress.RawConvExpr crb.refs.toList []
      crb.univs.toList crb.sharing.toList blobs h bound rc0.typ tyPtr)
    (hrepO : RepList addrListEnum AddressRef h (a0 :: restO) origV)
    (evCarriers : ObsFn Obs.W "KernelModeled::check_carriers"
      [tyPtr, .field (rc0.params.toNat : F), origV] h rC h' cs) :
    (∃ fuel, motiveCarrierAt crb rc0 0 fuel = some (Core.iprjAddr (ixAddr owner) 0)) ∧
      UsedRef E₀ (ixAddr recAddr) (Core.iprjAddr (ixAddr owner) 0) := by
  match Obs.«KernelModeled::check_carriers».obs evCarriers with
  | .run (ev20 := evPeel) (ev6 := evGo) .. =>
    have hnp_val : ZMod.val (rc0.params.toNat : F) = rc0.params.toNat :=
      ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
    obtain ⟨hhPeel, bPeel, ePeel, hpeelEq, hrawPeel, hrefsPeel⟩ :=
      peel_n_foralls_rawConv rc0.params.toNat hnp_val hrawTy evPeel
    subst hhPeel
    match Obs.«KernelModeled::check_carriers_go».obs evGo with
    | .Nil (ld12 := ldNil) .. =>
      exact absurd (Lib.rep_nil_of_load hrepO ldNil) (List.cons_ne_nil _ _)
    | .Cons (x_c := x_c) (ld12 := ld12) (ld53 := ld53) (ev103 := evLast)
        (ev90 := evSp) (ld137 := ld137) (ev180 := evEq) (heq203 := heq1) .. =>
      subst heq1
      obtain ⟨a0', _, hconsO, ha0Ref, _⟩ := Lib.rep_cons_of_load hrepO ld12
      injection hconsO with ha0Eq' _; subst ha0Eq'
      obtain ⟨bDom, d0, _, hnodePeel, hrawDom, _, hrefsDom⟩ :=
        rawConvExpr_forall_of_load hrawPeel ld53
      obtain ⟨hhLast, fuel1, bLast, eLast, hlastEq, hrawLast, hrefsLast⟩ :=
        last_binder_dom_rawConv hrawDom evLast
      subst hhLast
      obtain ⟨hd, sp, ps, htup, hchain, _, _⟩ := Core.collect_spine_chain evSp
      injection htup with h1; injection h1 with hhd _; subst hhd
      obtain ⟨fuel2, bHd, eHd, hspineEq, hneSh, hrawHd, hrefsHd⟩ :=
        spineChain_rawConv hchain hrawLast
      have hrawHd' := hrawHd.mono evSp.heap_extends (fun _ h => h)
      have ha0Sp := Bytes.repAddressRef_heapMono₂ addrTy evSp.heap_extends ha0Ref
      rcases rawConvExpr_const_of_load hrawHd' ld137 with
        ⟨rIdx, uIdxs, dC, hnodeHd, hrefAt, hdRef, hrIdxMem⟩ |
        ⟨rIdx, uIdxs, dC, _, hrecAt, hdRef⟩
      · have hcmp := (Lib.address_eq_spec evEq hdRef ha0Sp).1
        have hdEq : dC = a0 := by
          by_contra hne
          rw [ite_eq_right_iff.mpr fun hc => absurd hc hne] at hcmp
          exact absurd (Aiur.Value.field.inj hcmp) one_ne_zero
        subst hdEq
        rw [ha0Eq] at hrefAt
        have hrIdxUsed : rIdx.toNat ∈ BaseSeams.usedRefIdxs crb := by
          have hIn : rIdx.toNat ∈ BaseSeams.exprRefIdxs rc0.typ ∨
              rIdx.toNat ∈ crb.sharing.toList.flatMap BaseSeams.exprRefIdxs := by
            rcases hrIdxMem with h1 | h1
            · rcases hrefsHd _ h1 with h2 | h2
              · rcases hrefsLast _ h2 with h3 | h3
                · rcases hrefsDom _ (Or.inl h3) with h4 | h4
                  · exact hrefsPeel _ h4
                  · exact Or.inr h4
                · exact Or.inr h3
              · exact Or.inr h2
            · exact Or.inr h1
          simp only [BaseSeams.usedRefIdxs, hmsR, List.mem_append]
          rcases hIn with htyp | hsh
          · right
            refine List.mem_flatMap.mpr ⟨.recr rc0,
              Array.mem_toList_iff.mpr (Array.mem_of_getElem? hmr0), ?_⟩
            simp only [BaseSeams.mutRefIdxs, List.mem_append]
            exact Or.inl htyp
          · exact Or.inl hsh
        have husedRef : UsedRef E₀ (ixAddr recAddr) (Core.iprjAddr (ixAddr owner) 0) :=
          ⟨crb, rIdx.toNat, hcrbE, by rw [← Assembly.usedRefIdxs_eq]; exact hrIdxUsed, hrefAt⟩
        have hmot : motiveCarrierAt crb rc0 0 (max fuel1 (fuel2 + 1)) =
            some (Core.iprjAddr (ixAddr owner) 0) := by
          unfold motiveCarrierAt domOf refHeadAt
          rw [Nat.add_zero, hpeelEq]
          dsimp only [bind, Option.bind]
          rw [hnodePeel]
          dsimp only [bind, Option.bind]
          have hldMax : lastDom crb (max fuel1 (fuel2 + 1)) d0 = some eLast := by
            have hmono : ∀ {f1 f2 : Nat} {ex res : Ixon.Expr},
                lastDom crb f1 ex = some res → f1 ≤ f2 → lastDom crb f2 ex = some res := by
              intro f1
              induction f1 with
              | zero => intro _ _ _ h; cases h
              | succ f1 ih =>
                intro f2 ex res h hle
                obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, by omega⟩
                simp only [lastDom] at h ⊢
                cases hn1 : node crb ex with
                | all d b =>
                  simp only [hn1] at h ⊢
                  cases hn2 : node crb b with
                  | all _ _ =>
                    simp only [hn2] at h ⊢
                    exact ih h (by omega)
                  | _ => simp only [hn2] at h ⊢; exact h
                | _ => simp only [hn1] at h; cases h
            exact hmono hlastEq (Nat.le_max_left _ _)
          have hspMax : spineHead crb (max fuel1 (fuel2 + 1)) eLast = .ref rIdx uIdxs := by
            have hstep : spineHead crb fuel2 eLast = .ref rIdx uIdxs := by
              have hnodeId : node crb eHd = eHd := by
                unfold node
                cases hne : eHd with
                | share i => exact (hneSh i hne).elim
                | _ => rfl
              rw [hnodeId] at hnodeHd
              exact hspineEq.trans hnodeHd
            have hmonoSp : ∀ {f1 f2 : Nat} {ex : Ixon.Expr},
                spineHead crb f1 ex = .ref rIdx uIdxs → f1 ≤ f2 →
                spineHead crb f2 ex = .ref rIdx uIdxs := by
              intro f1
              induction f1 with
              | zero =>
                intro f2 ex h _
                cases f2 with
                | zero => exact h
                | succ f2' => simp only [spineHead] at h ⊢; rw [h]
              | succ f1 ih =>
                intro f2 ex h hle
                obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, by omega⟩
                simp only [spineHead] at h ⊢
                cases hn : node crb ex with
                | app f' a' => simp only [hn] at h ⊢; exact ih h (by omega)
                | _ => simp only [hn] at h ⊢; exact h
            exact hmonoSp hstep (Nat.le_trans (Nat.le_succ _) (Nat.le_max_right _ _))
          rw [hldMax]
          dsimp only [bind, Option.bind]
          rw [hspMax]
          exact hrefAt
        exact ⟨⟨max fuel1 (fuel2 + 1), hmot⟩, husedRef⟩
      · cases hrecAt

private theorem mem_append_chain_left {α : Type _} {x : α} {a b : List α} (h : x ∈ a) :
    x ∈ a ++ b := List.mem_append_left b h

private theorem mem_append_chain_right {α : Type _} {x : α} {a b : List α} (h : x ∈ b) :
    x ∈ a ++ b := List.mem_append_right a h

local macro "solve_mem_calls" h:ident : tactic =>
  `(tactic| repeat (first
    | exact $h
    | exact List.mem_cons_of_mem _ (by exact $h)
    | exact List.mem_append_left _ (by exact $h)
    | apply List.mem_cons_of_mem
    | apply List.mem_append_right))

/-- **Unconditional 0-th inductive member, `motiveCarrierAt`, and `UsedRef` extraction from
`CheckFamilyCallAt`**: any observed `KernelModeled::check_family` call on `(B, rb)` in a
collision-free bounded run with `RunStore` and `HashedRecordsStored` yields:
1. `cb.info = .muts ms`, `ms[0]? = some (.indc ind₀)`, `recordOf E₀ (iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀))`,
   and hashed `.iPrj 0` bytes of `B`;
2. `crb.info = .muts rs`, `1 < rs.size`, `∀ m ∈ rs.toList, ∃ r, m = .recr r`, `rs[0]? = some (.recr rc0)`;
3. `∃ fuel, motiveCarrierAt crb rc0 0 fuel = some (Core.iprjAddr B 0)`;
4. `UsedRef E₀ rb (Core.iprjAddr B 0)`. -/
private theorem keyOf_ne_role_of_no_address_ogc {t : RoleTable} (hchk : t.check = .ok ())
    {a : _root_.Address} (hno : ∀ ro, t.addressOf? ro ≠ some a) :
    ∀ ro : Ix.Kernel.Role, keyOf t a ≠ .role ro := by
  intro ro heq
  unfold keyOf at heq
  cases hf : t.bound.find? (fun p => p.2 == a) with
  | none => rw [hf] at heq; cases heq
  | some p =>
    rw [hf] at heq
    have hpMem : p ∈ t.bound.toList := Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hf)
    have hpSnd : p.2 = a :=
      beq_iff_eq.mp (Array.find?_some (p := fun x : Role × _root_.Address => x.2 == a) hf)
    have hpFst : p.1 = ro := Key.role.inj heq
    have hmem' : (ro, a) ∈ t.bound.toList := by
      rw [← hpFst, ← hpSnd]; exact hpMem
    exact hno ro (Claim.addressOf_eq_some_of_mem_bound hchk hmem')

private theorem assert_no_role_spec_ogc {t : RoleTable} {bAddr : _root_.Address} {lim : Option Nat}
    {rc : SV} :
    ∀ (as : List ByteAddr) {xs r : SV} {h h' : Heap F} {cs : List (Call F)},
      Claim.RCLimRep t bAddr lim h rc →
      RepList addrListEnum AddressRef h as xs →
      ObsFn Obs.W "KernelModeled::assert_no_role" [rc, xs] h r h' cs →
      ∀ a ∈ as, ∀ ro : Ix.Kernel.Role, keyOf t (ixAddr a) ≠ .role ro
  | [], _, _, _, _, _, _, _, _ => fun _ hm => nomatch hm
  | a :: rest, xs, r, h, h', cs, hrc, has, ev => by
    match Obs.«KernelModeled::assert_no_role».obs ev with
    | .Nil (ld_bolbylmd := ld) .. => cases Lib.rep_nil_of_load has ld
    | .Cons (ld_bolbylmd := ld) (ev_bpdlygwe := evIdx) (heq_qeodfzug := heq0)
        (ev_ilgjjknx := evRest) .. =>
      obtain ⟨a', rest', heq, ha, hrest⟩ := Lib.rep_cons_of_load has ld
      injection heq with h1 h2
      subst h1 h2
      obtain ⟨rfl, hres⟩ := Claim.role_index_of_lim_spec hrc ⟨a, ha, rfl⟩ evIdx
      have hno : ∀ ro, t.addressOf? ro ≠ some (ixAddr a) := by
        rcases hres with ⟨_, hn⟩ | ⟨ro, hro, _⟩
        · exact hn
        · exact absurd (Aiur.Value.field.inj (hro.symm.trans heq0)) (Core.RolesAux.roleNum_add_one_ne_zero ro)
      have hchk : t.check = .ok () := by
        obtain ⟨_, ⟨hwf, -⟩, -⟩ := hrc.cases
        exact Core.RoleClosure.check_ok_of_wf hwf
      have hhead := keyOf_ne_role_of_no_address_ogc hchk hno
      have htail := assert_no_role_spec_ogc rest hrc hrest evRest
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hhead
      · exact htail x hx'

private theorem pinnedBasis_name_is_role {ci : ConstantInfo .anon} (h : PinnedBasis ci) :
    ∃ ro : Ix.Kernel.Role, ci.name = .role ro := by
  obtain ⟨kind, hmem⟩ := h
  have hall : ∀ k : Ix.Kernel.BasisKind,
      (k.declsA : List (ConstantInfo .anon)).all (fun c => match c.name with | .role _ => true | _ => false) = true := by
    intro k; cases k <;> decide
  have h1 := List.all_eq_true.mp (hall kind) ci hmem
  cases hn : ci.name with
  | role ro => exact ⟨ro, rfl⟩
  | id _ | aux _ _ => rw [hn] at h1; cases h1

theorem checkFamilyCallAt_ind0_motiveCarrier0 {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {B rb : _root_.Address}
    (hS : LoadedReads.RunStore calls E₀)
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (hcf : CheckFamilyCallAt calls b t E₀ lim B rb) :
    ∃ (cb : Ixon.Constant) (ms : Array Ixon.MutConst) (ind₀ : Ixon.Inductive)
      (crb : Ixon.Constant) (rs : Array Ixon.MutConst) (rc0 : Ixon.Recursor) (fuel : Nat),
      B.hash.size = 32 ∧
      recordOf E₀ B = some cb ∧ cb.info = .muts ms ∧ ms[0]? = some (.indc ind₀) ∧
      Hashed calls (Ixon.serConstant ⟨.iPrj ⟨0, B⟩, #[], #[], #[], #[]⟩) ∧
      recordOf E₀ (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀)) ∧
      recordOf E₀ rb = some crb ∧ crb.info = .muts rs ∧ 1 < rs.size ∧
      (∀ m ∈ rs.toList, ∃ r, m = .recr r) ∧ rs[0]? = some (.recr rc0) ∧
      (∀ k r, rs[k]? = some (.recr r) →
        recordOf E₀ (memberAddr rb k (.recr r)) = some (memberProjection rb k (.recr r))) ∧
      (∀ ro : Ix.Kernel.Role, keyOf t (memberAddr rb 0 (.recr rc0)) ≠ .role ro) ∧
      motiveCarrierAt crb rc0 0 fuel = some (Core.iprjAddr B 0) ∧
      UsedRef E₀ rb (Core.iprjAddr B 0) := by
  obtain ⟨rc, block, recBlock, r, h, h', cs_fam, owner, recAddr, cRb0,
    hrc, hown, rfl, hrecRef, rfl, _, ev_fam, hsub_fam, hrecE0⟩ := hcf
  have hnoColl : ¬ HashConflict calls := by
    rintro ⟨x, y, hx, hy, hne, heq⟩
    exact hne (hS.hashed_inj hx hy heq)
  -- 1. Extract original inductive block `(cb, ms, ind₀)` and hashed `.iPrj 0`
  have hOrig := originalRows hbound hsub_fam hown ev_fam
  obtain ⟨bsB, cb, ms, xsOrig, _, _, _, _, _, _, _, _, hhB, hblB, hdeB, hmsB, hposMs, _,
    hallInd, hprojBHashed, _, _, _, _, _, _⟩ := hOrig
  have hBsize : (ixAddr owner).hash.size = 32 := owner.size_toArray
  obtain ⟨m0, hm0⟩ : ∃ m0, ms[0]? = some m0 :=
    ⟨ms[0], Array.getElem?_eq_getElem hposMs⟩
  obtain ⟨ind₀, rfl⟩ := hallInd m0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm0))
  have hhIprj0 : Hashed calls (Ixon.serConstant ⟨.iPrj ⟨0, ixAddr owner⟩, #[], #[], #[], #[]⟩) := by
    simpa [Core.Specs.Callees.memberProjInfo] using hprojBHashed 0 (.indc ind₀) hm0
  have hwfIprj0 : (⟨.iPrj ⟨0, ixAddr owner⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF :=
    ⟨hBsize, by change 0 < UInt64.size; decide, by simp,
      by change 0 < UInt64.size; decide, by simp,
      by change 0 < UInt64.size; decide, by simp, Ixon.bindersWireWF_empty⟩
  have hrecIprj0 : recordOf E₀ (Core.iprjAddr (ixAddr owner) 0) =
      some (memberProjection (ixAddr owner) 0 (.indc ind₀)) := by
    have hde0 := Ixon.Verify.deConstantExact_serConstant _ hwfIprj0
    have hsz0 : (Ixon.serConstant ⟨.iPrj ⟨0, ixAddr owner⟩, #[], #[], #[], #[]⟩).size < 4294967296 :=
      serConstant_iprj_size_lt_og 0 owner
    simpa [Core.iprjAddr, Core.projAddr, memberProjection] using
      Claim.recordOf_of_hashed hH hhIprj0 hsz0 hde0
  -- 2. Unwind `check_family` directly for `originals`, `family_recs`, and slot 0 `check_carriers`
  match Obs.«KernelModeled::check_family».obs ev_fam with
  | .run (v_nqyptozu := cleanV) (m_baackcuo := mRecs) (m_mgeadsnm := mLenR) (m_vkcchxkd := mAfterLenR)
      (m_xlijacmt := mGen)
      (m_hwqtkrfy := m0a) (m_ifxogjfc := m0b) (m_yhdvxgor := m0)
      (m_huvwyube := m1) (m_iqndlvvs := m2) (m_datanwab := m3)
      (v_wbotvafn := origV) (v_fjgbdzkf := recsV) (v_ctjdqvxn := nV)
      (cs_bsxxrnzi := csLoad) (cs_qxbqzfye := csRecs) (cs_nyumzbxx := csLenR) (cs_yhzkowid := csGen)
      (ev_spdgszmw := evClean) (ev_yqjbwijz := evOrder) (ev_tffdhkaf := evLoad)
      (ev601 := evLenM) (ev634 := evCntM) (ev664 := evParams)
      (ev_fhwfbkbu := evOrig) (ev_srfmazjk := evNoTR) (ev_khhwlndz := evElim)
      (ev_gewhgzoi := evChkOrig) (ev_yqufphbw := evRecs) (ev_sxtmabtd := evFlat)
      (ev_pwnldugi := evNest) (ev_wgrdxpxq := evLenF) (ev_dowjzuoi := evLt1)
      (heq_rkkyjofg := hlt1Eq) (ev_qpbvzkmv := evLenR) (heq_nogwvvze := hlenREq)
      (ev_ursqbimm := evNoRole) (ev_dhyobyei := evFirst) (hm_vjnynkbf := hAllocLvl)
      (ev_hfldupyl := evBlkLvl) (hm_mpzffpar := hAllocP)
      (ev_jklmnquz := evPeelP) (sg_amvlpzzv := sgCls) (ev_vyyljjue := evLenC)
      (ev_fjigjolm := evAux) (ev_txlftlfq := evRefs) (ev_mijgdqjt := evOwn)
      (ev_eyycsyxm := evGen) (hc1474 := hcsFam) .. =>
    have extToLoad : Heap.Extends h _ := evClean.heap_extends.trans evOrder.heap_extends
    have extToOrig : Heap.Extends h _ :=
      extToLoad.trans (evLoad.heap_extends.trans <| evLenM.heap_extends.trans <|
        evCntM.heap_extends.trans evParams.heap_extends)
    have extToRecs : Heap.Extends h _ :=
      extToOrig.trans (evOrig.heap_extends.trans <| evNoTR.heap_extends.trans <|
        evElim.heap_extends.trans evChkOrig.heap_extends)
    -- Original members list representation
    obtain ⟨-, bsB', cb', hszB', hhB', hblB', hdeB', -, -, -, -, -, -, repB'⟩ :=
      Ingress.load_verified_constant_decode_bounded
        (Bytes.repAddressRef_heapMono₂ addrTy extToLoad hown) evLoad
    have hhB'Calls : Hashed calls ⟨bsB'.toArray⟩ :=
      Core.hashed_mono (fun cl hc => hsub_fam cl (by rw [hcsFam]; solve_mem_calls hc)) hhB'
    have hcb'E : recordOf E₀ (ixAddr owner) = some cb' := by
      change recordOf E₀ (Ingress.ixAddr owner) = some cb'
      rw [← hblB']
      exact Claim.recordOf_of_hashed hH hhB'Calls (by simpa [ByteArray.size] using hszB') hdeB'
    have hcb'Eq : cb' = cb := by
      have hbytesEq : (⟨bsB'.toArray⟩ : ByteArray) = bsB :=
        hS.hashed_inj hhB'Calls hhB (hblB'.trans hblB.symm)
      rw [hbytesEq] at hdeB'
      exact Except.ok.inj (hdeB'.symm.trans hdeB)
    subst cb'
    have hcbE : recordOf E₀ (ixAddr owner) = some cb := hcb'E
    obtain ⟨_, _, _, _, _, hciB', hinfoB', -⟩ := repB'
    have hheadB' := (List.cons.inj (Aiur.Value.construct.inj hciB').2.2).1
    rw [← hheadB'] at hinfoB'
    obtain ⟨ms', hms'Eq, hrowsB'⟩ := Ingress.repConstantInfo_muts_inv hinfoB'
    have hmsEq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'Eq.symm.trans hmsB)
    subst ms'
    have hmemB' := membersRep_of_repMutConstList hrowsB'
    have hmemB6 := repList_heapMono₂ _ (fun _ _ _ _ _ p => p)
      (evLenM.heap_extends.trans <| evCntM.heap_extends.trans evParams.heap_extends) hmemB'
    obtain ⟨_, xsO, hrepO7, hnamesO⟩ :=
      Ingress.build_recur_addrs_spec hmemB6
        (Bytes.repAddressRef_heapMono₂ addrTy extToOrig hown) evOrig
    have hxsOLen : xsO.length = ms.size := by
      have := congrArg List.length hnamesO; simpa using this
    have hxsO_ne : xsO ≠ [] := by intro hnil; rw [hnil] at hxsOLen; simp at hxsOLen; omega
    obtain ⟨a0, restO, hxsO_eq⟩ := List.exists_cons_of_ne_nil hxsO_ne
    have ha0Eq : ixAddr a0 = Core.iprjAddr (ixAddr owner) 0 := by
      have h1 := congrArg (fun l => l[0]?) hnamesO
      rw [hxsO_eq] at h1
      simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_mapIdx,
        Array.getElem?_toList, hm0, Option.map_some, Option.some.injEq] at h1
      simpa [Core.iprjAddr, Core.Specs.Callees.memberProjInfo] using h1
    -- Family recursors rows via `PhysicalRows.checkedRows`
    have hRows := checkedRows hbound
      (fun cl hc => hsub_fam cl (by rw [hcsFam]; solve_mem_calls hc))
      (Bytes.repAddressRef_heapMono₂ addrTy extToRecs hrecRef) evRecs
    have extRecs15 : Heap.Extends _ _ :=
      evFlat.heap_extends.trans <| evNest.heap_extends.trans <|
      evLenF.heap_extends.trans evLt1.heap_extends
    rw [hlt1Eq] at evLt1
    rw [hlenREq] at evLenR
    have hLenRecs : ∀ (xsR : List ByteAddr),
        RepList addrListEnum AddressRef mRecs xsR recsV →
        nV = .field (xsR.length : F) := by
      intro xsR hrepR11
      have hrepR15 := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
        extRecs15 hrepR11
      have hlenR : ObsFn Obs.W (Instance.mk "Lists::length" [(Aiur.Generic.Ty.field.array 32).ptr]).symbol
          [recsV] mLenR nV mAfterLenR csLenR := by
        rw [Obs.Names.«Lists::length<&[Field; 32]>».symbol]; exact evLenR
      have hrepR15' : RepList (Instance.mk "Lists::Node" [(Aiur.Generic.Ty.field.array 32).ptr]).symbol
          AddressRef mLenR xsR recsV := by
        rw [Obs.Names.«Lists::Node<&[Field; 32]>».symbol]; exact hrepR15
      exact (Lib.Lists.length_spec hlenR hrepR15').1
    rcases hRows with hSingle | ⟨bsR, crb, rs, xsR, hhR, hblR, hdeR, hmsR, hszRs,
        hallRec, hprojRHashed, hrepR11, hxsRLen, hnamesR⟩
    · have h1 := hLenRecs [recAddr] hSingle
      rw [h1] at evLt1
      simp only [List.length_singleton, Nat.cast_one] at evLt1
      exact absurd ((Lib.less_than_fields_field evLt1).2.2.1.mp rfl) (Nat.lt_irrefl _)
    have hcrbE : recordOf E₀ (ixAddr recAddr) = some crb := by
      have hcEq : crb = cRb0 :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecE0) hhR hblR hdeR
      rw [hcEq]
      exact hrecE0
    have hnEq : nV = .field (rs.size : F) := by
      have h1 := hLenRecs xsR hrepR11
      rw [hxsRLen] at h1
      exact h1
    have hrsGt1 : 1 < rs.size := by
      rw [hnEq] at evLt1
      obtain ⟨_, _, enough, _⟩ := Lib.less_than_fields_field evLt1
      have hnt := enough.mp rfl
      have hval : ((rs.size : F)).val = rs.size :=
        ZMod.val_natCast_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus; omega)
      rw [hval] at hnt
      rw [show (1 : F).val = 1 by decide] at hnt
      exact hnt
    obtain ⟨mr0, hmr0⟩ : ∃ mr0, rs[0]? = some mr0 :=
      ⟨rs[0], Array.getElem?_eq_getElem (by omega)⟩
    obtain ⟨rc0, rfl⟩ := hallRec mr0 (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hmr0))
    have hxsR_ne : xsR ≠ [] := by intro hnil; rw [hnil] at hxsRLen; simp at hxsRLen; omega
    obtain ⟨r0, restR, hxsR_eq⟩ := List.exists_cons_of_ne_nil hxsR_ne
    have hr0Eq : ixAddr r0 =
        _root_.Address.blake3Pure (Ixon.serConstant ⟨.rPrj ⟨0, ixAddr recAddr⟩, #[], #[], #[], #[]⟩) := by
      have h1 := congrArg (fun l => l[0]?) hnamesR
      rw [hxsR_eq] at h1
      simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_mapIdx,
        Array.getElem?_toList, hmr0, Option.map_some, Option.some.injEq] at h1
      simpa [Core.projAddr, Core.Specs.Callees.memberProjInfo] using h1
    have extLvl : Heap.Extends m0a m0b := by rw [hAllocLvl]; exact Heap.Extends.snoc _ _
    have extPar : Heap.Extends m0 m1 := by rw [hAllocP]; exact Heap.Extends.snoc _ _
    have extCls : Heap.Extends m2 m3 := by
      match sgCls with
      | .n0 (he_mbothnfu := eq) .. => rw [eq]
      | .other (ev_dnmtlibl := generated) .. => exact generated.heap_extends
    have ext11_24 : Heap.Extends _ _ :=
      extRecs15.trans <| evLenR.heap_extends.trans <| evNoRole.heap_extends.trans <|
      evFirst.heap_extends.trans <| extLvl.trans <| evBlkLvl.heap_extends.trans <|
      extPar.trans <| evPeelP.heap_extends.trans <| extCls.trans <|
      evLenC.heap_extends.trans <| evAux.heap_extends.trans <| evRefs.heap_extends.trans evOwn.heap_extends
    have ext7_24 : Heap.Extends _ _ :=
      evNoTR.heap_extends.trans <| evElim.heap_extends.trans <|
      evChkOrig.heap_extends.trans <| evRecs.heap_extends.trans ext11_24
    have hrepR24 : RepList addrListEnum AddressRef mGen (r0 :: restR) recsV :=
      hxsR_eq ▸ repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext11_24 hrepR11
    have hrepO24 : RepList addrListEnum AddressRef mGen (a0 :: restO) origV :=
      hxsO_eq ▸ repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) ext7_24 hrepO7
    -- Unwind slot 0 of `check_generated_recs`
    match Obs.«KernelModeled::check_generated_recs».obs evGen with
    | .Nil (ld_bolbylmd := ldNil) .. =>
      exact absurd (Lib.rep_nil_of_load hrepR24 ldNil) (List.cons_ne_nil _ _)
    | .Cons (ld_bolbylmd := ldCons) (cs_bgubmney := csCi) (ev_gvplgghb := evCi)
        (ld_wlteqzwl := ldCi) (ev_bkzerpmv := evHdr) (hc_gtnunfxa := hcsGen) .. =>
      obtain ⟨r0', _, hconsR, hr0Ref, _⟩ := Lib.rep_cons_of_load hrepR24 ldCons
      injection hconsR with hr0Eq' _; subst hr0Eq'
      have hsubCi : ∀ cl ∈ csCi, cl ∈ calls :=
        fun cl hc => hsub_fam cl (by
          rw [hcsFam]
          have hmemGen : cl ∈ csGen := by rw [hcsGen]; solve_mem_calls hc
          solve_mem_calls hmemGen)
      obtain ⟨_, dataCi, cCi, _, hhCi, hkeyCi, hdeCi, _, _, _, hrawCi⟩ :=
        Ingress.get_ci_spec (RomBound.bounded_mono hbound hsubCi) hr0Ref evCi
      have hprojR0 : Hashed calls (Ixon.serConstant ⟨.rPrj ⟨0, ixAddr recAddr⟩, #[], #[], #[], #[]⟩) := by
        simpa [Core.Specs.Callees.memberProjInfo] using hprojRHashed 0 (.recr rc0) hmr0
      have hsameCi : dataCi = Ixon.serConstant ⟨.rPrj ⟨0, ixAddr recAddr⟩, #[], #[], #[], #[]⟩ := by
        by_contra hne
        exact hnoColl ⟨_, _, Core.hashed_mono hsubCi hhCi, hprojR0, hne, hkeyCi.trans hr0Eq⟩
      subst dataCi
      have hwfRprj0 : (⟨.rPrj ⟨0, ixAddr recAddr⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF :=
        ⟨recAddr.size_toArray, by change 0 < UInt64.size; decide, by simp,
          by change 0 < UInt64.size; decide, by simp,
          by change 0 < UInt64.size; decide, by simp, Ixon.bindersWireWF_empty⟩
      have hcCiEq : cCi = ⟨.rPrj ⟨0, ixAddr recAddr⟩, #[], #[], #[], #[]⟩ :=
        Except.ok.inj (hdeCi.symm.trans (Ixon.Verify.deConstantExact_serConstant _ hwfRprj0))
      subst cCi
      simp only [Ingress.GetCIRawResult] at hrawCi
      obtain ⟨-, _, cB, rsB, rB, vB, inCallB, keyB, deB, _, infoB, memB, actB, repB⟩ := hrawCi
      have hcBEq : cB = crb :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hcrbE)
          (Core.hashed_mono hsubCi inCallB) keyB deB
      subst cB
      have hrsBEq : rsB = rs := Ixon.ConstantInfo.muts.inj (infoB.symm.trans hmsR)
      subst rsB
      rw [show (0 : UInt64).toNat = 0 from rfl, Array.getElem?_toList, hmr0] at memB
      have hrBEq : rB = rc0 := Ixon.MutConst.recr.inj (Option.some.inj memB.symm)
      subst rB
      have hvBEq : vB = _ := Except.ok.inj (actB.symm.trans ldCi)
      subst hvBEq
      obtain ⟨_, hrParams, _, _, _, _, tyPtr, _, _, _, _, _, hshape, hrawTy, _⟩ := repB
      -- Unwind `check_generated_header` → `check_carriers`
      match Obs.«KernelModeled::check_generated_header».obs evHdr with
      | .run (hv_zoyjsilb := hshH) (ev_fwmeaddx := oEq) (ev_szazyqwh := fAddr)
          (ev_tafvrboq := tEq) (heq_zznrrnfa := rpEq) (ev_iiwjbhsh := mChk)
          (ev_fsttmrab := evCarriers) .. =>
        have hfH := (Aiur.Value.construct.inj (hshape.symm.trans hshH)).2.2
        simp only [List.cons.injEq] at hfH
        obtain ⟨_, htyH, hrpH, _⟩ := hfH
        rw [← rpEq, ← htyH, ← hrpH] at evCarriers
        have extToCarriers : Heap.Extends _ _ :=
          oEq.heap_extends.trans <| fAddr.heap_extends.trans <| tEq.heap_extends.trans mChk.heap_extends
        have hrawTyC := hrawTy.mono extToCarriers (fun _ h => h)
        have hrepOC := repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
          (evCi.heap_extends.trans extToCarriers) hrepO24
        obtain ⟨⟨fuel, hmot⟩, husedRef⟩ :=
          check_carriers_motiveCarrier0 hcrbE hmsR hmr0 hrParams ha0Eq hrawTyC hrepOC evCarriers
        have hrecMembers : ∀ k r, rs[k]? = some (.recr r) →
            recordOf E₀ (memberAddr (ixAddr recAddr) k (.recr r)) =
              some (memberProjection (ixAddr recAddr) k (.recr r)) := by
          intro k r hmk
          have hhK : Hashed calls (Ixon.serConstant ⟨.rPrj ⟨k.toUInt64, ixAddr recAddr⟩, #[], #[], #[], #[]⟩) := by
            simpa [Core.Specs.Callees.memberProjInfo] using hprojRHashed k (.recr r) hmk
          have hwfK : (⟨.rPrj ⟨k.toUInt64, ixAddr recAddr⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF :=
            ⟨recAddr.size_toArray, by change 0 < UInt64.size; decide, by simp,
              by change 0 < UInt64.size; decide, by simp,
              by change 0 < UInt64.size; decide, by simp, Ixon.bindersWireWF_empty⟩
          have hdeK := Ixon.Verify.deConstantExact_serConstant _ hwfK
          have hszK := serConstant_rprj_size_lt k.toUInt64 recAddr
          simpa [memberAddr, memberProjection] using Claim.recordOf_of_hashed hH hhK hszK hdeK
        have hnoRole0 : ∀ ro : Ix.Kernel.Role, keyOf t (memberAddr (ixAddr recAddr) 0 (.recr rc0)) ≠ .role ro := by
          have hcleanEq : cleanV = rc := role_ctx_without_axioms_eq_ogc hrc evClean
          subst cleanV
          have extToNoRole : Heap.Extends h mAfterLenR :=
            extToRecs.trans (evRecs.heap_extends.trans (extRecs15.trans evLenR.heap_extends))
          have hrepNoRole : RepList addrListEnum AddressRef mAfterLenR (r0 :: restR) recsV :=
            hxsR_eq ▸ repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
              (extRecs15.trans evLenR.heap_extends) hrepR11
          have hnr := assert_no_role_spec_ogc (r0 :: restR) (hrc.mono extToNoRole) hrepNoRole evNoRole r0
            List.mem_cons_self
          have hr0Mem : ixAddr r0 = memberAddr (ixAddr recAddr) 0 (.recr rc0) := by
            simpa [memberAddr, memberProjection] using hr0Eq
          rw [hr0Mem] at hnr
          exact hnr
        exact ⟨cb, ms, ind₀, crb, rs, rc0, fuel,
          hBsize, hcbE, hmsB, hm0, hhIprj0, hrecIprj0,
          hcrbE, hmsR, hrsGt1, hallRec, hmr0, hrecMembers, hnoRole0, hmot, husedRef⟩

/-- **Unconditional `famInj` for both typing and binding halves**: two inductive blocks `B` and
`B'` checked by `KernelModeled::check_family` against the same recursor block `rb` are equal. -/
theorem ordinary_famInj_uncond {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {B B' rb : _root_.Address}
    (hS : LoadedReads.RunStore calls E₀)
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (hcf1 : CheckFamilyCallAt calls b t E₀ lim B rb)
    (hcf2 : CheckFamilyCallAt calls b t E₀ lim B' rb) :
    B = B' := by
  have hnoColl : ¬ HashConflict calls := by
    rintro ⟨x, y, hx, hy, hne, heq⟩
    exact hne (hS.hashed_inj hx hy heq)
  obtain ⟨_, _, _, crb1, rs1, rc0_1, fuel1, hBsize1, _, _, _, hh1, _,
    hcrb1, hms1, _, _, hmr1, _, _, hmot1, _⟩ :=
    checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbound hcf1
  obtain ⟨_, _, _, crb2, rs2, rc0_2, fuel2, hBsize2, _, _, _, hh2, _,
    hcrb2, hms2, _, _, hmr2, _, _, hmot2, _⟩ :=
    checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbound hcf2
  have hcrbEq : crb1 = crb2 := Option.some.inj (hcrb1.symm.trans hcrb2)
  subst hcrbEq
  have hrsEq : rs1 = rs2 := Ixon.ConstantInfo.muts.inj (hms1.symm.trans hms2)
  subst hrsEq
  have hrcEq : rc0_1 = rc0_2 := Ixon.MutConst.recr.inj (Option.some.inj (hmr1.symm.trans hmr2))
  subst hrcEq
  have hiprjEq : Core.iprjAddr B 0 = Core.iprjAddr B' 0 :=
    motiveCarrierAt_unique hmot1 hmot2
  exact ordinary_famInj_of_iprj0 hnoColl hBsize1 hBsize2 hh1 hh2 hiprjEq

/-! ### `motiveCarrierAt` → `familyKey`, `constsResolve`, and unconditional `famFresh` -/

private theorem convExpr_tbl_mono {ecx : Ix.Kernel.Reader.ECx .anon}
    {tbl₁ tbl₂ : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))}
    (hle : ∀ (i : Nat) (v : KExpr), tbl₁[i]? = some (Except.ok v) → tbl₂[i]? = some (Except.ok v)) :
    ∀ {e : Ixon.Expr} {v : KExpr},
      Ix.Kernel.Reader.convExpr ecx tbl₁ e = .ok v →
      Ix.Kernel.Reader.convExpr ecx tbl₂ e = .ok v := by
  intro e
  induction e with
  | var _ | sort _ | ref _ _ | recur _ _ | str _ | nat _ =>
    intro v h; exact h
  | prj i f inner ih =>
    intro v h
    simp only [Ix.Kernel.Reader.convExpr, bind, Except.bind] at h ⊢
    cases hk : ecx.keyAt i with
    | error err => rw [hk] at h; cases h
    | ok k =>
      rw [hk] at h
      cases hi : Ix.Kernel.Reader.convExpr ecx tbl₁ inner with
      | error err => rw [hi] at h; cases h
      | ok vi =>
        rw [hi] at h
        rw [ih hi]
        exact h
  | app f a ihf iha =>
    intro v h
    simp only [Ix.Kernel.Reader.convExpr, bind, Except.bind] at h ⊢
    cases hf : Ix.Kernel.Reader.convExpr ecx tbl₁ f with
    | error err => rw [hf] at h; cases h
    | ok vf =>
      rw [hf] at h
      cases ha : Ix.Kernel.Reader.convExpr ecx tbl₁ a with
      | error err => rw [ha] at h; cases h
      | ok va =>
        rw [ha] at h
        rw [ihf hf, iha ha]
        exact h
  | lam t b iht ihb =>
    intro v h
    simp only [Ix.Kernel.Reader.convExpr, bind, Except.bind] at h ⊢
    cases ht : Ix.Kernel.Reader.convExpr ecx tbl₁ t with
    | error err => rw [ht] at h; cases h
    | ok vt =>
      rw [ht] at h
      cases hb : Ix.Kernel.Reader.convExpr ecx tbl₁ b with
      | error err => rw [hb] at h; cases h
      | ok vb =>
        rw [hb] at h
        rw [iht ht, ihb hb]
        exact h
  | all t b iht ihb =>
    intro v h
    simp only [Ix.Kernel.Reader.convExpr, bind, Except.bind] at h ⊢
    cases ht : Ix.Kernel.Reader.convExpr ecx tbl₁ t with
    | error err => rw [ht] at h; cases h
    | ok vt =>
      rw [ht] at h
      cases hb : Ix.Kernel.Reader.convExpr ecx tbl₁ b with
      | error err => rw [hb] at h; cases h
      | ok vb =>
        rw [hb] at h
        rw [iht ht, ihb hb]
        exact h
  | letE nd md t val b iht ihv ihb =>
    intro v h
    simp only [Ix.Kernel.Reader.convExpr, bind, Except.bind] at h ⊢
    cases ht : Ix.Kernel.Reader.convExpr ecx tbl₁ t with
    | error err => rw [ht] at h; cases h
    | ok vt =>
      rw [ht] at h
      cases hv : Ix.Kernel.Reader.convExpr ecx tbl₁ val with
      | error err => rw [hv] at h; cases h
      | ok vv =>
        rw [hv] at h
        cases hb : Ix.Kernel.Reader.convExpr ecx tbl₁ b with
        | error err => rw [hb] at h; cases h
        | ok vb =>
          rw [hb] at h
          rw [iht ht, ihv hv, ihb hb]
          exact h
  | share i =>
    intro v h
    simp only [Ix.Kernel.Reader.convExpr] at h ⊢
    cases hget : tbl₁[i.toNat]? with
    | none => rw [hget] at h; cases h
    | some r =>
      rw [hget] at h
      cases r with
      | error err => cases h
      | ok rv =>
        have hEq : rv = v := Except.ok.inj h
        subst hEq
        rw [hle i.toNat rv hget]

private theorem memberReader_tbl_ok (cx : Ix.Kernel.Reader.Ctx .anon) (src : Ixon.Constant)
    (param : Nat → LevelParam) (self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Key .anon))) :
    let m := Ix.Kernel.Reader.MemberReader.mk' cx src param self
    ∀ (i : Nat) (v : KExpr), m.tbl[i]? = some (Except.ok v) →
      ∃ s, src.sharing[i]? = some s ∧ Ix.Kernel.Reader.convExpr m.ecx m.tbl s = .ok v ∧
        (∀ j, s = .share j → j.toNat < i) := by
  let ecx : Ix.Kernel.Reader.ECx .anon := ⟨cx, src, src.univs.map (Ix.Kernel.Reader.convUniv param), self⟩
  have hfold : ∀ (xs pref : List Ixon.Expr)
      (acc : Array (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CExpr .anon))),
      acc.size = pref.length →
      (∀ (i : Nat) (v : KExpr), acc[i]? = some (Except.ok v) →
        ∃ s, pref[i]? = some s ∧ Ix.Kernel.Reader.convExpr ecx acc s = .ok v ∧
          (∀ j, s = .share j → j.toNat < i)) →
      let res := Ingress.buildShareTblGo ecx acc xs
      res.size = (pref ++ xs).length ∧
      ∀ (i : Nat) (v : KExpr), res[i]? = some (Except.ok v) →
        ∃ s, (pref ++ xs)[i]? = some s ∧ Ix.Kernel.Reader.convExpr ecx res s = .ok v ∧
          (∀ j, s = .share j → j.toNat < i) := by
    intro xs
    induction xs with
    | nil =>
      intro pref acc hsz hinv
      simpa [Ingress.buildShareTblGo] using ⟨hsz, hinv⟩
    | cons x xs ih =>
      intro pref acc hsz hinv
      have hpush_mono : ∀ (i : Nat) (v : KExpr), acc[i]? = some (Except.ok v) →
          (acc.push (Ix.Kernel.Reader.convExpr ecx acc x))[i]? = some (Except.ok v) := by
        intro i v hi
        have hlt : i < acc.size := (Array.getElem?_eq_some_iff.mp hi).1
        rw [Array.getElem?_push, ite_eq_right (by omega : i ≠ acc.size)]
        exact hi
      have hnext := ih (pref ++ [x]) (acc.push (Ix.Kernel.Reader.convExpr ecx acc x))
        (by simp [hsz]) (fun i v hi => by
          rw [Array.getElem?_push] at hi
          by_cases heq : i = acc.size
          · subst heq
            rw [ite_eq_left rfl] at hi
            have hhi := Option.some.inj hi
            refine ⟨x, ?_, convExpr_tbl_mono hpush_mono hhi, ?_⟩
            · rw [List.getElem?_append_right (by omega : pref.length ≤ acc.size)]
              simp [hsz]
            · intro j hj
              subst hj
              simp only [Ix.Kernel.Reader.convExpr] at hhi
              cases hget : acc[j.toNat]? with
              | none => rw [hget] at hhi; cases hhi
              | some _ => exact (Array.getElem?_eq_some_iff.mp hget).1
          · rw [ite_eq_right heq] at hi
            have hlt : i < acc.size := (Array.getElem?_eq_some_iff.mp hi).1
            obtain ⟨s, hs, hcv, hsh⟩ := hinv i v hi
            have hltP : i < pref.length := hsz ▸ hlt
            refine ⟨s, ?_, convExpr_tbl_mono hpush_mono hcv, hsh⟩
            rwa [List.getElem?_append_left hltP])
      simpa [Ingress.buildShareTblGo, List.append_assoc] using hnext
  have ⟨hecx, htbl⟩ := Ingress.memberReader_mk'_eq cx src param self
  dsimp only
  rw [hecx, htbl]
  obtain ⟨_, hres⟩ := hfold src.sharing.toList [] #[]
    (by simp) (fun i v hi => by simp at hi)
  intro i v hi
  obtain ⟨s, hs, hcv, hsh⟩ := hres i v hi
  exact ⟨s, by simpa [Array.getElem?_toList] using hs, hcv, hsh⟩

private theorem exprReader_unshare {t : RoleTable} {blob : _root_.Address → Option ByteArray}
    {src : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Key .anon))} :
    ∀ (n : Nat) {e : Ixon.Expr} {v : KExpr},
      (exprReader t blob src param self).read e = .ok v →
      (exprReader t blob src param self).read (unshare src n e) = .ok v ∧
      (∀ i, e = .share i → i.toNat < n → ∀ j, unshare src n e ≠ .share j) ∧
      ((∀ i, e ≠ .share i) → ∀ j, unshare src n e ≠ .share j) := by
  intro n
  induction n with
  | zero =>
    intro e v h
    refine ⟨h, fun i _ hlt => by omega, fun hne j hEq => hne j hEq⟩
  | succ n ih =>
    intro e v h
    cases e with
    | share i =>
      simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr] at h
      cases hget : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) src param self).tbl[i.toNat]? with
      | none => rw [hget] at h; cases h
      | some r =>
        rw [hget] at h
        cases r with
        | error _ => cases h
        | ok rv =>
          have hEq : rv = v := Except.ok.inj h
          subst hEq
          obtain ⟨s, hs, hcv, hsh⟩ := memberReader_tbl_ok (readCtx t blob) src param self i.toNat rv hget
          have ⟨hr1, hr2, hr3⟩ := ih (e := s) hcv
          refine ⟨by simpa [unshare, hs] using hr1, ?_, fun hne => (hne i rfl).elim⟩
          intro i' hi' hlt j
          cases hi'
          simp only [unshare, hs]
          cases s with
          | share k =>
            have hklt : k.toNat < i.toNat := hsh k rfl
            exact hr2 k rfl (by omega) j
          | _ => exact hr3 (by intro k hk; cases hk) j
    | var _ | sort _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _
    | lam _ _ | all _ _ | letE _ _ _ _ _ =>
      refine ⟨h, (fun _ hbad => by cases hbad), (fun _ _ hbad => by cases hbad)⟩

private theorem exprReader_node {t : RoleTable} {blob : _root_.Address → Option ByteArray}
    {src : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Key .anon))}
    {e : Ixon.Expr} {v : KExpr}
    (h : (exprReader t blob src param self).read e = .ok v) :
    (exprReader t blob src param self).read (node src e) = .ok v ∧
    ∀ j, node src e ≠ .share j := by
  have ⟨hr1, hr2, hr3⟩ := exprReader_unshare (src.sharing.size + 1) h
  refine ⟨hr1, ?_⟩
  cases e with
  | share i =>
    simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr] at h
    cases hget : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) src param self).tbl[i.toNat]? with
    | none => rw [hget] at h; cases h
    | some r =>
      rw [hget] at h
      cases r with
      | error _ => cases h
      | ok rv =>
        have hEq : rv = v := Except.ok.inj h
        subst hEq
        obtain ⟨_, hs, _, _⟩ := memberReader_tbl_ok (readCtx t blob) src param self i.toNat rv hget
        have hlt : i.toNat < src.sharing.size := (Array.getElem?_eq_some_iff.mp hs).1
        exact hr2 i rfl (by omega)
  | _ => exact hr3 (by intro k hk; cases hk)

private theorem exprReader_peel {t : RoleTable} {blob : _root_.Address → Option ByteArray}
    {src : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Key .anon))} :
    ∀ (m : Nat) {e e' : Ixon.Expr} {v : KExpr},
      peel src m e = some e' →
      (exprReader t blob src param self).read e = .ok v →
      ∃ bs v', v.stripPis m = some (bs, v') ∧
        (exprReader t blob src param self).read e' = .ok v' := by
  intro m
  induction m with
  | zero =>
    intro e e' v hp hr
    cases hp
    exact ⟨[], v, rfl, hr⟩
  | succ m ih =>
    intro e e' v hp hr
    have hrn := (exprReader_node hr).1
    simp only [peel] at hp
    cases hn : node src e with
    | all d b =>
      rw [hn] at hp hrn
      simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
        bind, Except.bind, pure, Except.pure] at hrn
      cases hd : Ix.Kernel.Reader.convExpr _ _ d with
      | error _ => rw [hd] at hrn; cases hrn
      | ok vd =>
        rw [hd] at hrn
        cases hb : Ix.Kernel.Reader.convExpr _ _ b with
        | error _ => rw [hb] at hrn; cases hrn
        | ok vb =>
          rw [hb] at hrn
          have hv : v = .forallE vd vb BinderMeta.leanNever := (Except.ok.inj hrn).symm
          subst hv
          obtain ⟨bs, v', hsp, hre'⟩ := ih hp hb
          exact ⟨(vd, BinderMeta.leanNever) :: bs, v', by simp [Expr.stripPis, hsp], hre'⟩
    | _ => rw [hn] at hp; cases hp

private theorem exprReader_not_forall_of_nonAll {t : RoleTable} {blob : _root_.Address → Option ByteArray}
    {src : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Key .anon))}
    {ex : Ixon.Expr} {t' b' : KExpr} {m' : BinderMeta}
    (hneAll : ∀ d b, ex ≠ .all d b) (hneShare : ∀ j, ex ≠ .share j)
    (h : (exprReader t blob src param self).read ex = .ok (.forallE t' b' m')) : False := by
  cases ex with
  | all d b => exact hneAll d b rfl
  | share j => exact hneShare j rfl
  | var i =>
    simp only [Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
      pure, Except.pure, Expr.mkBvar] at h
    split at h <;> simp [Expr.bvarPool] at h
  | sort u =>
    simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
      bind, Except.bind, pure, Except.pure] at h
    cases hl : Ix.Kernel.Reader.ECx.level _ u with
    | error _ => rw [hl] at h; cases h
    | ok _ => rw [hl] at h; cases h
  | ref i us =>
    simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
      bind, Except.bind, pure, Except.pure] at h
    cases hk : Ix.Kernel.Reader.ECx.keyAt _ i with
    | error _ => rw [hk] at h; cases h
    | ok _ =>
      rw [hk] at h
      cases hl : Ix.Kernel.Reader.ECx.levels _ us with
      | error _ => rw [hl] at h; cases h
      | ok _ => rw [hl] at h; cases h
  | recur i us =>
    simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
      bind, Except.bind, pure, Except.pure] at h
    cases hs : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t blob) src param self).ecx.self i.toNat with
    | none => rw [hs] at h; cases h
    | some mk =>
      rw [hs] at h
      cases mk with
      | error _ => cases h
      | ok _ =>
        cases hl : Ix.Kernel.Reader.ECx.levels _ us with
        | error _ => rw [hl] at h; cases h
        | ok _ => rw [hl] at h; cases h
  | prj i f inner =>
    simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
      bind, Except.bind, pure, Except.pure] at h
    cases hk : Ix.Kernel.Reader.ECx.keyAt _ i with
    | error _ => rw [hk] at h; cases h
    | ok _ =>
      rw [hk] at h
      cases hi : Ix.Kernel.Reader.convExpr _ _ inner with
      | error _ => rw [hi] at h; cases h
      | ok _ => rw [hi] at h; cases h
  | str i =>
    simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
      bind, Except.bind, pure, Except.pure] at h
    cases hb : Ix.Kernel.Reader.ECx.blobAt _ i with
    | error _ => rw [hb] at h; cases h
    | ok bs =>
      rw [hb] at h
      dsimp only at h
      cases hs : String.fromUTF8? bs with
      | none => rw [hs] at h; cases h
      | some _ => rw [hs] at h; cases h
  | nat i =>
    simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
      bind, Except.bind, pure, Except.pure] at h
    cases hn : Ix.Kernel.Reader.ECx.natAt _ i with
    | error _ => rw [hn] at h; cases h
    | ok _ => rw [hn] at h; cases h
  | app f a =>
    simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
      bind, Except.bind, pure, Except.pure] at h
    cases hf : Ix.Kernel.Reader.convExpr _ _ f with
    | error _ => rw [hf] at h; cases h
    | ok _ =>
      rw [hf] at h
      cases ha : Ix.Kernel.Reader.convExpr _ _ a with
      | error _ => rw [ha] at h; cases h
      | ok _ => rw [ha] at h; cases h
  | lam d b =>
    simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
      bind, Except.bind, pure, Except.pure] at h
    cases hd : Ix.Kernel.Reader.convExpr _ _ d with
    | error _ => rw [hd] at h; cases h
    | ok _ =>
      rw [hd] at h
      cases hb : Ix.Kernel.Reader.convExpr _ _ b with
      | error _ => rw [hb] at h; cases h
      | ok _ => rw [hb] at h; cases h
  | letE _ _ d val b =>
    simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
      bind, Except.bind, pure, Except.pure] at h
    cases hd : Ix.Kernel.Reader.convExpr _ _ d with
    | error _ => rw [hd] at h; cases h
    | ok _ =>
      rw [hd] at h
      cases hv : Ix.Kernel.Reader.convExpr _ _ val with
      | error _ => rw [hv] at h; cases h
      | ok _ =>
        rw [hv] at h
        cases hb : Ix.Kernel.Reader.convExpr _ _ b with
        | error _ => rw [hb] at h; cases h
        | ok _ => rw [hb] at h; cases h

private theorem exprReader_lastDom {t : RoleTable} {blob : _root_.Address → Option ByteArray}
    {src : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Key .anon))} :
    ∀ (fuel : Nat) {e d : Ixon.Expr} {v : KExpr},
      lastDom src fuel e = some d →
      (exprReader t blob src param self).read e = .ok v →
      ∃ dv, lastBinderDom v = some dv ∧
        (exprReader t blob src param self).read d = .ok dv := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ fuel ih =>
    intro e d v hl hr
    have hrn := (exprReader_node hr).1
    simp only [lastDom] at hl
    cases hn : node src e with
    | all d0 b0 =>
      rw [hn] at hl hrn
      simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
        bind, Except.bind, pure, Except.pure] at hrn
      cases hd : Ix.Kernel.Reader.convExpr _ _ d0 with
      | error _ => rw [hd] at hrn; cases hrn
      | ok vd =>
        rw [hd] at hrn
        cases hb : Ix.Kernel.Reader.convExpr _ _ b0 with
        | error _ => rw [hb] at hrn; cases hrn
        | ok vb =>
          rw [hb] at hrn
          have hv : v = .forallE vd vb BinderMeta.leanNever := (Except.ok.inj hrn).symm
          subst hv
          have ⟨hbn, hbnNeShare⟩ :=
            exprReader_node (t := t) (blob := blob) (src := src) (param := param) (self := self) hb
          cases hnb : node src b0 with
          | all d1 b1 =>
            dsimp only at hl
            rw [hnb] at hl hbn
            simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
              bind, Except.bind, pure, Except.pure] at hbn
            cases hd1 : Ix.Kernel.Reader.convExpr _ _ d1 with
            | error _ => rw [hd1] at hbn; cases hbn
            | ok vd1 =>
              rw [hd1] at hbn
              cases hb1 : Ix.Kernel.Reader.convExpr _ _ b1 with
              | error _ => rw [hb1] at hbn; cases hbn
              | ok vb1 =>
                rw [hb1] at hbn
                have hvb : vb = .forallE vd1 vb1 BinderMeta.leanNever := (Except.ok.inj hbn).symm
                obtain ⟨dv, hlb, hrd⟩ := ih hl hb
                rw [hvb] at hlb ⊢
                exact ⟨dv, by simpa [lastBinderDom] using hlb, hrd⟩
          | share j =>
            exact (hbnNeShare j hnb).elim
          | var _ | sort _ | ref _ _ | recur _ _ | prj _ _ _ | str _ | nat _ | app _ _
          | lam _ _ | letE _ _ _ _ _ =>
            dsimp only at hl
            rw [hnb] at hl
            have hdEq : d0 = d := Option.some.inj hl
            subst hdEq
            refine ⟨vd, ?_, hd⟩
            cases hvb : vb with
            | forallE t' b' m' =>
              rw [hvb] at hbn
              exact (exprReader_not_forall_of_nonAll
                (fun _ _ hbad => by rw [hnb] at hbad; cases hbad)
                hbnNeShare hbn).elim
            | _ => rfl
    | _ => rw [hn] at hl; cases hl

private theorem exprReader_spineHead {t : RoleTable} {blob : _root_.Address → Option ByteArray}
    {src : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Key .anon))} :
    ∀ (fuel : Nat) {e : Ixon.Expr} {v : KExpr},
      (exprReader t blob src param self).read e = .ok v →
      ∃ vh args, v = Expr.mkAppN vh args ∧
        (exprReader t blob src param self).read (spineHead src fuel e) = .ok vh := by
  intro fuel
  induction fuel with
  | zero =>
    intro e v hr
    exact ⟨v, [], rfl, (exprReader_node hr).1⟩
  | succ fuel ih =>
    intro e v hr
    have hrn := (exprReader_node hr).1
    simp only [spineHead]
    cases hn : node src e with
    | app f a =>
      rw [hn] at hrn
      simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
        bind, Except.bind, pure, Except.pure] at hrn
      cases hf : Ix.Kernel.Reader.convExpr _ _ f with
      | error _ => rw [hf] at hrn; cases hrn
      | ok vf =>
        rw [hf] at hrn
        cases ha : Ix.Kernel.Reader.convExpr _ _ a with
        | error _ => rw [ha] at hrn; cases hrn
        | ok va =>
          rw [ha] at hrn
          have hv : v = .app vf va := (Except.ok.inj hrn).symm
          subst hv
          obtain ⟨vh, args, hvf, hrh⟩ := ih hf
          have hsnoc : ∀ (f' : KExpr) (xs : List KExpr) (x : KExpr),
              Expr.mkAppN f' (xs ++ [x]) = .app (Expr.mkAppN f' xs) x := by
            intro f' xs
            induction xs generalizing f' with
            | nil => intro _; rfl
            | cons y ys ihy => intro x; exact ihy (.app f' y) x
          refine ⟨vh, args ++ [va], ?_, hrh⟩
          rw [hsnoc, ← hvf]
    | _ =>
      rw [hn] at hrn
      exact ⟨v, [], rfl, hrn⟩

/-- Connects `Binding.FamilyOf.motiveCarrierAt crb rc 0 fuel = some a` directly to
`IxVM.Consistency.familyKey rc ty = some (keyOf t a)` for any successful `exprReader` reading
of `rc.typ`. -/
theorem familyKey_of_motiveCarrierAt {t : RoleTable} {blob : _root_.Address → Option ByteArray}
    {crb : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Key .anon))}
    {rc : Ixon.Recursor} {fuel : Nat} {a : _root_.Address} {ty : KExpr}
    (ht : t.check = .ok ())
    (hmot : motiveCarrierAt crb rc 0 fuel = some a)
    (hread : (exprReader t blob crb param self).read rc.typ = .ok ty) :
    familyKey rc ty = some (keyOf t a) := by
  unfold motiveCarrierAt at hmot
  rw [Nat.add_zero] at hmot
  cases hpeel : peel crb rc.params.toNat rc.typ with
  | none => simp [hpeel] at hmot
  | some e1 =>
    rw [hpeel] at hmot
    dsimp only [bind, Option.bind] at hmot
    cases hdom : domOf crb e1 with
    | none => simp [hdom] at hmot
    | some dm =>
      rw [hdom] at hmot
      dsimp only [bind, Option.bind] at hmot
      cases hlast : lastDom crb fuel dm with
      | none => simp [hlast] at hmot
      | some dl =>
        rw [hlast] at hmot
        dsimp only [bind, Option.bind] at hmot
        obtain ⟨bs, v1, hstrip, hrv1⟩ := exprReader_peel rc.params.toNat hpeel hread
        have hrv1n := (exprReader_node hrv1).1
        unfold domOf at hdom
        cases hne1 : node crb e1 with
        | all d1 b1 =>
          rw [hne1] at hdom hrv1n
          have hdmEq : d1 = dm := Option.some.inj hdom
          subst hdmEq
          simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
            bind, Except.bind, pure, Except.pure] at hrv1n
          cases hd1 : Ix.Kernel.Reader.convExpr _ _ d1 with
          | error _ => rw [hd1] at hrv1n; cases hrv1n
          | ok vd1 =>
            rw [hd1] at hrv1n
            cases hb1 : Ix.Kernel.Reader.convExpr _ _ b1 with
            | error _ => rw [hb1] at hrv1n; cases hrv1n
            | ok vb1 =>
              rw [hb1] at hrv1n
              have hv1 : v1 = .forallE vd1 vb1 BinderMeta.leanNever := (Except.ok.inj hrv1n).symm
              subst hv1
              obtain ⟨vdl, hlb, hrvdl⟩ := exprReader_lastDom fuel hlast hd1
              obtain ⟨vh, args, hvdlEq, hrvh⟩ := exprReader_spineHead fuel hrvdl
              unfold refHeadAt at hmot
              cases hsp : spineHead crb fuel dl with
              | ref rIdx uIdxs =>
                rw [hsp] at hmot hrvh
                dsimp only at hmot
                have ⟨hecx, _⟩ := Ingress.memberReader_mk'_eq (readCtx t blob) crb param self
                simp only [exprReader, Ix.Kernel.Reader.MemberReader.read, Ix.Kernel.Reader.convExpr,
                  Ix.Kernel.Reader.ECx.keyAt, bind, Except.bind, pure, Except.pure] at hrvh
                rw [hecx] at hrvh
                dsimp only at hrvh
                rw [hmot] at hrvh
                dsimp only at hrvh
                have hkeyAt : (readCtx t blob).keyAt a = .ok (keyOf t a) :=
                  IxVM.Consistency.readCtx_keyAt ht blob a
                rw [hkeyAt] at hrvh
                dsimp only at hrvh
                cases hus : Ix.Kernel.Reader.ECx.levels _ uIdxs with
                | error _ => rw [hus] at hrvh; cases hrvh
                | ok ls =>
                  rw [hus] at hrvh
                  have hvh : vh = .const (keyOf t a) ls := (Except.ok.inj hrvh).symm
                  subst hvh
                  unfold familyKey binderDom headKey
                  rw [hstrip]
                  simp only [Option.bind_some, hlb, hvdlEq, Expr.getAppFn_mkAppN, Expr.getAppFn]
              | _ => rw [hsp] at hmot; cases hmot
        | _ => rw [hne1] at hdom; cases hdom

private def spineKeysOg : KExpr → List KKey
  | .const k _ => [k]
  | .app f _ => spineKeysOg f
  | _ => []

private def binderKeysOg : KExpr → List KKey
  | .forallE d b _ => spineKeysOg d ++ binderKeysOg b
  | _ => []

private def motiveKeysOg : KExpr → List KKey
  | .forallE d b _ => binderKeysOg d ++ motiveKeysOg b
  | _ => []

private theorem spineKeysOg_ann {ann raw : KExpr} (a : Annotates ann raw) :
    spineKeysOg raw ⊆ spineKeysOg ann := by
  induction a with
  | app _ _ ih _ => exact ih
  | const => exact fun _ h => h
  | _ => simp [spineKeysOg]

private theorem binderKeysOg_ann {ann raw : KExpr} (a : Annotates ann raw) :
    binderKeysOg raw ⊆ binderKeysOg ann := by
  induction a with
  | forallE d _ _ ih =>
    intro k hk
    exact List.mem_append.mpr ((List.mem_append.mp hk).imp (fun h => spineKeysOg_ann d h) (fun h => ih h))
  | _ => simp [binderKeysOg]

private theorem motiveKeysOg_ann {ann raw : KExpr} (a : Annotates ann raw) :
    motiveKeysOg raw ⊆ motiveKeysOg ann := by
  induction a with
  | forallE d _ _ ih =>
    intro k hk
    exact List.mem_append.mpr ((List.mem_append.mp hk).imp (fun h => binderKeysOg_ann d h) (fun h => ih h))
  | _ => simp [motiveKeysOg]

private theorem spineKeysOg_resolve {env : Env .anon} :
    ∀ {e : KExpr} {k : KKey}, k ∈ spineKeysOg e → e.constsResolve env = true →
      (env.find? k).isSome = true
  | .const k' _, k, hk, hr => by
    simp only [spineKeysOg, List.mem_singleton] at hk
    subst hk
    simpa [Expr.constsResolve] using hr
  | .app f a, k, hk, hr => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    exact spineKeysOg_resolve (e := f) hk hr.1
  | .bvar _, _, hk, _ | .fvar _ _, _, hk, _ | .sort _, _, hk, _ | .lit _, _, hk, _
  | .lam _ _ _, _, hk, _ | .forallE _ _ _, _, hk, _ | .letE _ _ _ _, _, hk, _
  | .proj _ _ _, _, hk, _ => by simp [spineKeysOg] at hk

private theorem binderKeysOg_resolve {env : Env .anon} :
    ∀ {e : KExpr} {k : KKey}, k ∈ binderKeysOg e → e.constsResolve env = true →
      (env.find? k).isSome = true
  | .forallE d b _, k, hk, hr => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rcases List.mem_append.mp hk with h1 | h2
    · exact spineKeysOg_resolve h1 hr.1
    · exact binderKeysOg_resolve h2 hr.2
  | .bvar _, _, hk, _ | .fvar _ _, _, hk, _ | .sort _, _, hk, _ | .const _ _, _, hk, _
  | .lit _, _, hk, _ | .app _ _, _, hk, _ | .lam _ _ _, _, hk, _ | .letE _ _ _ _, _, hk, _
  | .proj _ _ _, _, hk, _ => by simp [binderKeysOg] at hk

private theorem motiveKeysOg_resolve {env : Env .anon} :
    ∀ {e : KExpr} {k : KKey}, k ∈ motiveKeysOg e → e.constsResolve env = true →
      (env.find? k).isSome = true
  | .forallE d b _, k, hk, hr => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at hr
    rcases List.mem_append.mp hk with h1 | h2
    · exact binderKeysOg_resolve h1 hr.1
    · exact motiveKeysOg_resolve h2 hr.2
  | .bvar _, _, hk, _ | .fvar _ _, _, hk, _ | .sort _, _, hk, _ | .const _ _, _, hk, _
  | .lit _, _, hk, _ | .app _ _, _, hk, _ | .lam _ _ _, _, hk, _ | .letE _ _ _ _, _, hk, _
  | .proj _ _ _, _, hk, _ => by simp [motiveKeysOg] at hk

private theorem familyKey_mem_motiveKeysOg {rc : Ixon.Recursor} {raw : KExpr} {k : KKey}
    (hfk : familyKey rc raw = some k) : k ∈ motiveKeysOg raw := by
  have hspine : ∀ e : KExpr, spineKeysOg e = (headKey e).toList := by
    intro e; induction e with | app f _ ih _ => exact ih | _ => rfl
  have hlast : ∀ {e d : KExpr}, lastBinderDom e = some d → k ∈ spineKeysOg d → k ∈ binderKeysOg e := by
    intro e
    induction e with
    | forallE dom b _ _ ih =>
      intro d hl hk
      cases b <;> first
        | exact List.mem_append_right _ (ih hl hk)
        | exact List.mem_append_left _ ((Option.some.inj hl).symm ▸ hk)
    | _ => intro _ hl; cases hl
  have hstrip : ∀ {n : Nat} {e d b : KExpr} {m : BinderMeta} {bs : List (KExpr × BinderMeta)},
      e.stripPis n = some (bs, .forallE d b m) → k ∈ binderKeysOg d → k ∈ motiveKeysOg e := by
    intro n
    induction n with
    | zero =>
      intro e d b m bs hs hk
      have he : e = .forallE d b m := (Prod.mk.inj (Option.some.inj hs)).2
      rw [he]; exact List.mem_append_left _ hk
    | succ n ih =>
      intro e d b m bs hs hk
      cases e with
      | forallE dom body _ =>
        cases hsub : body.stripPis n with
        | none => simp [Expr.stripPis, hsub] at hs
        | some p =>
          obtain ⟨bs', b'⟩ := p
          rw [Expr.stripPis, hsub] at hs
          have hp : b' = .forallE d b m := (Prod.mk.inj (Option.some.inj hs)).2
          subst hp
          exact List.mem_append_right _ (ih hsub hk)
      | _ => cases hs
  unfold familyKey binderDom at hfk
  cases hs : raw.stripPis rc.params.toNat with
  | none => rw [hs] at hfk; cases hfk
  | some p =>
    obtain ⟨bs, body⟩ := p
    rw [hs] at hfk
    cases body with
    | forallE d b bm =>
      cases hl : lastBinderDom d with
      | none => simp [hl] at hfk
      | some z =>
        have hk : headKey z = some k := by simpa [hl] using hfk
        exact hstrip hs (hlast hl (by simp [hspine, hk]))
    | _ => simp at hfk

/-- **Unconditional `famFresh` for both typing and binding halves**: if an inductive block `B`
has at least one constant address not yet stored in `env`, then no recursor constant address of
any recursor block `rb` checked against `B` by `KernelModeled::check_family` can already be
stored in `env`. -/
theorem ordinary_famFresh_uncond {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ R : Ixon.Env} {env : Env .anon} {lim : Option Nat} {B rb : _root_.Address}
    (hS : LoadedReads.RunStore calls E₀)
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (hcf : CheckFamilyCallAt calls b t E₀ lim B rb)
    (hinv : UniformEnvInv.{u} t env)
    (hagree : StoresAgree R E₀)
    (hwhole : ∀ (E : Ixon.Env), StoresAgree R E →
      ∀ (a B' : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (env.find? (keyOf t a)).isSome = true → recordOf E a = some c →
        Ix.Cert.ownerOf a c = B' → B' ≠ a → recordOf E B' = some cb → cb.info = .muts ms →
        BlockStored t env B' ms)
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (recordOf R) (fun x => R.blobs.get? x) a ci)
    (hB_notStored : ∀ cb, recordOf E₀ B = some cb → ∃ y, ConstAddrOf B cb y ∧ ¬ StoredAt t env y)
    {crb : Ixon.Constant} {x : _root_.Address}
    (hcrb : recordOf E₀ rb = some crb) (hx : ConstAddrOf rb crb x) :
    ¬ StoredAt t env x := by
  intro hstX
  obtain ⟨cb, ms, ind₀, crb', rs, rc0, fuel, _, hcbE, hmsB, hm0, _, hrecIprj0,
    hcrbE, hmsR, hrsGt1, hallRec, hmr0, hrecMembers, hnoRole0, hmot, _⟩ :=
    checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbound hcf
  have hcrbEq : crb' = crb := Option.some.inj (hcrbE.symm.trans hcrb)
  subst crb'
  have htwf : t.wf = true := hinv.tableWf
  have hchkOk : t.check = .ok () := by
    unfold Ix.Kernel.RoleTable.wf at htwf
    cases h : t.check with
    | error _ => rw [h] at htwf; cases htwf
    | ok _ => rfl
  -- From `ConstAddrOf rb crb x` and `crb.info = .muts rs`, `x` is a member projection of `rb`
  have hblkRb : BlockStored t env rb rs := by
    have hfindX : (env.find? (keyOf t x)).isSome = true := by
      obtain ⟨ciX, hciXMem, hciXName⟩ := hstX
      unfold Env.find?
      exact List.find?_isSome.mpr ⟨ciX, hciXMem, by simpa using hciXName⟩
    rcases hx with ⟨rfl, hstand⟩ | ⟨msX, kX, mX, hmsX, hmkX, hxMem | ⟨_, _, rfl, _, _⟩⟩
    · unfold Standalone at hstand
      rw [hmsR] at hstand
      rcases hstand with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · have hmsXEq : msX = rs := Ixon.ConstantInfo.muts.inj (hmsX.symm.trans hmsR)
      subst msX
      obtain ⟨rcX, rfl⟩ := hallRec mX (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hmkX))
      subst hxMem
      have hrecX : recordOf E₀ (memberAddr rb kX (.recr rcX)) =
          some (memberProjection rb kX (.recr rcX)) := hrecMembers kX rcX hmkX
      have hneRb : rb ≠ memberAddr rb kX (.recr rcX) := by
        intro heq
        rw [← heq, hcrbE] at hrecX
        have hcEq := Option.some.inj hrecX
        have hiEq := congrArg Ixon.Constant.info hcEq
        rw [hmsR] at hiEq; simp [memberProjection] at hiEq
      exact hwhole E₀ hagree (memberAddr rb kX (.recr rcX)) rb (memberProjection rb kX (.recr rcX))
        crb rs hfindX hrecX (by simp [Ix.Cert.ownerOf, memberProjection]) hneRb hcrbE hmsR
    · have hmsXEq : msX = rs := Ixon.ConstantInfo.muts.inj (hmsX.symm.trans hmsR)
      subst msX
      obtain ⟨r', hbad⟩ := hallRec _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hmkX))
      cases hbad
  -- Slot 0 (`rPrj 0 rb`) is therefore stored in `env`
  have hfind0 : (env.find? (keyOf t (memberAddr rb 0 (.recr rc0)))).isSome = true :=
    (hblkRb 0 (.recr rc0) hmr0).1
  obtain ⟨ci0, hfind0Some⟩ := Option.isSome_iff_exists.mp hfind0
  have hfind0List : env.consts.find? (fun ci => ci.name == keyOf t (memberAddr rb 0 (.recr rc0))) = some ci0 :=
    hfind0Some
  have hci0Mem : ci0 ∈ env.consts := List.mem_of_find?_eq_some hfind0List
  have hci0Beq : (ci0.name == keyOf t (memberAddr rb 0 (.recr rc0))) = true :=
    @List.find?_some _ (fun ci : ConstantInfo .anon =>
      ci.name == keyOf t (memberAddr rb 0 (.recr rc0))) ci0 env.consts hfind0List
  have hci0Name : ci0.name = keyOf t (memberAddr rb 0 (.recr rc0)) :=
    beq_iff_eq.mp hci0Beq
  have hci0Claimed : ci0 ∈ (claimedEnv env).consts := by
    rw [hinv.clean.claimed]; exact hci0Mem
  obtain ⟨a0, ci0Raw, hname0, hreads0, hst0⟩ : ∃ a0 ci0Raw, ci0.name = keyOf t a0 ∧
      ReadsIn t (recordOf R) (fun x => R.blobs.get? x) a0 ci0Raw ∧ StoredAs ci0 ci0Raw := by
    rcases hprov ci0 hci0Claimed with ⟨tbl, rfl⟩ | hpin | ⟨a0, _, ci0Raw, hr0, hst0⟩
    · exfalso
      change Key.aux tbl.structName .projTable = keyOf t (memberAddr rb 0 (.recr rc0)) at hci0Name
      unfold keyOf at hci0Name
      cases hf : t.bound.find? (fun p => p.2 == memberAddr rb 0 (.recr rc0)) <;>
        (rw [hf] at hci0Name; cases hci0Name)
    · exfalso
      obtain ⟨ro, hro⟩ := pinnedBasis_name_is_role hpin
      exact hnoRole0 ro (hci0Name.symm.trans hro)
    · have hnameEq : ci0.name = ci0Raw.name := by
        cases ci0 <;> cases ci0Raw <;> first | exact hst0.2.elim | exact hst0.1.1
      have hrName : ci0Raw.name = keyOf t a0 := by
        have hdefn : ∀ {mr name d ci'}, DefnReads mr name d ci' → ci'.name = name := by
          intro _ _ d _ hd
          obtain ⟨_, _, -, -, hs⟩ := hd
          generalize d.kind = kind at hs
          cases kind with
          | defn => obtain ⟨_, rfl⟩ := hs; rfl
          | thm => cases hs; rfl
          | opaq => cases hs; rfl
        have hrec : ∀ {src self name rc ci'}, RecReads t (recordOf R) (fun x => R.blobs.get? x)
            src self name rc ci' → ci'.name = name := by
          intro _ _ _ _ _ hr
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ := hr
          subst e; rfl
        have hquotPin : ∀ k : Ix.QuotKind,
            ((Ix.Kernel.BasisKind.quotK.declsA : List (ConstantInfo .anon))[(quotSlot k).slot]?).map
              (·.name) =
            some ((Ix.Kernel.BasisKind.quotK.decls (md := .anon)).getD (quotSlot k).slot
              (.axiomInfo default)).toConstantVal.name := fun k => by cases k <;> rfl
        obtain ⟨c, -, h⟩ := hr0
        generalize c.info = info at h
        cases info with
        | defn d => exact hdefn h.2
        | axio ax => obtain ⟨-, -, _, -, e⟩ := h; subst e; rfl
        | quot q =>
          obtain ⟨_, -, hpin, hget⟩ := h
          have hc := congrArg Ix.Kernel.ConstantVal.name (of_decide_eq_true hpin)
          have hp := hquotPin q.kind
          rw [hget] at hp
          exact (Option.some.inj hp).trans hc.symm
        | recr rc => exact hrec h.2
        | dPrj _ => obtain ⟨_, _, _, _, hr⟩ := h; exact hdefn hr
        | iPrj _ => obtain ⟨_, _, _, _, _, _, -, e⟩ := h; subst e; rfl
        | cPrj _ => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, e⟩ := h; subst e; rfl
        | rPrj _ => obtain ⟨_, _, _, _, hr⟩ := h; exact hrec hr
        | muts _ => exact False.elim h
      exact ⟨a0, ci0Raw, hnameEq.trans hrName, hr0, hst0⟩
  have ha0Eq : a0 = memberAddr rb 0 (.recr rc0) :=
    Assembly.keyOf_injective hchkOk (hname0.symm.trans hci0Name)
  subst ha0Eq
  -- Unpack `ReadsIn` at `memberAddr rb 0 (.recr rc0)` to get `exprReader ... rc0.typ = .ok cv0.type`
  obtain ⟨c0R, hc0R, hrr0⟩ := hreads0
  have hc0E : recordOf E₀ (memberAddr rb 0 (.recr rc0)) = some (memberProjection rb 0 (.recr rc0)) :=
    hrecMembers 0 rc0 hmr0
  have hc0Eq : c0R = memberProjection rb 0 (.recr rc0) := (hagree.1 _ _ _ hc0E hc0R).symm
  subst hc0Eq
  simp only [ReadsRecord, memberProjection] at hrr0
  obtain ⟨crbR, rsR, rc0R, ⟨hcrbR, hmsRR, hmr0R, _, _, _⟩, hrecRd⟩ := hrr0
  have hcrbREq : crbR = crb := (hagree.1 _ _ _ hcrbE hcrbR).symm
  subst hcrbREq
  have hrsREq : rsR = rs := Ixon.ConstantInfo.muts.inj (hmsRR.symm.trans hmsR)
  subst hrsREq
  rw [show (Nat.toUInt64 0).toNat = 0 from rfl, hmr0] at hmr0R
  have hrc0Eq : rc0R = rc0 := Ixon.MutConst.recr.inj (Option.some.inj hmr0R).symm
  subst rc0R
  obtain ⟨_, ty0, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hreadTy0, _, _, rfl⟩ := hrecRd
  -- Unpack `StoredAs ci0 (.recInfo ...)` and `StoreArR env` to get `cv'.type.constsResolve env = true`
  cases ci0 with
  | recInfo cv' mI' rP' rules' =>
    have hannTy : Annotates cv'.type ty0 := hst0.1.2.2
    have hfk : familyKey rc0 ty0 = some (keyOf t (Core.iprjAddr B 0)) :=
      familyKey_of_motiveCarrierAt hchkOk hmot hreadTy0
    have hresTy : cv'.type.constsResolve env = true := by
      have hcar := hinv.lvClauses.2.1 hfind0Some
      exact hcar.1.2
    have hfindIprj0 : (env.find? (keyOf t (Core.iprjAddr B 0))).isSome = true :=
      motiveKeysOg_resolve (motiveKeysOg_ann hannTy (familyKey_mem_motiveKeysOg hfk)) hresTy
    -- By `hwhole` applied to `iprjAddr B 0`, the whole block `B` is stored in `env`!
    have hneB : B ≠ Core.iprjAddr B 0 := by
      intro heq
      rw [← heq, hcbE] at hrecIprj0
      have hiEq := congrArg Ixon.Constant.info (Option.some.inj hrecIprj0)
      rw [hmsB] at hiEq; simp [memberProjection] at hiEq
    have hblkB : BlockStored t env B ms :=
      hwhole E₀ hagree (Core.iprjAddr B 0) B (memberProjection B 0 (.indc ind₀)) cb ms
        hfindIprj0 hrecIprj0 (by simp [Ix.Cert.ownerOf, memberProjection]) hneB hcbE hmsB
    -- Contradicts `hB_notStored`!
    have hstoredOfFind : ∀ {y : _root_.Address}, (env.find? (keyOf t y)).isSome = true → StoredAt t env y := by
      intro y hy
      obtain ⟨ciY, hfindY⟩ := Option.isSome_iff_exists.mp hy
      have hlistY : env.consts.find? (fun c => c.name == keyOf t y) = some ciY := hfindY
      exact ⟨ciY, List.mem_of_find?_eq_some hlistY,
        beq_iff_eq.mp (@List.find?_some _ (fun c : ConstantInfo .anon => c.name == keyOf t y) ciY env.consts hlistY)⟩
    obtain ⟨y, hy, hnsY⟩ := hB_notStored cb hcbE
    apply hnsY
    rcases hy with ⟨rfl, hstand⟩ | ⟨msY, iY, mY, hmsY, hmiY, hyMem | ⟨indY, jY, rfl, hjY, hyCtor⟩⟩
    · unfold Standalone at hstand
      rw [hmsB] at hstand
      rcases hstand with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · have hmsYEq : msY = ms := Ixon.ConstantInfo.muts.inj (hmsY.symm.trans hmsB)
      subst hmsYEq; subst hyMem
      exact hstoredOfFind (hblkB iY mY hmiY).1
    · have hmsYEq : msY = ms := Ixon.ConstantInfo.muts.inj (hmsY.symm.trans hmsB)
      subst hmsYEq; subst hyCtor
      exact hstoredOfFind ((hblkB iY (.indc indY) hmiY).2 indY jY rfl hjY)
  | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | projInfo _ =>
    exact hst0.2.elim

/-! ## Section 2: Unconditional Typing Half (`WalkTop` + `ordinaryFamGraph_of_walkTop_uncond`) -/

private theorem addrVal_of_load_ogc {h : Heap F} {p v : SV} {a : _root_.Address}
    (ha : BaseSeams.addr h p a) (hl : loadValue h p = .ok v) :
    ∃ d : ByteAddr, v = Ingress.digestV d ∧ ixAddr d = a := by
  obtain ⟨d, hd, hix⟩ := ha
  exact ⟨d, Ingress.load_repAddressRef hd hl, hix⟩

/-- Strict call-size descent for projection owners inside `KernelClaim::env_walk_all`. -/
theorem envWalkCallIn_owner {calls : List (Call F)} {b : _root_.Address} {tb : ByteArray}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {a : _root_.Address} {c : Ixon.Constant}
    {cs : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀)
    (hlim : lim = some 80 ∨ lim = none)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t)
    (hnoBindColl : ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls)
    (he : EnvWalkCallIn calls b t lim a cs)
    (hc : recordOf E₀ a = some c) (hp : IsProj c) :
    ∃ cs_b, cs_b.length < cs.length ∧ EnvWalkCallIn calls b t lim (Ix.Cert.ownerOf a c) cs_b := by
  obtain ⟨rc, xa, r, h, h', hrc, ha, ev, hsub⟩ := he
  obtain ⟨m2, cs12, x_info, w39, x_refs, w40, w41, v699, m700, cs702, v708, m709, cs719, v_quot,
    m_quot, cs_quot, cs749, v754, m771, cs779, ev14, sg707, _, _, _, _, hc796⟩ :=
    Obs.«KernelClaim::env_walk_all».obs ev
  obtain ⟨ext1, rawBytes, c', hsz, hh_load, hblk, _, hdeExact, hrep, _⟩ :=
    Claim.load_verified_constant_de ha ev14
  have hcc : c' = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt a).symm.trans hc)
      (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hc796]; simp [hcl])) hh_load) hblk hdeExact
  subst c'
  obtain ⟨infoVal, _, _, _, _, hv_c, hinfo, _, _, _, _⟩ := hrep
  injection hv_c with _ _ hargs_c
  simp only [List.cons.injEq] at hargs_c
  rw [← hargs_c.1] at hinfo
  match sg707 with
  | .Muts (hv81 := hv81) .. =>
    rw [hv81] at hinfo
    rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      (rw [h] at hinfo; obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
  | .DPrj (cs206 := cs206) (hv139 := hv139) (ev186 := ev186) (ev226 := ev226) (ld220 := ld220)
      (ev246 := ev246) (ld263 := ld263) (ev208 := ev208) (hc265 := hc265) .. =>
    rw [hv139] at hinfo
    cases hc_i : c.info <;> rw [hc_i] at hinfo
    case dPrj p =>
      obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
      rw [hpv] at hpv_eq
      injection hpv_eq with _ _ h1
      simp only [List.cons.injEq, and_true] at h1
      injection h1 with _ _ hpargs
      simp only [List.cons.injEq, and_true] at hpargs
      rw [← hpargs.2] at hblk_addr
      have ext_rc := ev186.heap_extends
      have hrc' := hrc.mono (ext1.trans ext_rc)
      obtain ⟨rfl, hp_b⟩ := Claim.role_ctx_binding_lim_spec hrc' ev226
      obtain ⟨d_b, rfl, hix_b⟩ := addrVal_of_load_ogc hp_b ld220
      obtain ⟨rfl, hv⟩ := Claim.role_ctx_validator_lim_spec hrc' ev246
      obtain ⟨d_blk, rfl, hix_blk⟩ := addrVal_of_load_ogc (BaseSeams.addr_mono ext_rc hblk_addr) ld263
      have hsub206 : ∀ cl ∈ cs206, cl ∈ calls := fun cl hcl => hsub cl (by rw [hc796, hc265]; simp [hcl])
      rcases check_owned_envWalkCallIn (V := { env := ({} : Ixon.Env), trees := [] }) (extra := [tb])
          (b := ⟨b, tb⟩) hadm (by simp) hlim hix_b hix_blk hv ev208 with
        hcoll | ⟨_, cs_b, hlt_b, hbw⟩
      · exact (hnoBindColl (Claim.hashedCollision_mono hsub206 hcoll)).elim
      · have hlt206 : cs206.length < cs.length := by
          rw [hc796, hc265]; simp only [List.length_cons, List.length_append]; omega
        obtain ⟨rc', xa', r', h0, h1', hrcB, haB, evB, hscB⟩ := hbw
        exact ⟨cs_b, Nat.lt_trans hlt_b hlt206, rc', xa', r', h0, h1', hrcB,
          by simpa [Ix.Cert.ownerOf, hc_i] using haB, evB, fun cl hcl => hsub206 cl (hscB cl hcl)⟩
    all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
  | .IPrj (cs339 := cs339) (hv272 := hv272) (ev319 := ev319) (ev359 := ev359) (ld353 := ld353)
      (ev379 := ev379) (ld396 := ld396) (ev341 := ev341) (hc398 := hc398) .. =>
    rw [hv272] at hinfo
    cases hc_i : c.info <;> rw [hc_i] at hinfo
    case iPrj p =>
      obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
      rw [hpv] at hpv_eq
      injection hpv_eq with _ _ h1
      simp only [List.cons.injEq, and_true] at h1
      injection h1 with _ _ hpargs
      simp only [List.cons.injEq, and_true] at hpargs
      rw [← hpargs.2] at hblk_addr
      have ext_rc := ev319.heap_extends
      have hrc' := hrc.mono (ext1.trans ext_rc)
      obtain ⟨rfl, hp_b⟩ := Claim.role_ctx_binding_lim_spec hrc' ev359
      obtain ⟨d_b, rfl, hix_b⟩ := addrVal_of_load_ogc hp_b ld353
      obtain ⟨rfl, hv⟩ := Claim.role_ctx_validator_lim_spec hrc' ev379
      obtain ⟨d_blk, rfl, hix_blk⟩ := addrVal_of_load_ogc (BaseSeams.addr_mono ext_rc hblk_addr) ld396
      have hsub339 : ∀ cl ∈ cs339, cl ∈ calls := fun cl hcl => hsub cl (by rw [hc796, hc398]; simp [hcl])
      rcases check_owned_envWalkCallIn (V := { env := ({} : Ixon.Env), trees := [] }) (extra := [tb])
          (b := ⟨b, tb⟩) hadm (by simp) hlim hix_b hix_blk hv ev341 with
        hcoll | ⟨_, cs_b, hlt_b, hbw⟩
      · exact (hnoBindColl (Claim.hashedCollision_mono hsub339 hcoll)).elim
      · have hlt339 : cs339.length < cs.length := by
          rw [hc796, hc398]; simp only [List.length_cons, List.length_append]; omega
        obtain ⟨rc', xa', r', h0, h1', hrcB, haB, evB, hscB⟩ := hbw
        exact ⟨cs_b, Nat.lt_trans hlt_b hlt339, rc', xa', r', h0, h1', hrcB,
          by simpa [Ix.Cert.ownerOf, hc_i] using haB, evB, fun cl hcl => hsub339 cl (hscB cl hcl)⟩
    all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
  | .CPrj (cs478 := cs478) (hv405 := hv405) (ev458 := ev458) (ev498 := ev498) (ld492 := ld492)
      (ev518 := ev518) (ld535 := ld535) (ev480 := ev480) (hc537 := hc537) .. =>
    rw [hv405] at hinfo
    cases hc_i : c.info <;> rw [hc_i] at hinfo
    case cPrj p =>
      obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
      rw [hpv] at hpv_eq
      injection hpv_eq with _ _ h1
      simp only [List.cons.injEq, and_true] at h1
      injection h1 with _ _ hpargs
      simp only [List.cons.injEq, and_true] at hpargs
      rw [← hpargs.2.2] at hblk_addr
      have ext_rc := ev458.heap_extends
      have hrc' := hrc.mono (ext1.trans ext_rc)
      obtain ⟨rfl, hp_b⟩ := Claim.role_ctx_binding_lim_spec hrc' ev498
      obtain ⟨d_b, rfl, hix_b⟩ := addrVal_of_load_ogc hp_b ld492
      obtain ⟨rfl, hv⟩ := Claim.role_ctx_validator_lim_spec hrc' ev518
      obtain ⟨d_blk, rfl, hix_blk⟩ := addrVal_of_load_ogc (BaseSeams.addr_mono ext_rc hblk_addr) ld535
      have hsub478 : ∀ cl ∈ cs478, cl ∈ calls := fun cl hcl => hsub cl (by rw [hc796, hc537]; simp [hcl])
      rcases check_owned_envWalkCallIn (V := { env := ({} : Ixon.Env), trees := [] }) (extra := [tb])
          (b := ⟨b, tb⟩) hadm (by simp) hlim hix_b hix_blk hv ev480 with
        hcoll | ⟨_, cs_b, hlt_b, hbw⟩
      · exact (hnoBindColl (Claim.hashedCollision_mono hsub478 hcoll)).elim
      · have hlt478 : cs478.length < cs.length := by
          rw [hc796, hc537]; simp only [List.length_cons, List.length_append]; omega
        obtain ⟨rc', xa', r', h0, h1', hrcB, haB, evB, hscB⟩ := hbw
        exact ⟨cs_b, Nat.lt_trans hlt_b hlt478, rc', xa', r', h0, h1', hrcB,
          by simpa [Ix.Cert.ownerOf, hc_i] using haB, evB, fun cl hcl => hsub478 cl (hscB cl hcl)⟩
    all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
  | .RPrj (cs611 := cs611) (hv544 := hv544) (ev591 := ev591) (ev631 := ev631) (ld625 := ld625)
      (ev651 := ev651) (ld668 := ld668) (ev613 := ev613) (hc670 := hc670) .. =>
    rw [hv544] at hinfo
    cases hc_i : c.info <;> rw [hc_i] at hinfo
    case rPrj p =>
      obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
      rw [hpv] at hpv_eq
      injection hpv_eq with _ _ h1
      simp only [List.cons.injEq, and_true] at h1
      injection h1 with _ _ hpargs
      simp only [List.cons.injEq, and_true] at hpargs
      rw [← hpargs.2] at hblk_addr
      have ext_rc := ev591.heap_extends
      have hrc' := hrc.mono (ext1.trans ext_rc)
      obtain ⟨rfl, hp_b⟩ := Claim.role_ctx_binding_lim_spec hrc' ev631
      obtain ⟨d_b, rfl, hix_b⟩ := addrVal_of_load_ogc hp_b ld625
      obtain ⟨rfl, hv⟩ := Claim.role_ctx_validator_lim_spec hrc' ev651
      obtain ⟨d_blk, rfl, hix_blk⟩ := addrVal_of_load_ogc (BaseSeams.addr_mono ext_rc hblk_addr) ld668
      have hsub611 : ∀ cl ∈ cs611, cl ∈ calls := fun cl hcl => hsub cl (by rw [hc796, hc670]; simp [hcl])
      rcases check_owned_envWalkCallIn (V := { env := ({} : Ixon.Env), trees := [] }) (extra := [tb])
          (b := ⟨b, tb⟩) hadm (by simp) hlim hix_b hix_blk hv ev613 with
        hcoll | ⟨_, cs_b, hlt_b, hbw⟩
      · exact (hnoBindColl (Claim.hashedCollision_mono hsub611 hcoll)).elim
      · have hlt611 : cs611.length < cs.length := by
          rw [hc796, hc670]; simp only [List.length_cons, List.length_append]; omega
        obtain ⟨rc', xa', r', h0, h1', hrcB, haB, evB, hscB⟩ := hbw
        exact ⟨cs_b, Nat.lt_trans hlt_b hlt611, rc', xa', r', h0, h1', hrcB,
          by simpa [Ix.Cert.ownerOf, hc_i] using haB, evB, fun cl hcl => hsub611 cl (hscB cl hcl)⟩
    all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
  | .other (hne267 := hne267) (hne400 := hne400) (hne539 := hne539) (hne672 := hne672) .. =>
    exfalso
    rcases hp with ⟨_, hc_i⟩ | ⟨_, hc_i⟩ | ⟨_, hc_i⟩ | ⟨_, hc_i⟩ <;> rw [hc_i] at hinfo
    · obtain ⟨_, hv', _⟩ := hinfo; exact absurd hv' (hne267 [_] rfl)
    · obtain ⟨_, hv', _⟩ := hinfo; exact absurd hv' (hne400 [_] rfl)
    · obtain ⟨_, hv', _⟩ := hinfo; exact absurd hv' (hne539 [_] rfl)
    · obtain ⟨_, hv', _⟩ := hinfo; exact absurd hv' (hne672 [_] rfl)

private theorem env_walk_refs_all_envWalkCallIn {calls : List (Call F)} {b : _root_.Address}
    {tb : ByteArray} {t : RoleTable} {lim : Option Nat}
    (hlim : lim = some 80 ∨ lim = none)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t)
    (hnoBindColl : ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls) :
    ∀ (refs : List _root_.Address) (i : Nat) {idxs : List Nat}
      {x_rc x_refs x_consts r : SV} {h h' : Heap F} {cs : List (Call F)},
      i + refs.length < 8589934592 →
      Claim.RCLimRep t b lim h x_rc →
      RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs x_refs →
      Claim.RepSortedIdxFrom h idxs i x_consts →
      ObsFn Obs.W "KernelClaim::env_walk_refs_all"
        [x_rc, x_refs, x_consts, .field (i : F)] h r h' cs →
      (∀ cl ∈ cs, cl ∈ calls) →
      ∀ j, (hj : j < refs.length) → i + j ∈ idxs → ¬ Claim.CoveredAt t lim refs[j] →
        ∃ cs_x, cs_x.length < cs.length ∧ EnvWalkCallIn calls b t lim refs[j] cs_x := by
  intro refs
  induction refs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj; cases hj
  | cons a rest ih =>
    intro i idxs x_rc x_refs x_consts r h h' cs hbound hrc hrefs hidxs ev hsub
    match Obs.«KernelClaim::env_walk_refs_all».obs ev with
    | .Nil (ld12 := ld12) .. => cases Lib.rep_nil_of_load hrefs ld12
    | .Cons (m_sszfdvej := m352) (cs363 := cs363) (ld12 := ld12) (ev_fibarwuo := evPop)
        (sg_opqpxwys := sg359) (op404 := op404) (ev365 := ev365) (hc406 := hc406) .. =>
      obtain ⟨a', rest', heq, ha_head, hrest_rep⟩ := Lib.rep_cons_of_load hrefs ld12
      injection heq with haEq hrestEq; subst haEq hrestEq
      have hi_lt56 : i < 72057594037927936 := by simp at hbound; omega
      obtain ⟨rfl, hiff_pop, hidxs_next⟩ := Claim.sorted_pop_spec idxs hi_lt56 hidxs evPop
      have hseg : Heap.Extends h m352 ∧
          (i ∈ idxs → ¬ Claim.CoveredAt t lim a →
            ∃ cs_a, cs_a.length < cs.length ∧ EnvWalkCallIn calls b t lim a cs_a) := by
        match sg359 with
        | .n1_n0_n0 (cs_ziuzjvtk := cs246) (ev_icqlvczq := ev90) (ev_qjsortre := ev121)
            (ev_uzqslaue := ev155) (ev_ycpkbnlw := ev177) (ev_qnhmodbg := ev216)
            (ev_avalyevs := ev230) (ev_ondlztqg := ev266) (ld_kxhlyuje := ld260)
            (ev_syoaqeyu := ev286) (ld_dpfinybr := ld303) (ev_iecuttfo := ev248)
            (hc_deognqoh := hc305) .. =>
          have ext_pre := ev90.heap_extends.trans (ev121.heap_extends.trans
            (ev155.heap_extends.trans (ev177.heap_extends.trans
              (ev216.heap_extends.trans ev230.heap_extends))))
          have hrc' := hrc.mono ext_pre
          obtain ⟨rfl, hp_b⟩ := Claim.role_ctx_binding_lim_spec hrc' ev266
          obtain ⟨d_b, rfl, hix_b⟩ := addrVal_of_load_ogc hp_b ld260
          obtain ⟨rfl, hv⟩ := Claim.role_ctx_validator_lim_spec hrc' ev286
          obtain ⟨d_a, rfl, hix_a⟩ := addrVal_of_load_ogc (BaseSeams.addr_mono ext_pre ha_head) ld303
          have hsub246 : ∀ cl ∈ cs246, cl ∈ calls := fun cl hcl => hsub cl (by rw [hc406, hc305]; simp [hcl])
          rcases check_owned_envWalkCallIn (V := { env := ({} : Ixon.Env), trees := [] }) (extra := [tb])
              (b := ⟨b, tb⟩) hadm (by simp) hlim hix_b hix_a hv ev248 with
            hcoll | ⟨ext_co, cs_a, hlt_a, haw⟩
          · exact (hnoBindColl (Claim.hashedCollision_mono hsub246 hcoll)).elim
          · have hlt246 : cs246.length < cs.length := by
              rw [hc406, hc305]; simp only [List.length_cons, List.length_append]; omega
            obtain ⟨rc', xa', r', h0, h1', hrcA, haA, evA, hscA⟩ := haw
            exact ⟨ext_pre.trans ext_co, fun _ _ => ⟨cs_a, Nat.lt_trans hlt_a hlt246,
              rc', xa', r', h0, h1', hrcA, haA, evA, fun cl hcl => hsub246 cl (hscA cl hcl)⟩⟩
        | .n1_n0_other (ev_icqlvczq := ev90) (ev_qjsortre := ev121) (ev_uzqslaue := ev155)
            (ev_ycpkbnlw := ev177) (ev_qnhmodbg := ev216) (ev_avalyevs := ev230)
            (op_susgienm := op210) (hne_jolytbqc := hne306) (ev_lrepvcdw := ev315) .. =>
          have ext_pre := ev90.heap_extends.trans (ev121.heap_extends.trans ev155.heap_extends)
          obtain ⟨ext_wc, hwc⟩ :=
            Claim.walk_ctx_lim_spec (hrc.mono ext_pre) (BaseSeams.addr_mono ext_pre ha_head) ev177
          have ext_all := ext_pre.trans (ext_wc.trans (ev216.heap_extends.trans
            (ev230.heap_extends.trans ev315.heap_extends)))
          refine ⟨ext_all, fun _ hnc => ?_⟩
          rcases hwc with rfl | ⟨hcov, -⟩
          · obtain ⟨-, hx⟩ := Claim.role_ctx_limit_lim_spec (hrc.mono (ext_pre.trans ext_wc)) ev216
            obtain ⟨-, hy⟩ := Claim.role_ctx_limit_lim_spec
              (hrc.mono (ext_pre.trans (ext_wc.trans ev216.heap_extends))) ev230
            rw [hx, hy] at op210
            simp only [evalBinOp, sub_self, Except.ok.injEq] at op210
            exact absurd op210.symm hne306
          · exact (hnc hcov).elim
        | .n1_other (ev_icqlvczq := ev90) (ev_qjsortre := ev121)
            (hne_kcxluxmw := hne333) (he_vvdjdbjt := he340) .. =>
          have ext_pre := ev90.heap_extends.trans ev121.heap_extends
          refine ⟨by rw [he340]; exact ext_pre, fun _ hnc => ?_⟩
          obtain ⟨-, hv⟩ :=
            Claim.walk_covered_lim_spec (hrc.mono ev90.heap_extends)
              (BaseSeams.addr_mono ev90.heap_extends ha_head) ev121
          rcases hv with hv0 | hcov
          · exact absurd hv0 hne333
          · exact (hnc hcov).elim
        | .other (hne_yeueqpng := hne342) (he_eemargwo := he349) .. =>
          exact ⟨by subst he349; exact Heap.Extends.refl _, fun hin _ => absurd (hiff_pop.mpr hin) hne342⟩
      obtain ⟨ext1, hhead⟩ := hseg
      simp only [evalBinOp, Except.ok.injEq] at op404
      subst op404
      have hv_inc : ((i : F) + 1) = ((i + 1 : Nat) : F) := by push_cast; rfl
      rw [hv_inc] at ev365
      intro j hj hij hnc
      cases j with
      | zero => exact hhead (by simpa using hij) (by simpa using hnc)
      | succ j' =>
        have hj' : j' < rest.length := by simpa using hj
        have hij' : i + 1 + j' ∈ idxs := by
          have : i + 1 + j' = i + (j' + 1) := by omega
          rwa [this]
        have hlt_tail : cs363.length < cs.length := by
          rw [hc406]; simp only [List.length_cons, List.length_append]; omega
        obtain ⟨cs_x, hlt_x, hw_x⟩ :=
          ih (i + 1) (by simp at hbound; omega) (hrc.mono ext1)
            (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext1 hrest_rep)
            (hidxs_next.mono ext1) ev365
            (fun cl hcl => hsub cl (by rw [hc406]; simp [hcl])) j' hj' hij'
            (by simpa using hnc)
        exact ⟨cs_x, Nat.lt_trans hlt_x hlt_tail, hw_x⟩

/-- Strict call-size descent for uncovered used references inside `KernelClaim::env_walk_all`. -/
theorem envWalkCallIn_usedRef {calls : List (Call F)} {b : _root_.Address} {tb : ByteArray}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {a x : _root_.Address}
    {cs : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀)
    (hlim : lim = some 80 ∨ lim = none)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t)
    (hnoBindColl : ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls)
    (he : EnvWalkCallIn calls b t lim a cs)
    (hu : UsedRef E₀ a x) (hnc : ¬ Claim.CoveredAt t lim x) :
    ∃ cs_x, cs_x.length < cs.length ∧ EnvWalkCallIn calls b t lim x cs_x := by
  obtain ⟨rc, xa, r, h, h', hrc, ha, ev, hsub⟩ := he
  obtain ⟨m2, cs12, x_info, w39, x_refs, w40, w41, v699, m700, cs702, v708, m709, cs719, v_quot,
    m_quot, cs_quot, cs749, v754, m771, cs779, ev14, sg707, ev721, ev_quot, ev781, ev751, hc796⟩ :=
    Obs.«KernelClaim::env_walk_all».obs ev
  obtain ⟨ext1, rawBytes, c, hsz, hh_load, hblk, _, hdeExact, hrep, _⟩ :=
    Claim.load_verified_constant_de ha ev14
  obtain ⟨c', idx, hc', hused, hget⟩ := hu
  have hcc : c = c' :=
    hS.record_eq ((hS.recordOf_eq_recordAt a).symm.trans hc')
      (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hc796]; simp [hcl])) hh_load) hblk hdeExact
  subst c'
  have ext_seg : Heap.Extends m2 m700 := by
    match sg707 with
    | .Muts (ev93 := e) .. => exact e.heap_extends
    | .DPrj (ev186 := e1) (ev226 := e2) (ev246 := e3) (ev208 := e4) .. =>
      exact e1.heap_extends.trans (e2.heap_extends.trans (e3.heap_extends.trans e4.heap_extends))
    | .IPrj (ev319 := e1) (ev359 := e2) (ev379 := e3) (ev341 := e4) .. =>
      exact e1.heap_extends.trans (e2.heap_extends.trans (e3.heap_extends.trans e4.heap_extends))
    | .CPrj (ev458 := e1) (ev498 := e2) (ev518 := e3) (ev480 := e4) .. =>
      exact e1.heap_extends.trans (e2.heap_extends.trans (e3.heap_extends.trans e4.heap_extends))
    | .RPrj (ev591 := e1) (ev631 := e2) (ev651 := e3) (ev613 := e4) .. =>
      exact e1.heap_extends.trans (e2.heap_extends.trans (e3.heap_extends.trans e4.heap_extends))
    | .other (ev681 := e) .. => exact e.heap_extends
  have ext_guard := ev721.heap_extends.trans ev_quot.heap_extends
  obtain ⟨ext_idx, hidxs⟩ := Claim.const_idxs_of_spec (hrep.mono (ext_seg.trans ext_guard)) ev781
  have hrefs_rep : RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem m771
      c.refs.toList x_refs := by
    obtain ⟨_, _, refsPtr, _, _, hv_c, _, _, hr_list, _, _⟩ := hrep
    injection hv_c with _ _ hargs_c
    simp only [List.cons.injEq] at hargs_c
    rw [← hargs_c.2.2.1] at hr_list
    exact repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ (ext_seg.trans (ext_guard.trans ext_idx)) hr_list
  have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound rawBytes c hdeExact
  have hrefs_bound : 0 + c.refs.toList.length < 8589934592 := by
    have : c.refs.size ≤ c.resourceSize := by dsimp [Ixon.Constant.resourceSize]; omega
    rw [Nat.zero_add, Array.length_toList]; omega
  obtain ⟨hi, hx⟩ := Array.getElem?_eq_some_iff.mp hget
  have hi' : idx < c.refs.toList.length := by simpa using hi
  have hgetL : c.refs.toList[idx]'hi' = x := by simpa using hx
  have hlt_r : cs749.length < cs.length := by
    rw [hc796]; simp only [List.length_cons, List.length_append]; omega
  have ev751' : ObsFn Obs.W "KernelClaim::env_walk_refs_all"
      [rc, x_refs, v754, .field ((0 : Nat) : F)] m771 r h' cs749 := by
    rw [Nat.cast_zero]; exact ev751
  obtain ⟨cs_x, hlt_x, hw_x⟩ :=
    env_walk_refs_all_envWalkCallIn hlim hadm hnoBindColl c.refs.toList 0 hrefs_bound
      (hrc.mono (ext1.trans (ext_seg.trans (ext_guard.trans ext_idx)))) hrefs_rep hidxs ev751'
      (fun cl hcl => hsub cl (by rw [hc796]; simp [hcl]))
      idx hi' (by rw [Nat.zero_add, Assembly.usedRefIdxs_eq]; exact hused) (by rwa [hgetL])
  rw [hgetL] at hw_x
  exact ⟨cs_x, Nat.lt_trans hlt_x hlt_r, hw_x⟩

/-- Minimum `cs.length` of any `TopWalkCallIn` call on `a` at `(b, t, lim)`. -/
noncomputable def minTopWalkSize (calls : List (Call F)) (b : _root_.Address)
    (t : RoleTable) (lim : Option Nat) (a : _root_.Address) : Nat := by
  classical
  exact if h : ∃ n, ∃ cs, cs.length = n ∧ TopWalkCallIn calls b t lim a cs
    then Nat.find h
    else 0

theorem minTopWalkSize_le {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {lim : Option Nat} {a : _root_.Address} {cs : List (Call F)}
    (h : TopWalkCallIn calls b t lim a cs) :
    minTopWalkSize calls b t lim a ≤ cs.length := by
  classical
  have hex : ∃ n, ∃ cs', cs'.length = n ∧ TopWalkCallIn calls b t lim a cs' :=
    ⟨cs.length, cs, rfl, h⟩
  unfold minTopWalkSize
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨cs, rfl, h⟩

theorem minTopWalkSize_spec {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {lim : Option Nat} {a : _root_.Address}
    (hex : ∃ cs, TopWalkCallIn calls b t lim a cs) :
    ∃ cs, cs.length = minTopWalkSize calls b t lim a ∧ TopWalkCallIn calls b t lim a cs := by
  classical
  obtain ⟨cs₀, h₀⟩ := hex
  have hex' : ∃ n, ∃ cs, cs.length = n ∧ TopWalkCallIn calls b t lim a cs :=
    ⟨cs₀.length, cs₀, rfl, h₀⟩
  unfold minTopWalkSize
  rw [dite_eq_left hex']
  exact Nat.find_spec hex'

theorem topWalkCallIn_owner {calls : List (Call F)} {b : _root_.Address} {tb : ByteArray}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {a : _root_.Address} {c : Ixon.Constant}
    {cs : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀)
    (hlim : lim = some 80 ∨ lim = none)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t)
    (hnoBindColl : ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls)
    (hw : TopWalkCallIn calls b t lim a cs)
    (hc : recordOf E₀ a = some c) (hp : IsProj c) :
    ∃ cs_b, cs_b.length < cs.length ∧ TopWalkCallIn calls b t lim (Ix.Cert.ownerOf a c) cs_b := by
  rcases hw with hw | he
  · obtain ⟨cs_b, hlt, hwb⟩ := walkCallIn_owner hS hw hc hp
    exact ⟨cs_b, hlt, .inl hwb⟩
  · obtain ⟨cs_b, hlt, heb⟩ := envWalkCallIn_owner hS hlim hadm hnoBindColl he hc hp
    exact ⟨cs_b, hlt, .inr heb⟩

theorem topWalkCallIn_usedRef {calls : List (Call F)} {b : _root_.Address} {tb : ByteArray}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {a x : _root_.Address}
    {cs : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀)
    (hlim : lim = some 80 ∨ lim = none)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t)
    (hnoBindColl : ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls)
    (hw : TopWalkCallIn calls b t lim a cs)
    (hu : UsedRef E₀ a x) (hnc : ¬ Claim.CoveredAt t lim x) :
    ∃ cs_x, cs_x.length < cs.length ∧ TopWalkCallIn calls b t lim x cs_x := by
  rcases hw with hw | he
  · obtain ⟨cs_x, hlt, hwx⟩ := walkCallIn_usedRef hS hw hu hnc
    exact ⟨cs_x, hlt, .inl hwx⟩
  · obtain ⟨cs_x, hlt, hex⟩ := envWalkCallIn_usedRef hS hlim hadm hnoBindColl he hu hnc
    exact ⟨cs_x, hlt, .inr hex⟩

theorem minTopWalkSize_owner_lt {calls : List (Call F)} {b : _root_.Address} {tb : ByteArray}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {a : _root_.Address} {c : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀)
    (hlim : lim = some 80 ∨ lim = none)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t)
    (hnoBindColl : ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls)
    (hex : ∃ cs, TopWalkCallIn calls b t lim a cs)
    (hc : recordOf E₀ a = some c) (hp : IsProj c) :
    minTopWalkSize calls b t lim (Ix.Cert.ownerOf a c) < minTopWalkSize calls b t lim a := by
  obtain ⟨cs, hlen, hw⟩ := minTopWalkSize_spec hex
  obtain ⟨cs_b, hlt, hwb⟩ := topWalkCallIn_owner hS hlim hadm hnoBindColl hw hc hp
  have hle := minTopWalkSize_le hwb
  omega

theorem minTopWalkSize_usedRef_lt {calls : List (Call F)} {b : _root_.Address} {tb : ByteArray}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {a x : _root_.Address}
    (hS : LoadedReads.RunStore calls E₀)
    (hlim : lim = some 80 ∨ lim = none)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t)
    (hnoBindColl : ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls)
    (hex : ∃ cs, TopWalkCallIn calls b t lim a cs)
    (hu : UsedRef E₀ a x) (hnc : ¬ Claim.CoveredAt t lim x) :
    minTopWalkSize calls b t lim x < minTopWalkSize calls b t lim a := by
  obtain ⟨cs, hlen, hw⟩ := minTopWalkSize_spec hex
  obtain ⟨cs_x, hlt, hwx⟩ := topWalkCallIn_usedRef hS hlim hadm hnoBindColl hw hu hnc
  have hle := minTopWalkSize_le hwx
  omega

/-- Typing-half minimum-call family selector over `TopWalkCallIn` (handles both `check` and
`checkEnv` claims uniformly). -/
def ModeledCallAtTopMin (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop) (B rb : _root_.Address) : Prop :=
  ∃ (rc block locator out : SV) (h mid after : Heap F) (recAddr owner : ByteAddr) (c : Ixon.Constant)
    (cs_min cs_fam : List (Call F)),
    cs_min.length = minTopWalkSize calls b t lim B ∧
    TopWalkCallIn calls b t lim B cs_min ∧
    (⟨"KernelModeled::check_modeled_block", [rc, block], h⟩ : Call F) ∈ cs_min ∧
    Claim.RCLimRep t b lim h rc ∧
    Observed "KernelModeled::family_locator" [block] h locator mid ∧
    AddressRef mid recAddr locator ∧
    AddressRef h owner block ∧
    ixAddr owner = B ∧
    ixAddr recAddr = rb ∧
    (⟨"KernelModeled::check_family", [rc, block, locator], mid⟩ : Call F) ∈ calls ∧
    ObsFn Obs.W "KernelModeled::check_family" [rc, block, locator] mid out after cs_fam ∧
    (∀ cl ∈ cs_fam, cl ∈ calls) ∧
    cs_fam.length < cs_min.length ∧
    CheckedRecord calls block locator recAddr owner after ∧
    recordOf E₀ rb = some c ∧
    ∀ x, UsedRef E₀ rb x →
      Claim.RefAllowedIn calls t b lim x ∧ ¬ InertAt t x ∧
      (Covered t x ∨ NeedOk E₀ x) ∧
      ∃ child, recordOf E₀ x = some child ∧
        (LocalMember child B ∨ Covered t x ∨ Top x)

/-- Extracts `CheckFamilyCallAt`, strict `minTopWalkSize` descent for non-local uncovered used
references, and the full 3-way `famClosed` classification (canonical constant of `B`, covered at
`lim`, or strictly smaller `TopWalkCallIn`) directly from `ModeledCallAtTopMin`. -/
theorem modeledCallAtTopMin_facts {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {E₀ : Ixon.Env} {lim : Option Nat} {Top : _root_.Address → Prop} {B rb : _root_.Address}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hm : ModeledCallAtTopMin calls b t E₀ lim Top B rb) :
    CheckFamilyCallAt calls b t E₀ lim B rb ∧
    (∀ x, UsedRef E₀ rb x → ¬ Claim.CoveredAt t lim x →
      (∀ child, recordOf E₀ x = some child → ¬ LocalMember child B) →
      ∃ cs_x, cs_x.length < minTopWalkSize calls b t lim B ∧ TopWalkCallIn calls b t lim x cs_x) ∧
    (∀ x child, UsedRef E₀ rb x → recordOf E₀ x = some child → LocalMember child B →
      (∃ cb, recordOf E₀ B = some cb ∧ ConstAddrOf B cb x) ∨ Claim.CoveredAt t lim x) := by
  obtain ⟨rc, block, locator, out, h, mid, after, recAddr, owner, c, cs_min, cs_fam,
    hlen, _, _, hrc, ⟨_, ev_loc⟩, hrecA, hownA, hB, hrb, hcfMem, ev_fam, hsub_fam, hlt_fam,
    _, hrecRb, _⟩ := hm
  have hcf : CheckFamilyCallAt calls b t E₀ lim B rb :=
    ⟨rc, block, locator, out, mid, after, cs_fam, owner, recAddr, c,
      hrc.mono ev_loc.heap_extends,
      Bytes.repAddressRef_heapMono₂ Core.addrTy ev_loc.heap_extends hownA, hB,
      hrecA, hrb, hcfMem, ev_fam, hsub_fam, hrecRb⟩
  refine ⟨hcf, ?_, ?_⟩
  · intro x hu hnc hnl
    obtain ⟨cs_x, hlt_x, hwx⟩ :=
      walkCallIn_of_check_family_refs hS hH (hrc.mono ev_loc.heap_extends)
        ⟨owner, Bytes.repAddressRef_heapMono₂ Core.addrTy ev_loc.heap_extends hownA, hB⟩
        ⟨recAddr, hrecA, hrb⟩ ev_fam hsub_fam hu hnc hnl
    exact ⟨cs_x, by omega, .inl hwx⟩
  · intro x child hu hchild hlocM
    match Obs.«KernelModeled::check_family».obs ev_fam with
    | .run (v_nqyptozu := clean) (m_rxbgpaux := start) (ev_spdgszmw := strip)
        (ev_txlftlfq := refWalk) (hc1474 := hcs_fam) .. =>
      have hcleanEq : clean = rc := role_ctx_without_axioms_eq_ogc (hrc.mono ev_loc.heap_extends) strip
      subst clean
      have hthrough : Heap.Extends mid start :=
        (ev_fam.call_heap_bounds
          (cl := ⟨"KernelModeled::check_family_refs", [rc, block, locator], start⟩)
          (by rw [hcs_fam]; simp)).1
      obtain ⟨rawBytes, cRb, hHash, hBlake, hSz, hDe, hExact, husedIn⟩ :=
        check_family_refs_checkedIn (calls := calls)
          ⟨owner, Bytes.repAddressRef_heapMono₂ Core.addrTy (ev_loc.heap_extends.trans hthrough) hownA, hB⟩
          ⟨recAddr, Bytes.repAddressRef_heapMono₂ Core.addrTy hthrough hrecA, hrb⟩
          (fun cl hcl => hsub_fam cl (by rw [hcs_fam]; simp [hcl])) refWalk
      obtain ⟨cRb', idx, hcRb', hidxUsed, hget⟩ := hu
      have hcEq : cRb = cRb' :=
        hS.record_eq ((hS.recordOf_eq_recordAt rb).symm.trans hcRb') hHash hBlake hExact
      subst cRb'
      have hEdge := husedIn idx (by rw [Assembly.usedRefIdxs_eq]; exact hidxUsed) x hget
      obtain ⟨_, _, _, _, rawX, cX, extX, haX, ⟨_, evAllow, _⟩, _, _, _, _, _, hact⟩ := hEdge
      have hrcCur := (hrc.mono (ev_loc.heap_extends.trans hthrough)).mono (extX.trans evAllow.heap_extends)
      have haCur := BaseSeams.addr_mono evAllow.heap_extends haX
      rcases hact with ⟨_, hgetci⟩ | ⟨_, _, _, lift, ⟨_, evCov⟩, hne⟩ |
          ⟨_, _, _, _, _, _, lift, ⟨_, evCov⟩, ⟨_, evCtx⟩, ⟨_, evRec, hsubRec⟩, htarget, _⟩
      · exact Or.inl (ordinary_localCanonical_of_get_ci hS hH hchild hlocM hgetci)
      · exact Or.inr ((Claim.walk_covered_lim_spec (hrcCur.mono lift)
          (BaseSeams.addr_mono lift haCur) evCov).2.resolve_left hne)
      · have hpass := lift.trans evCov.heap_extends
        obtain ⟨more, hwalk⟩ := Claim.walk_ctx_lim_spec (hrcCur.mono hpass)
          (BaseSeams.addr_mono hpass haCur) evCtx
        rcases hwalk with rfl | ⟨hcov, _⟩
        · obtain ⟨_, rsX, hmemX, _, _⟩ :=
            Claim.run_check_transitive_lim_spec (hrcCur.mono (hpass.trans more)) htarget evRec
          obtain ⟨rX, hrXMem, hrXAddr⟩ := List.mem_map.mp hmemX
          have hcXEq : rX.c = child := by
            have h1 := hS.record_eq ((hS.recordOf_eq_recordAt x).symm.trans hchild)
              (Core.hashed_mono hsubRec rX.hhashed) (rX.hblake.trans hrXAddr) rX.hdeExact
            exact h1
          rcases rX.hchecked with ⟨msX, hmsX, _⟩ | hdirect
          · rw [hcXEq] at hmsX
            rcases hlocM with ⟨_, hp, _⟩ | ⟨_, hp, _⟩ <;> (rw [hp] at hmsX; cases hmsX)
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨ax, hax, hixAx⟩, _, evCi, _, hsubCi, _⟩ := hdirect
            exact Or.inl (ordinary_localCanonical_of_get_ci hS hH hchild hlocM
              ⟨ax, _, _, _, _, _, hax, hixAx.trans hrXAddr,
                fun cl hcl => hsubRec cl (hsubCi cl hcl), evCi⟩)
        · exact Or.inr hcov

/-- Call-tracked inductive closure of `seeds` under `UsedRef`, `owner`, and non-local uncovered
used references of minimum-`TopWalkCallIn` modeled families. -/
inductive WalkTop (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (seeds : List _root_.Address) : _root_.Address → Prop where
  | seed {a : _root_.Address} : a ∈ seeds → WalkTop calls b t E₀ lim Top seeds a
  | used {v u : _root_.Address} :
      WalkTop calls b t E₀ lim Top seeds v → UsedRef E₀ v u → ¬ Covered t u →
      WalkTop calls b t E₀ lim Top seeds u
  | owner {v : _root_.Address} {c : Ixon.Constant} :
      WalkTop calls b t E₀ lim Top seeds v → recordOf E₀ v = some c → IsProj c →
      WalkTop calls b t E₀ lim Top seeds (Ix.Cert.ownerOf v c)
  | famUsed {B rb x : _root_.Address} :
      WalkTop calls b t E₀ lim Top seeds B →
      ModeledCallAtTopMin calls b t E₀ lim Top B rb →
      UsedRef E₀ rb x → ¬ Covered t x →
      (∀ child, recordOf E₀ x = some child → ¬ LocalMember child B) →
      WalkTop calls b t E₀ lim Top seeds x

theorem walkTop_sub_top {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (hOrd : OrdinaryTop calls b t seeds E₀ lim Top rank)
    {a : _root_.Address} (ha : WalkTop calls b t E₀ lim Top seeds a) : Top a := by
  induction ha with
  | seed hs => exact hOrd.1.seedsTop _ hs
  | used _ hu hnc ih =>
    rcases hOrd.1.closed _ _ ih hu with ⟨hTu, _⟩ | hcov
    · exact hTu
    · exact (hnc hcov).elim
  | owner _ hc hp ih => exact (hOrd.1.owner _ _ ih hc hp).1
  | famUsed _ hm hu hnc hnl _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrefs⟩ := hm
    obtain ⟨_, _, _, child, hchild, hloc | hcov | hTx⟩ := hrefs _ hu
    · exact (hnl child hchild hloc).elim
    · exact (hnc hcov).elim
    · exact hTx

theorem walkTop_has_call {calls : List (Call F)} {b : _root_.Address} {tb : ByteArray}
    {t : RoleTable} {seeds : List _root_.Address} {E₀ : Ixon.Env} {lim : Option Nat}
    {Top : _root_.Address → Prop}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hlim : lim = some 80 ∨ lim = none)
    (hadm : Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t)
    (hnoBindColl : ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls)
    (hseedWalk : ∀ a ∈ seeds, ∃ cs, TopWalkCallIn calls b t lim a cs)
    {a : _root_.Address} (ha : WalkTop calls b t E₀ lim Top seeds a) :
    ∃ cs, TopWalkCallIn calls b t lim a cs := by
  have hncAt : ∀ x, ¬ Covered t x → ¬ Claim.CoveredAt t lim x := by
    intro x hnc hc
    apply hnc
    rcases hc with ⟨ro, had, ⟨hw, _⟩ | ⟨_, hw⟩⟩
    · exact ⟨ro, had, Or.inl hw⟩
    · exact ⟨ro, had, Or.inr ((Claim.anchorCoveredRole_mem_coveredAnchors ro).mp hw)⟩
  induction ha with
  | seed hs => exact hseedWalk _ hs
  | used _ hu hnc ih =>
    obtain ⟨cs, hw⟩ := ih
    obtain ⟨cs_u, _, hwu⟩ := topWalkCallIn_usedRef hS hlim hadm hnoBindColl hw hu (hncAt _ hnc)
    exact ⟨cs_u, hwu⟩
  | owner _ hc hp ih =>
    obtain ⟨cs, hw⟩ := ih
    obtain ⟨cs_b, _, hwb⟩ := topWalkCallIn_owner hS hlim hadm hnoBindColl hw hc hp
    exact ⟨cs_b, hwb⟩
  | famUsed _ hm hu hnc hnl _ =>
    obtain ⟨_, hfamWalk, _⟩ := modeledCallAtTopMin_facts hS hH hm
    obtain ⟨cs_x, _, hwx⟩ := hfamWalk _ hu (hncAt _ hnc) hnl
    exact ⟨cs_x, hwx⟩

/-- Whether `B` is a first-time modeled inductive block unit under `WalkTop` with a minimum-call
family check. -/
def IsModeledUnitTopMin (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (envT : Env .anon) (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (seeds : List _root_.Address) (B : _root_.Address) : Prop :=
  WalkTop calls b t E₀ lim Top seeds B ∧ OrdinaryIndBlock E₀ B ∧
  (∃ cb, recordOf E₀ B = some cb ∧ InLogic cb ∧ ∃ x, ConstAddrOf B cb x ∧ ¬ StoredAt t envT x) ∧
  (∃ rb, ModeledCallAtTopMin calls b t E₀ lim Top B rb)

/-- Canonical minimum-call family selector over `WalkTop`. -/
noncomputable def ordinaryFamTopMin (calls : List (Call F)) (b : _root_.Address) (t : RoleTable)
    (envT : Env .anon) (E₀ : Ixon.Env) (lim : Option Nat) (Top : _root_.Address → Prop)
    (seeds : List _root_.Address) (B : _root_.Address) : Option _root_.Address := by
  classical
  exact if h : IsModeledUnitTopMin calls b t envT E₀ lim Top seeds B
    then some (Classical.choose h.2.2.2)
    else none

theorem ordinaryFamTopMin_spec {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {envT : Env .anon} {E₀ : Ixon.Env} {lim : Option Nat} {Top : _root_.Address → Prop}
    {seeds : List _root_.Address} {B rb : _root_.Address}
    (h : ordinaryFamTopMin calls b t envT E₀ lim Top seeds B = some rb) :
    WalkTop calls b t E₀ lim Top seeds B ∧ OrdinaryIndBlock E₀ B ∧
    (∃ cb, recordOf E₀ B = some cb ∧ InLogic cb ∧ ∃ x, ConstAddrOf B cb x ∧ ¬ StoredAt t envT x) ∧
    ModeledCallAtTopMin calls b t E₀ lim Top B rb := by
  classical
  dsimp only [ordinaryFamTopMin] at h
  split at h
  · next hM =>
    have hEq : Classical.choose hM.2.2.2 = rb := Option.some.inj h
    rw [← hEq]
    exact ⟨hM.1, hM.2.1, hM.2.2.1, Classical.choose_spec hM.2.2.2⟩
  · cases h

private theorem covered_storedAt_ogc {t : RoleTable} {R : Ixon.Env} {envT : Env .anon}
    (hshape : TableShape.{u} t (fun _ => True) R envT) (htwf : t.wf = true)
    {x : _root_.Address} (hcov : Covered t x) : StoredAt t envT x := by
  obtain ⟨ro, had, hw⟩ := hcov
  have hmemGrp : ro ∈ Ix.SpecDigest.groups.getD (Ix.SpecDigest.groupOf ro) [] := by
    cases ro <;> decide
  have hkey : keyOf t x = .role ro := Core.keyOf_of_addressOf htwf had
  have hfind : ∃ ci, envT.find? (.role ro) = some ci := by
    rcases hw with hw | ha
    · obtain ⟨ci, hf, _⟩ := hshape.kept (Ix.SpecDigest.groupOf ro) ro x trivial hmemGrp (Or.inl (Or.inl hw)) had
      exact ⟨ci, hf⟩
    · rcases coveredAnchors_mem_shape_or_prelude ro ha with hs | hp
      · obtain ⟨ci, hf, _⟩ := hshape.kept (Ix.SpecDigest.groupOf ro) ro x trivial hmemGrp (Or.inl (Or.inr hs)) had
        exact ⟨ci, hf⟩
      · obtain ⟨ci, hf, _⟩ := hshape.preludeKept (Ix.SpecDigest.groupOf ro) ro x trivial hmemGrp hp had
        exact ⟨ci, hf⟩
  obtain ⟨ci, hfind⟩ := hfind
  exact ⟨ci, Env.find?_mem hfind, (Env.find?_name hfind).trans hkey.symm⟩

private theorem not_storedAt_iprj0_of_unstored {t : RoleTable} {E₀ R : Ixon.Env} {envT : Env .anon}
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {ind₀ : Ixon.Inductive}
    (hagree : StoresAgree R E₀)
    (hwhole : ∀ (E : Ixon.Env), StoresAgree R E →
      ∀ (a B' : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (envT.find? (keyOf t a)).isSome = true → recordOf E a = some c →
        Ix.Cert.ownerOf a c = B' → B' ≠ a → recordOf E B' = some cb → cb.info = .muts ms →
        BlockStored t envT B' ms)
    (hcb : recordOf E₀ B = some cb) (hms : cb.info = .muts ms)
    (_hm0 : ms[0]? = some (.indc ind₀))
    (hrec0 : recordOf E₀ (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀)))
    (hun : ∃ y, ConstAddrOf B cb y ∧ ¬ StoredAt t envT y) :
    ¬ StoredAt t envT (Core.iprjAddr B 0) := by
  intro hst0
  have hfind0 : (envT.find? (keyOf t (Core.iprjAddr B 0))).isSome = true := by
    obtain ⟨ci, hci, hname⟩ := hst0
    unfold Env.find?
    exact List.find?_isSome.mpr ⟨ci, hci, by simpa using hname⟩
  have hne : B ≠ Core.iprjAddr B 0 := by
    intro heq
    rw [← heq, hcb] at hrec0
    have hi := congrArg Ixon.Constant.info (Option.some.inj hrec0)
    rw [hms] at hi; simp [memberProjection] at hi
  have hblk := hwhole E₀ hagree (Core.iprjAddr B 0) B (memberProjection B 0 (.indc ind₀)) cb ms
    hfind0 hrec0 (by simp [Ix.Cert.ownerOf, memberProjection]) hne hcb hms
  have hstoredOfFind : ∀ {y : _root_.Address}, (envT.find? (keyOf t y)).isSome = true → StoredAt t envT y := by
    intro y hy
    obtain ⟨ciY, hfindY⟩ := Option.isSome_iff_exists.mp hy
    have hlistY : envT.consts.find? (fun c => c.name == keyOf t y) = some ciY := hfindY
    exact ⟨ciY, List.mem_of_find?_eq_some hlistY,
      beq_iff_eq.mp (@List.find?_some _ (fun c : ConstantInfo .anon => c.name == keyOf t y) ciY envT.consts hlistY)⟩
  obtain ⟨y, hy, hns⟩ := hun
  apply hns
  rcases hy with ⟨rfl, hs⟩ | ⟨msY, iY, mY, hmsY, hmiY, hyMem | ⟨indY, jY, rfl, hjY, hyCtor⟩⟩
  · unfold Standalone at hs; rw [hms] at hs
    rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · have := Ixon.ConstantInfo.muts.inj (hmsY.symm.trans hms); subst msY; subst hyMem
    exact hstoredOfFind (hblk iY mY hmiY).1
  · have := Ixon.ConstantInfo.muts.inj (hmsY.symm.trans hms); subst msY; subst hyCtor
    exact hstoredOfFind ((hblk iY (.indc indY) hmiY).2 indY jY rfl hjY)

/-- **Unconditional typing-half `TopGraph` + `OrdinaryFamGraph` over `WalkTop`**:
discharges ALL graph, freshness, injectivity, local-canonicality, and rank-acyclicity obligations
for both `check` and `checkEnv` claims with ZERO residual hypotheses. -/
theorem ordinaryFamGraph_of_walkTop_uncond
    {calls : List (Call F)} {b : _root_.Address} {t : RoleTable}
    {seeds : List _root_.Address} {E₀ R : Ixon.Env} {envT : Env .anon}
    {lim : Option Nat} {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    (hbound : Bounded calls)
    (hOrd : OrdinaryTop calls b t seeds E₀ lim Top rank)
    (hG : TopGraph t E₀ seeds Top rank)
    (hseedWalk : ∀ a ∈ seeds, ∃ cs, TopWalkCallIn calls b t lim a cs)
    (hnoBindColl : ∀ tb, Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨b, tb⟩ = .ok t →
      ¬ ({ env := ({} : Ixon.Env), trees := [] } : View).HashedCollision [tb] calls)
    (hshape : TableShape.{u} t (fun _ => True) R envT)
    (hfacts : OrdinaryFacts.{u} t (fun _ => True) R envT)
    (hagree : StoresAgree R E₀) :
    let Top' := WalkTop calls b t E₀ lim Top seeds
    let fam := ordinaryFamTopMin calls b t envT E₀ lim Top seeds
    let twin := ordinaryTwin E₀ Top' fam (ordinaryIsTwinOf calls b t E₀ lim Top' envT)
    ∃ rank' : _root_.Address → Nat,
      (∀ a, Top' a → Top a) ∧
      TopGraph t E₀ seeds Top' rank' ∧
      OrdinaryFamGraph t envT E₀ Top' rank' fam twin := by
  classical
  intro Top' fam twin
  obtain ⟨tb, hadm⟩ := hOrd.1.table
  have hncBind := hnoBindColl tb hadm
  have hS := hOrd.1.runStore
  have hH := hOrd.1.hashedStored
  have hlim := hOrd.1.topLim
  have hnoColl := ordinary_noColl_of_ordinaryTop hOrd
  have htwf : t.wf = true := hfacts.envInv.tableWf
  have hsubTop : ∀ a, Top' a → Top a := fun _ ha => walkTop_sub_top hOrd ha
  have hhasCall : ∀ a, Top' a → ∃ cs, TopWalkCallIn calls b t lim a cs :=
    fun _ ha => walkTop_has_call hS hH hlim hadm hncBind hseedWalk ha
  have hCovStored : ∀ x, Covered t x → StoredAt t envT x :=
    fun _ hc => covered_storedAt_ogc hshape htwf hc
  have hncAt : ∀ x, ¬ Covered t x → ¬ Claim.CoveredAt t lim x := by
    intro x hnc hc
    apply hnc
    rcases hc with ⟨ro, had, ⟨hw, _⟩ | ⟨_, hw⟩⟩
    · exact ⟨ro, had, Or.inl hw⟩
    · exact ⟨ro, had, Or.inr ((Claim.anchorCoveredRole_mem_coveredAnchors ro).mp hw)⟩
  have hfamRec : ∀ B rb, fam B = some rb →
      ∃ crb rs, OrdinaryFamRecRecord E₀ rb crb rs ∧ 1 < rs.size := by
    intro B rb hfb
    obtain ⟨_, _, _, hm⟩ := ordinaryFamTopMin_spec hfb
    obtain ⟨_, _, _, _, _, _, _, recAddr, _, _, _, _, _, _, _, _, _, _, _, _, hrbEq, _, _, _, _, hchk, hrec, _⟩ := hm
    rw [← hrbEq] at hrec ⊢
    exact ⟨_, ordinaryFamRecRecord_of_checkedRecord hS hH hrec hchk hnoColl⟩
  have hfamUnclaimed : ∀ B rb, fam B = some rb → Unclaimed fam B := by
    intro B rb hfb B' hfb'
    have hInd := (ordinaryFamTopMin_spec hfb).2.1
    obtain ⟨crb', rs', hR', hGt1⟩ := hfamRec B' B hfb'
    exact hR'.not_indBlock (by omega) hInd
  have hfamCF : ∀ B rb, fam B = some rb → CheckFamilyCallAt calls b t E₀ lim B rb := by
    intro B rb hfb
    exact (modeledCallAtTopMin_facts hS hH (ordinaryFamTopMin_spec hfb).2.2.2).1
  have hfamInj : ∀ B B' rb x crb, fam B = some rb → fam B' = some rb →
      recordOf E₀ rb = some crb → ConstAddrOf rb crb x → B = B' :=
    fun B B' rb _ _ h1 h2 _ _ => ordinary_famInj_uncond hS hH hbound (hfamCF B rb h1) (hfamCF B' rb h2)
  have hfamFresh : ∀ B rb crb x, fam B = some rb → recordOf E₀ rb = some crb →
      ConstAddrOf rb crb x → ¬ StoredAt t envT x := by
    intro B rb crb x hfb hcrb hx
    have hBns : ∀ cb, recordOf E₀ B = some cb → ∃ y, ConstAddrOf B cb y ∧ ¬ StoredAt t envT y := by
      intro cb hcb
      obtain ⟨cb', hcb', _, y, hy, hns⟩ := (ordinaryFamTopMin_spec hfb).2.2.1
      exact ⟨y, Option.some.inj (hcb'.symm.trans hcb) ▸ hy, hns⟩
    exact ordinary_famFresh_uncond hS hH hbound (hfamCF B rb hfb) hfacts.envInv hagree
      hfacts.whole hshape.reading.provenance hBns hcrb hx
  have hfamInd0 : ∀ B rb, fam B = some rb →
      ∃ ind₀, recordOf E₀ (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀)) ∧
        UsedRef E₀ rb (Core.iprjAddr B 0) ∧ ¬ Covered t (Core.iprjAddr B 0) := by
    intro B rb hfb
    obtain ⟨cb, ms, ind₀, _, _, _, _, _, hcbE, hmsB, hm0, _, hrec0, _, _, _, _, _, _, _, _, hu0⟩ :=
      checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbound (hfamCF B rb hfb)
    obtain ⟨cb', hcb', _, y, hy, hns⟩ := (ordinaryFamTopMin_spec hfb).2.2.1
    have hEq := Option.some.inj (hcb'.symm.trans hcbE)
    have hns0 : ¬ StoredAt t envT (Core.iprjAddr B 0) :=
      not_storedAt_iprj0_of_unstored hagree hfacts.whole hcbE hmsB hm0 hrec0 ⟨y, hEq ▸ hy, hns⟩
    exact ⟨ind₀, hrec0, hu0, fun hc => hns0 (hCovStored _ hc)⟩
  have htwinCF : ∀ rb' B, twin rb' = some B →
      Top' rb' ∧ Unclaimed fam rb' ∧ fam rb' = none ∧
      (∃ crb' rs', OrdinaryFamRecRecord E₀ rb' crb' rs' ∧ rs'.size ≠ 0) ∧
      CheckFamilyCallAt calls b t E₀ lim B rb' := by
    intro rb' B htw
    obtain ⟨hT', hU', hR', _, hcf⟩ := ordinaryTwin_spec (by exact htw)
    have hfn : fam rb' = none := by
      cases hfb : fam rb' with
      | none => rfl
      | some rb =>
        obtain ⟨crb', rs', hRec', hne⟩ := hR'
        exact (hRec'.not_indBlock (Nat.pos_of_ne_zero hne) (ordinaryFamTopMin_spec hfb).2.1).elim
    exact ⟨hT', hU', hfn, hR', hcf⟩
  have hConstCases : ∀ {A : _root_.Address} {c : Ixon.Constant} {x : _root_.Address},
      Top' A → recordOf E₀ A = some c → ConstAddrOf A c x →
      (x = A ∧ Standalone c) ∨
      (∃ P, recordOf E₀ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = A) := by
    intro A c x hTA hc hx
    rcases hx with h1 | ⟨ms, i, m, hms, hm, hxm⟩
    · exact Or.inl h1
    · obtain ⟨hmem, hctor⟩ := hG.members A c ms (hsubTop A hTA) hc hms i m hm
      rcases hxm with rfl | ⟨ind, j, rfl, hj, rfl⟩
      · exact Or.inr ⟨_, hmem, memberProjection_isProj A i m, ownerOf_memberProjection _ A i m⟩
      · exact Or.inr ⟨_, hctor ind j rfl hj, constructorProjection_isProj A i j, ownerOf_constructorProjection _ A i j⟩
  have hFamConstProj : ∀ {B rb x : _root_.Address} {crb : Ixon.Constant},
      fam B = some rb → recordOf E₀ rb = some crb → ConstAddrOf rb crb x →
      ∃ P, recordOf E₀ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = rb := by
    intro B rb x crb hfb hcrb hx
    obtain ⟨crb', rs, hR, _⟩ := hfamRec B rb hfb
    have hEq := Option.some.inj (hR.record.symm.trans hcrb)
    subst hEq
    rcases hx with ⟨-, hs⟩ | ⟨ms, i, m, hms, hm, hxm⟩
    · exact (standalone_not_block hs ⟨rs, hR.muts⟩).elim
    · have hmsEq := Ixon.ConstantInfo.muts.inj (hms.symm.trans hR.muts)
      subst ms
      rcases hxm with rfl | ⟨ind, j, rfl, _, _⟩
      · exact ⟨_, hR.members i m hm, memberProjection_isProj rb i m, ownerOf_memberProjection _ rb i m⟩
      · obtain ⟨r', hbad⟩ := hR.recs (.indc ind) (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm))
        cases hbad
  have hOwnNotSelf : ∀ u v rb x, Top' u → fam v = some rb → u ≠ v → Unclaimed fam u →
      OrdinaryOwns E₀ fam u x → ∀ cb, recordOf E₀ v = some cb → ¬ ConstAddrOf v cb x := by
    intro u v rb x hTu hfv hne _ hown cb hcb hxv
    have hTv : Top' v := (ordinaryFamTopMin_spec hfv).1
    obtain ⟨cu, hcu, hca | ⟨rbu, crbu, hfbu, hcrbu, hru⟩⟩ := hown
    · rcases hConstCases hTu hcu hca with ⟨rfl, hsu⟩ | ⟨Pu, hPu, hPpu, hPou⟩
      · rcases hConstCases hTv hcb hxv with ⟨rfl, _⟩ | ⟨Pv, hPv, hPpv, _⟩
        · exact hne rfl
        · rw [hcu] at hPv
          exact standalone_not_proj (Option.some.inj hPv ▸ hsu) hPpv
      · rcases hConstCases hTv hcb hxv with ⟨rfl, hsv⟩ | ⟨Pv, hPv, _, hPov⟩
        · rw [hcb] at hPu
          exact standalone_not_proj (Option.some.inj hPu ▸ hsv) hPpu
        · rw [hPu] at hPv
          have eP := Option.some.inj hPv
          exact hne (hPou.symm.trans (eP ▸ hPov))
    · obtain ⟨Pu, hPu, hPpu, hPou⟩ := hFamConstProj hfbu hcrbu hru
      rcases hConstCases hTv hcb hxv with ⟨rfl, hsv⟩ | ⟨Pv, hPv, _, hPov⟩
      · rw [hcb] at hPu
        exact standalone_not_proj (Option.some.inj hPu ▸ hsv) hPpu
      · rw [hPu] at hPv
        have eP := Option.some.inj hPv
        have hrv : rbu = v := hPou.symm.trans (eP ▸ hPov)
        exact hfamUnclaimed v rb hfv u (hrv ▸ hfbu)
  have hOwnLe : ∀ u x, Top' u → Unclaimed fam u → OrdinaryOwns E₀ fam u x →
      (∃ cs_x, TopWalkCallIn calls b t lim x cs_x) →
      minTopWalkSize calls b t lim u ≤ minTopWalkSize calls b t lim x := by
    intro u x hTu _ hown hex_x
    obtain ⟨cu, hcu, hca | ⟨rbu, crbu, hfbu, hcrbu, hru⟩⟩ := hown
    · rcases hConstCases hTu hcu hca with ⟨rfl, _⟩ | ⟨P, hP, hPp, hPo⟩
      · exact Nat.le_refl _
      · have hlt := minTopWalkSize_owner_lt hS hlim hadm hncBind hex_x hP hPp
        rw [hPo] at hlt
        exact Nat.le_of_lt hlt
    · obtain ⟨P, hP, hPp, hPo⟩ := hFamConstProj hfbu hcrbu hru
      have hlt1 := minTopWalkSize_owner_lt hS hlim hadm hncBind hex_x hP hPp
      rw [hPo] at hlt1
      have hex_rbu : ∃ cs, TopWalkCallIn calls b t lim rbu cs := by
        obtain ⟨cs_x, _, hwx⟩ := minTopWalkSize_spec hex_x
        obtain ⟨cs_r, _, hwr⟩ := topWalkCallIn_owner hS hlim hadm hncBind hwx hP hPp
        rw [hPo] at hwr
        exact ⟨cs_r, hwr⟩
      obtain ⟨ind₀, hrec0, hu0, hnc0⟩ := hfamInd0 u rbu hfbu
      have hlt2 := minTopWalkSize_usedRef_lt hS hlim hadm hncBind hex_rbu hu0 (hncAt _ hnc0)
      have hex_0 : ∃ cs, TopWalkCallIn calls b t lim (Core.iprjAddr u 0) cs := by
        obtain ⟨cs_r, _, hwr⟩ := minTopWalkSize_spec hex_rbu
        obtain ⟨cs_0, _, hw0⟩ := topWalkCallIn_usedRef hS hlim hadm hncBind hwr hu0 (hncAt _ hnc0)
        exact ⟨cs_0, hw0⟩
      have hlt3 := minTopWalkSize_owner_lt hS hlim hadm hncBind hex_0 hrec0
        (memberProjection_isProj u 0 (.indc ind₀))
      rw [ownerOf_memberProjection] at hlt3
      omega
  have hAcyclic : ∀ u, ¬ Relation.TransGen (OrdinaryRankEdge t envT E₀ Top' fam twin) u u := by
    refine acyclic_of_natMeasure (μ := minTopWalkSize calls b t lim) ?_
    intro u v hedge
    rcases hedge with ⟨hv, hu, hused, hncov⟩ | ⟨hv, c, hc, hp, rfl⟩ | ⟨hfu, hv⟩ |
        ⟨htw, rb, hfu⟩ | ⟨rb, x, hfv, hused, hok, hns, hncov, hu, hUu, hown, hne⟩
    · exact minTopWalkSize_usedRef_lt hS hlim hadm hncBind (hhasCall v hv) hused (hncAt u hncov)
    · exact minTopWalkSize_owner_lt hS hlim hadm hncBind (hhasCall v hv) hc hp
    · obtain ⟨ind₀, hrec0, hu0, hnc0⟩ := hfamInd0 u v hfu
      have hlt1 := minTopWalkSize_usedRef_lt hS hlim hadm hncBind (hhasCall v hv) hu0 (hncAt _ hnc0)
      have hex0 : ∃ cs, TopWalkCallIn calls b t lim (Core.iprjAddr u 0) cs := by
        obtain ⟨cs_v, _, hwv⟩ := minTopWalkSize_spec (hhasCall v hv)
        obtain ⟨cs_0, _, hw0⟩ := topWalkCallIn_usedRef hS hlim hadm hncBind hwv hu0 (hncAt _ hnc0)
        exact ⟨cs_0, hw0⟩
      have hlt2 := minTopWalkSize_owner_lt hS hlim hadm hncBind hex0 hrec0
        (memberProjection_isProj u 0 (.indc ind₀))
      rw [ownerOf_memberProjection] at hlt2
      exact Nat.lt_trans hlt2 hlt1
    · obtain ⟨hvTop, _, _, _, hcfTw⟩ := htwinCF v u htw
      obtain ⟨cb, ms, ind₀, _, _, _, _, _, hcbE, hmsB, hm0, _, hrec0, _, _, _, _, _, _, _, _, hu0⟩ :=
        checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbound hcfTw
      obtain ⟨cb', hcb', _, y, hy, hnsY⟩ := (ordinaryFamTopMin_spec hfu).2.2.1
      have hEq := Option.some.inj (hcb'.symm.trans hcbE)
      have hns0 : ¬ StoredAt t envT (Core.iprjAddr u 0) :=
        not_storedAt_iprj0_of_unstored hagree hfacts.whole hcbE hmsB hm0 hrec0 ⟨y, hEq ▸ hy, hnsY⟩
      have hnc0 : ¬ Covered t (Core.iprjAddr u 0) := fun hc => hns0 (hCovStored _ hc)
      have hlt1 := minTopWalkSize_usedRef_lt hS hlim hadm hncBind (hhasCall v hvTop) hu0 (hncAt _ hnc0)
      have hex0 : ∃ cs, TopWalkCallIn calls b t lim (Core.iprjAddr u 0) cs := by
        obtain ⟨cs_v, _, hwv⟩ := minTopWalkSize_spec (hhasCall v hvTop)
        obtain ⟨cs_0, _, hw0⟩ := topWalkCallIn_usedRef hS hlim hadm hncBind hwv hu0 (hncAt _ hnc0)
        exact ⟨cs_0, hw0⟩
      have hlt2 := minTopWalkSize_owner_lt hS hlim hadm hncBind hex0 hrec0
        (memberProjection_isProj u 0 (.indc ind₀))
      rw [ownerOf_memberProjection] at hlt2
      exact Nat.lt_trans hlt2 hlt1
    · have hnotSelf := hOwnNotSelf u v rb x hu hfv hne hUu hown
      have hhm := (ordinaryFamTopMin_spec hfv).2.2.2
      obtain ⟨_, hfamWalk, hfamLoc⟩ := modeledCallAtTopMin_facts hS hH hhm
      have hnl : ∀ child, recordOf E₀ x = some child → ¬ LocalMember child v := by
        intro child hchild hlocM
        rcases hfamLoc x child hused hchild hlocM with ⟨cb, hcb, hca⟩ | hcovAt
        · exact hnotSelf cb hcb hca
        · exact hncAt x hncov hcovAt
      obtain ⟨cs_x, hlt_x, hwx⟩ := hfamWalk x hused (hncAt x hncov) hnl
      have hle_x := minTopWalkSize_le hwx
      exact Nat.lt_of_le_of_lt (hOwnLe u x hu hUu hown ⟨cs_x, hwx⟩) (Nat.lt_of_le_of_lt hle_x hlt_x)
  -- Topological ranking via `exists_rank_of_acyclic`
  have hTopMem : ∀ a, Top' a → a ∈ E₀.consts.toList.map (·.1) := by
    intro a ha
    obtain ⟨c, hc⟩ := hG.record a (hsubTop a ha)
    unfold recordOf at hc
    cases hl : E₀.consts.get? a with
    | none => rw [hl] at hc; cases hc
    | some lc =>
      have hmem : (a, lc) ∈ E₀.consts.toList := by
        refine Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_
        rw [← Std.HashMap.get?_eq_getElem?]
        exact hl
      exact List.mem_map.mpr ⟨(a, lc), hmem, rfl⟩
  have hEdgeClosed : ∀ u v, OrdinaryRankEdge t envT E₀ Top' fam twin u v →
      u ∈ E₀.consts.toList.map (·.1) ∧ v ∈ E₀.consts.toList.map (·.1) := by
    intro u v he
    rcases he with ⟨hv, hu, _, _⟩ | ⟨hv, c, hc, hp, rfl⟩ | ⟨hfu, hv⟩ | ⟨htw, rb, hfu⟩ |
        ⟨rb, _, hfv, _, _, _, _, hu, _, _, _⟩
    · exact ⟨hTopMem u hu, hTopMem v hv⟩
    · exact ⟨hTopMem _ (WalkTop.owner hv hc hp), hTopMem v hv⟩
    · exact ⟨hTopMem u (ordinaryFamTopMin_spec hfu).1, hTopMem v hv⟩
    · exact ⟨hTopMem u (ordinaryFamTopMin_spec hfu).1, hTopMem v (htwinCF v u htw).1⟩
    · exact ⟨hTopMem u hu, hTopMem v (ordinaryFamTopMin_spec hfv).1⟩
  obtain ⟨rank', hrank'⟩ :=
    exists_rank_of_acyclic (E₀.consts.toList.map (·.1))
      (OrdinaryRankEdge t envT E₀ Top' fam twin) hEdgeClosed hAcyclic
  refine ⟨rank', hsubTop, ?_, ?_⟩
  · -- `TopGraph t E₀ seeds Top' rank'`
    exact
      { seedsTop := fun a ha => WalkTop.seed ha
        record := fun a ha => hG.record a (hsubTop a ha)
        closed := fun a x ha hu => by
          by_cases hcov : Covered t x
          · exact Or.inr hcov
          · have hTx : Top' x := WalkTop.used ha hu hcov
            exact Or.inl ⟨hTx, hrank' x a (Or.inl ⟨ha, hTx, hu, hcov⟩)⟩
        owner := fun a c ha hc hp =>
          ⟨WalkTop.owner ha hc hp, hrank' _ a (Or.inr (Or.inl ⟨ha, c, hc, hp, rfl⟩))⟩
        seedLogic := hG.seedLogic
        standing := fun a c ha => hG.standing a c (hsubTop a ha)
        projMember := fun a c ha => hG.projMember a c (hsubTop a ha)
        members := fun a c ms ha => hG.members a c ms (hsubTop a ha) }
  · -- `OrdinaryFamGraph t envT E₀ Top' rank' fam twin`
    refine
      { famBlock := fun B rb hfb => (ordinaryFamTopMin_spec hfb).1
        famUnit := fun B rb hfb => ⟨hfamUnclaimed B rb hfb, (ordinaryFamTopMin_spec hfb).2.2.1⟩
        famRecord := fun B rb hfb => by
          obtain ⟨crb, rs, hR, _⟩ := hfamRec B rb hfb
          exact ⟨crb, rs, hR⟩
        famAfter := fun B rb hfb hTrb => hrank' B rb (Or.inr (Or.inr (Or.inl ⟨hfb, hTrb⟩)))
        famInj := hfamInj
        famFresh := hfamFresh
        famClosed := fun B rb x hfb hu hok => by
          by_cases hst : StoredAt t envT x
          · exact Or.inl hst
          by_cases hcov : Covered t x
          · exact Or.inr (Or.inl hcov)
          have hhm := (ordinaryFamTopMin_spec hfb).2.2.2
          obtain ⟨_, _, hfamLoc⟩ := modeledCallAtTopMin_facts hS hH hhm
          by_cases hlocEx : ∃ child, recordOf E₀ x = some child ∧ LocalMember child B
          · obtain ⟨child, hchild, hlocM⟩ := hlocEx
            rcases hfamLoc x child hu hchild hlocM with ⟨cb, hcb, hca⟩ | hcovAt
            · exact Or.inr (Or.inr (Or.inl ⟨cb, hcb, hca⟩))
            · exact (hncAt x hcov hcovAt).elim
          · have hnl : ∀ child, recordOf E₀ x = some child → ¬ LocalMember child B :=
              fun child hc hl => hlocEx ⟨child, hc, hl⟩
            have hTx : Top' x := WalkTop.famUsed (ordinaryFamTopMin_spec hfb).1 hhm hu hcov hnl
            obtain ⟨cx, hcx, hnb, hlogx, hlogB⟩ := hok
            -- Determine the owning unit `D` of `x` (either `x` itself or `ownerOf x cx`, possibly claimed)
            have hresolve : ∀ (D0 : _root_.Address) (cD0 : Ixon.Constant),
                Top' D0 → recordOf E₀ D0 = some cD0 → ConstAddrOf D0 cD0 x →
                (∃ cb, recordOf E₀ B = some cb ∧ ConstAddrOf B cb x) ∨
                (∃ crb, recordOf E₀ rb = some crb ∧ ConstAddrOf rb crb x) ∨
                ∃ D, Top' D ∧ Unclaimed fam D ∧ rank' D < rank' B ∧ OrdinaryOwns E₀ fam D x := by
              intro D0 cD0 hTD0 hcD0 hcaD0
              by_cases hclaimed : ∃ B0, fam B0 = some D0
              · obtain ⟨B0, hfB0⟩ := hclaimed
                by_cases hEqB : B0 = B
                · subst hEqB
                  have hD0Eq : D0 = rb := Option.some.inj (hfB0.symm.trans hfb)
                  subst hD0Eq
                  exact Or.inr (Or.inl ⟨cD0, hcD0, hcaD0⟩)
                · have hTB0 := (ordinaryFamTopMin_spec hfB0).1
                  have hUB0 := hfamUnclaimed B0 D0 hfB0
                  obtain ⟨cB0, hcB0, _⟩ := (ordinaryFamTopMin_spec hfB0).2.2.1
                  have hownB0 : OrdinaryOwns E₀ fam B0 x :=
                    ⟨cB0, hcB0, Or.inr ⟨D0, cD0, hfB0, hcD0, hcaD0⟩⟩
                  have hEdge : OrdinaryRankEdge t envT E₀ Top' fam twin B0 B :=
                    Or.inr (Or.inr (Or.inr (Or.inr ⟨rb, x, hfb, hu, ⟨cx, hcx, hnb, hlogx, hlogB⟩,
                      hst, hcov, hTB0, hUB0, hownB0, hEqB⟩)))
                  exact Or.inr (Or.inr ⟨B0, hTB0, hUB0, hrank' B0 B hEdge, hownB0⟩)
              · have hUD0 : Unclaimed fam D0 := fun B0 h => hclaimed ⟨B0, h⟩
                by_cases hEqB : D0 = B
                · subst hEqB
                  exact Or.inl ⟨cD0, hcD0, hcaD0⟩
                · have hownD0 : OrdinaryOwns E₀ fam D0 x := ⟨cD0, hcD0, Or.inl hcaD0⟩
                  have hEdge : OrdinaryRankEdge t envT E₀ Top' fam twin D0 B :=
                    Or.inr (Or.inr (Or.inr (Or.inr ⟨rb, x, hfb, hu, ⟨cx, hcx, hnb, hlogx, hlogB⟩,
                      hst, hcov, hTD0, hUD0, hownD0, hEqB⟩)))
                  exact Or.inr (Or.inr ⟨D0, hTD0, hUD0, hrank' D0 B hEdge, hownD0⟩)
            rcases kind_cases cx with hsa | hpr | hbl
            · rcases hresolve x cx hTx hcx (Or.inl ⟨rfl, hsa⟩) with h1 | h2 | h3
              · exact Or.inr (Or.inr (Or.inl h1))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
            · have hTOwn : Top' (Ix.Cert.ownerOf x cx) := WalkTop.owner hTx hcx hpr
              obtain ⟨cbOwn, hcbOwn, hcaOwn⟩ := hG.projMember x cx (hsubTop x hTx) hcx hpr
              rcases hresolve (Ix.Cert.ownerOf x cx) cbOwn hTOwn hcbOwn hcaOwn with h1 | h2 | h3
              · exact Or.inr (Or.inr (Or.inl h1))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h3)))
            · exact (hnb hbl).elim
        twinBlock := fun rb' B htw => by
          cases hfb : fam B with
          | none => exact Or.inr rfl
          | some rb =>
            have hU' := (htwinCF rb' B htw).2.1
            have hne : rb' ≠ rb := fun hEq => hU' B (hEq ▸ hfb)
            have hEdge : OrdinaryRankEdge t envT E₀ Top' fam twin B rb' :=
              Or.inr (Or.inr (Or.inr (Or.inl ⟨htw, rb, hfb⟩)))
            exact Or.inl ⟨rb, rfl, hne, hrank' B rb' hEdge⟩
        twinWalked := fun rb' B htw =>
          ⟨(htwinCF rb' B htw).1, (htwinCF rb' B htw).2.1, (htwinCF rb' B htw).2.2.1⟩
        twinRecord := fun rb' B htw => (htwinCF rb' B htw).2.2.2.1 }

/-! ## Section 3: Unconditional Binding Groups (`OrdinaryGroupBridgeFacts` + `ordinaryGroupGraph_uncond`) -/

section BindingSection3

/-! ### 3.1 Root safety, inert-role exclusion, and `OrdinaryPayloadFacts` -/

private theorem rs_loaded_proj_eq_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀)
    {info : Ixon.ConstantInfo} (hwf : info.wireWF)
    (hhp : Hashed calls (Ixon.serConstant ⟨info, #[], #[], #[], #[]⟩))
    {raw : ByteArray} {c : Ixon.Constant} (hh : Hashed calls raw)
    (hb : _root_.Address.blake3Pure raw = Core.projAddr info)
    (hde : Ixon.deConstantExact raw = .ok c) :
    c = ⟨info, #[], #[], #[], #[]⟩ := by
  have hraw : raw = Ixon.serConstant ⟨info, #[], #[], #[], #[]⟩ :=
    hS.hashed_inj hh hhp (hb.trans rfl)
  subst hraw
  have hrt := Ixon.Verify.deConstantExact_serConstant _ (Ingress.emptyTablesConstant_wireWF.mpr hwf)
  exact Except.ok.inj (hde.symm.trans hrt)

private theorem get_ci_dprj_block_kinds_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀)
    {i : UInt64} {B : _root_.Address} (hB : B.hash.size = 32)
    (hhp : Hashed calls (Ixon.serConstant ⟨.dPrj ⟨i, B⟩, #[], #[], #[], #[]⟩))
    {ap ptr : SV} {h h' : Heap F} {cs : List (Call F)}
    (ha : BaseSeams.addr h ap (Core.projAddr (.dPrj ⟨i, B⟩)))
    (ev : ObsFn Obs.W "Ingress::get_ci" [ap] h ptr h' cs) (hsub : ∀ cl ∈ cs, cl ∈ calls) :
    ∃ (x r : SV) (h₁ h₂ : Heap F) (cs₁ : List (Call F)),
      BaseSeams.addr h₁ x B ∧ ObsFn Obs.W "KernelCheck::check_block_member_kinds" [x] h₁ r h₂ cs₁ ∧
      (∀ cl ∈ cs₁, cl ∈ calls) := by
  have hid : ∀ (raw : ByteArray) (c' : Ixon.Constant), Hashed calls raw →
      _root_.Address.blake3Pure raw = Core.projAddr (.dPrj ⟨i, B⟩) →
      Ixon.deConstantExact raw = .ok c' → c' = ⟨.dPrj ⟨i, B⟩, #[], #[], #[], #[]⟩ :=
    fun raw c' hh hb hd =>
      rs_loaded_proj_eq_ogc hS (info := .dPrj ⟨i, B⟩) (show (Ixon.ConstantInfo.dPrj ⟨i, B⟩).wireWF from hB)
        hhp hh hb hd
  match Obs.«Ingress::get_ci».obs ev with
  | .Defn_n0 (cs12 := cs12) (ev14 := ev14) (hc302 := hc) ..
  | .Defn_other (cs12 := cs12) (ev14 := ev14) (hc423 := hc) ..
  | .Axio (cs12 := cs12) (ev14 := ev14) (hc515 := hc) ..
  | .Quot (cs12 := cs12) (ev14 := ev14) (hc606 := hc) ..
  | .IPrj (cs12 := cs12) (ev14 := ev14) (hc750 := hc) ..
  | .CPrj (cs12 := cs12) (ev14 := ev14) (hc851 := hc) ..
  | .RPrj (cs12 := cs12) (ev14 := ev14) (hc926 := hc) ..
  | .Recr (cs12 := cs12) (ev14 := ev14) (hc1071 := hc) .. =>
    obtain ⟨_, raw, c_x, _, hh_x, hbl_x, _, hex_x, hrep_x, _⟩ := Claim.load_verified_constant_de ha ev14
    have hcx := hid raw c_x
      (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hc]; simp [hcl])) hh_x) hbl_x hex_x
    subst hcx
    obtain ⟨infoVal, _, _, _, _, hv_c, hinfo_r, _, _, _, _⟩ := hrep_x
    injection hv_c with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1] at hinfo_r
    change Claim.RepConstantInfo _ (.dPrj ⟨i, B⟩) _ at hinfo_r
    obtain ⟨_, hv_bad, _⟩ := hinfo_r
    simp at hv_bad
  | .DPrj (m2 := m2) (cs12 := cs12) (x_block_addr := x_block_addr) (cs648 := cs648)
      (ev14 := ev14) (ev650 := ev650) (hc675 := hc) .. =>
    obtain ⟨_, raw, c_x, _, hh_x, hbl_x, _, hex_x, hrep_x, _⟩ := Claim.load_verified_constant_de ha ev14
    have hcx := hid raw c_x
      (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hc]; simp [hcl])) hh_x) hbl_x hex_x
    subst hcx
    obtain ⟨infoVal, _, _, _, _, hv_c, hinfo_r, _, _, _, _⟩ := hrep_x
    injection hv_c with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1] at hinfo_r
    change Claim.RepConstantInfo _ (.dPrj ⟨i, B⟩) _ at hinfo_r
    obtain ⟨pv, hpv, blkPtr, hdp, hblk_addr⟩ := hinfo_r
    injection hpv with _ _ hpv_args
    simp only [List.cons.injEq, and_true] at hpv_args
    rw [← hpv_args] at hdp
    injection hdp with _ _ hdp_args
    simp only [List.cons.injEq, and_true] at hdp_args
    rcases hdp_args with ⟨_, hblk_eq⟩
    rw [← hblk_eq] at hblk_addr
    match Obs.«Ingress::get_ci_dprj».obs ev650 with
    | .run (v1 := v1) (m2 := m2') (cs12 := cs12') (ev14 := ev_mk) (hc348 := hc348) .. =>
      refine ⟨x_block_addr, v1, m2, m2', cs12', hblk_addr, ev_mk, fun cl hcl => ?_⟩
      have h1 : cl ∈ cs648 := by rw [hc348]; simp [hcl]
      exact hsub cl (by rw [hc]; simp [h1])

private theorem get_ci_iprj_block_kinds_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀)
    {i : UInt64} {B : _root_.Address} (hB : B.hash.size = 32)
    (hhp : Hashed calls (Ixon.serConstant ⟨.iPrj ⟨i, B⟩, #[], #[], #[], #[]⟩))
    {ap ptr v rc r_chk : SV} {h h' h'' : Heap F} {cs cs_chk : List (Call F)}
    (ha : BaseSeams.addr h ap (Core.projAddr (.iPrj ⟨i, B⟩)))
    (ev : ObsFn Obs.W "Ingress::get_ci" [ap] h ptr h' cs) (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hld : loadValue h' ptr = .ok v)
    (ev_chk : ObsFn Obs.W "KernelCheck::check_const" [rc, v, ap] h' r_chk h'' cs_chk)
    (hsub_chk : ∀ cl ∈ cs_chk, cl ∈ calls) :
    ∃ (x r : SV) (h₁ h₂ : Heap F) (cs₁ : List (Call F)),
      BaseSeams.addr h₁ x B ∧ ObsFn Obs.W "KernelCheck::check_block_member_kinds" [x] h₁ r h₂ cs₁ ∧
      (∀ cl ∈ cs₁, cl ∈ calls) := by
  have hid : ∀ (raw : ByteArray) (c' : Ixon.Constant), Hashed calls raw →
      _root_.Address.blake3Pure raw = Core.projAddr (.iPrj ⟨i, B⟩) →
      Ixon.deConstantExact raw = .ok c' → c' = ⟨.iPrj ⟨i, B⟩, #[], #[], #[], #[]⟩ :=
    fun raw c' hh hb hd =>
      rs_loaded_proj_eq_ogc hS (info := .iPrj ⟨i, B⟩) (show (Ixon.ConstantInfo.iPrj ⟨i, B⟩).wireWF from hB)
        hhp hh hb hd
  match Obs.«Ingress::get_ci».obs ev with
  | .Defn_n0 (cs12 := cs12) (ev14 := ev14) (hc302 := hc) ..
  | .Defn_other (cs12 := cs12) (ev14 := ev14) (hc423 := hc) ..
  | .Axio (cs12 := cs12) (ev14 := ev14) (hc515 := hc) ..
  | .Quot (cs12 := cs12) (ev14 := ev14) (hc606 := hc) ..
  | .DPrj (cs12 := cs12) (ev14 := ev14) (hc675 := hc) ..
  | .CPrj (cs12 := cs12) (ev14 := ev14) (hc851 := hc) ..
  | .RPrj (cs12 := cs12) (ev14 := ev14) (hc926 := hc) ..
  | .Recr (cs12 := cs12) (ev14 := ev14) (hc1071 := hc) .. =>
    obtain ⟨_, raw, c_x, _, hh_x, hbl_x, _, hex_x, hrep_x, _⟩ := Claim.load_verified_constant_de ha ev14
    have hcx := hid raw c_x
      (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hc]; simp [hcl])) hh_x) hbl_x hex_x
    subst hcx
    obtain ⟨infoVal, _, _, _, _, hv_c, hinfo_r, _, _, _, _⟩ := hrep_x
    injection hv_c with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1] at hinfo_r
    change Claim.RepConstantInfo _ (.iPrj ⟨i, B⟩) _ at hinfo_r
    obtain ⟨_, hv_bad, _⟩ := hinfo_r
    simp at hv_bad
  | .IPrj (m2 := m2) (cs12 := cs12) (x_block_addr := x_block_addr) (ev14 := ev14)
      (ev741 := ev741) (ev720 := ev720) (hc750 := hc) .. =>
    obtain ⟨_, raw, c_x, _, hh_x, hbl_x, _, hex_x, hrep_x, _⟩ := Claim.load_verified_constant_de ha ev14
    have hcx := hid raw c_x
      (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hc]; simp [hcl])) hh_x) hbl_x hex_x
    subst hcx
    obtain ⟨infoVal, _, _, _, _, hv_c, hinfo_r, _, _, _, _⟩ := hrep_x
    injection hv_c with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1] at hinfo_r
    change Claim.RepConstantInfo _ (.iPrj ⟨i, B⟩) _ at hinfo_r
    obtain ⟨pv, hpv, blkPtr, hdp, hblk_addr⟩ := hinfo_r
    injection hpv with _ _ hpv_args
    simp only [List.cons.injEq, and_true] at hpv_args
    rw [← hpv_args] at hdp
    injection hdp with _ _ hdp_args
    simp only [List.cons.injEq, and_true] at hdp_args
    rcases hdp_args with ⟨_, hblk_eq⟩
    rw [← hblk_eq] at hblk_addr
    have ext_m2 : Heap.Extends m2 h' := ev741.heap_extends.trans ev720.heap_extends
    match Obs.«Ingress::get_ci_iprj».obs ev720 with
    | .run (v166 := v166) (m167 := m167) (he170 := he170) (hm169 := hm169) (ev176 := ev176) .. =>
      match Obs.«Convert::convert_inductive».obs ev176 with
      | .run (he128 := he128) .. =>
        rw [he170, hm169, Ingress.loadValue_snoc] at hld
        have hv : v166 = v := Except.ok.inj hld
        subst hv
        subst he128
        match Obs.«KernelCheck::check_const».obs ev_chk with
        | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) ..
        | .Axiom_other_other (hv37 := hv) ..
        | .Defn (hv269 := hv) .. | .Thm (hv526 := hv) ..
        | .Opaque (hv825 := hv) .. | .Quot (hv1076 := hv) ..
        | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
        | .Ctor_other_n0 (hv1989 := hv) ..
        | .Ctor_other_other (hv1989 := hv) ..
        | .Rec_n0 (hv2727 := hv) .. | .Rec_other (hv2727 := hv) .. =>
          injection hv with _ htag _
          exact absurd htag (by decide)
        | .Induct_n0 (x_ind_block := xblk) (m1283 := m1283) (m1333 := m1333)
            (m1354 := m1354) (m1376 := m1376)
            (m1427 := m1427) (m1440 := m1440) (v1469 := r_mk) (m1470 := m_mk) (cs1480 := cs_mk)
            (ev14 := ev1) (hv1240 := hv_ind) (ev1295 := ev2)
            (hm1362 := hm1354) (hm1384 := hm1376) (ev1343 := ev3)
            (hm1435 := hm1427) (ev1408 := ev4) (ev1452 := ev5)
            (ev1482 := ev_mk) (hc1634 := hc') ..
        | .Induct_other_n0 (x_ind_block := xblk) (m1283 := m1283) (m1333 := m1333)
            (m1354 := m1354) (m1376 := m1376)
            (m1427 := m1427) (m1440 := m1440) (v1469 := r_mk) (m1470 := m_mk) (cs1480 := cs_mk)
            (ev14 := ev1) (hv1240 := hv_ind) (ev1295 := ev2)
            (hm1362 := hm1354) (hm1384 := hm1376) (ev1343 := ev3)
            (hm1435 := hm1427) (ev1408 := ev4) (ev1452 := ev5)
            (ev1482 := ev_mk) (hc1974 := hc') ..
        | .Induct_other_other (x_ind_block := xblk) (m1283 := m1283) (m1333 := m1333)
            (m1354 := m1354) (m1376 := m1376)
            (m1427 := m1427) (m1440 := m1440) (v1469 := r_mk) (m1470 := m_mk) (cs1480 := cs_mk)
            (ev14 := ev1) (hv1240 := hv_ind) (ev1295 := ev2)
            (hm1362 := hm1354) (hm1384 := hm1376) (ev1343 := ev3)
            (hm1435 := hm1427) (ev1408 := ev4) (ev1452 := ev5)
            (ev1482 := ev_mk) (hc1983 := hc') .. =>
          injection hv_ind with _ _ hargs
          injection hargs with _ hargs; injection hargs with _ hargs
          injection hargs with _ hargs; injection hargs with _ hargs
          injection hargs with _ hargs; injection hargs with _ hargs
          injection hargs with hblk _
          subst hblk
          have e_1376 : Heap.Extends m1283 m1376 := by rw [hm1376]; exact Heap.Extends.snoc _ _
          have e_1354 : Heap.Extends m1376 m1354 := by rw [hm1354]; exact Heap.Extends.snoc _ _
          have e_1427 : Heap.Extends m1333 m1427 := by rw [hm1427]; exact Heap.Extends.snoc _ _
          have hext : Heap.Extends h' m1440 :=
            ev1.heap_extends.trans (ev2.heap_extends.trans
              (e_1376.trans (e_1354.trans (ev3.heap_extends.trans
                (e_1427.trans (ev4.heap_extends.trans ev5.heap_extends))))))
          exact ⟨_, r_mk, m1440, m_mk, cs_mk, BaseSeams.addr_mono (ext_m2.trans hext) hblk_addr, ev_mk,
            fun cl hcl => hsub_chk cl (by rw [hc']; simp [hcl])⟩

private theorem get_ci_rprj_block_kinds_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀)
    {i : UInt64} {B : _root_.Address} (hB : B.hash.size = 32)
    (hhp : Hashed calls (Ixon.serConstant ⟨.rPrj ⟨i, B⟩, #[], #[], #[], #[]⟩))
    {ap ptr v rc r_chk : SV} {h h' h'' : Heap F} {cs cs_chk : List (Call F)}
    (ha : BaseSeams.addr h ap (Core.projAddr (.rPrj ⟨i, B⟩)))
    (ev : ObsFn Obs.W "Ingress::get_ci" [ap] h ptr h' cs) (hsub : ∀ cl ∈ cs, cl ∈ calls)
    (hld : loadValue h' ptr = .ok v)
    (ev_chk : ObsFn Obs.W "KernelCheck::check_const" [rc, v, ap] h' r_chk h'' cs_chk)
    (hsub_chk : ∀ cl ∈ cs_chk, cl ∈ calls) :
    ∃ (x r : SV) (h₁ h₂ : Heap F) (cs₁ : List (Call F)),
      BaseSeams.addr h₁ x B ∧ ObsFn Obs.W "KernelCheck::check_block_member_kinds" [x] h₁ r h₂ cs₁ ∧
      (∀ cl ∈ cs₁, cl ∈ calls) := by
  have hid : ∀ (raw : ByteArray) (c' : Ixon.Constant), Hashed calls raw →
      _root_.Address.blake3Pure raw = Core.projAddr (.rPrj ⟨i, B⟩) →
      Ixon.deConstantExact raw = .ok c' → c' = ⟨.rPrj ⟨i, B⟩, #[], #[], #[], #[]⟩ :=
    fun raw c' hh hb hd =>
      rs_loaded_proj_eq_ogc hS (info := .rPrj ⟨i, B⟩) (show (Ixon.ConstantInfo.rPrj ⟨i, B⟩).wireWF from hB)
        hhp hh hb hd
  match Obs.«Ingress::get_ci».obs ev with
  | .Defn_n0 (cs12 := cs12) (ev14 := ev14) (hc302 := hc) ..
  | .Defn_other (cs12 := cs12) (ev14 := ev14) (hc423 := hc) ..
  | .Axio (cs12 := cs12) (ev14 := ev14) (hc515 := hc) ..
  | .Quot (cs12 := cs12) (ev14 := ev14) (hc606 := hc) ..
  | .DPrj (cs12 := cs12) (ev14 := ev14) (hc675 := hc) ..
  | .IPrj (cs12 := cs12) (ev14 := ev14) (hc750 := hc) ..
  | .CPrj (cs12 := cs12) (ev14 := ev14) (hc851 := hc) ..
  | .Recr (cs12 := cs12) (ev14 := ev14) (hc1071 := hc) .. =>
    obtain ⟨_, raw, c_x, _, hh_x, hbl_x, _, hex_x, hrep_x, _⟩ := Claim.load_verified_constant_de ha ev14
    have hcx := hid raw c_x
      (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hc]; simp [hcl])) hh_x) hbl_x hex_x
    subst hcx
    obtain ⟨infoVal, _, _, _, _, hv_c, hinfo_r, _, _, _, _⟩ := hrep_x
    injection hv_c with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1] at hinfo_r
    change Claim.RepConstantInfo _ (.rPrj ⟨i, B⟩) _ at hinfo_r
    obtain ⟨_, hv_bad, _⟩ := hinfo_r
    simp at hv_bad
  | .RPrj (m2 := m2) (cs12 := cs12) (x_block_addr := x_block_addr) (ev14 := ev14)
      (ev917 := ev917) (ev896 := ev896) (hc926 := hc) .. =>
    obtain ⟨_, raw, c_x, _, hh_x, hbl_x, _, hex_x, hrep_x, _⟩ := Claim.load_verified_constant_de ha ev14
    have hcx := hid raw c_x
      (Core.hashed_mono (fun cl hcl => hsub cl (by rw [hc]; simp [hcl])) hh_x) hbl_x hex_x
    subst hcx
    obtain ⟨infoVal, _, _, _, _, hv_c, hinfo_r, _, _, _, _⟩ := hrep_x
    injection hv_c with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1] at hinfo_r
    change Claim.RepConstantInfo _ (.rPrj ⟨i, B⟩) _ at hinfo_r
    obtain ⟨pv, hpv, blkPtr, hdp, hblk_addr⟩ := hinfo_r
    injection hpv with _ _ hpv_args
    simp only [List.cons.injEq, and_true] at hpv_args
    rw [← hpv_args] at hdp
    injection hdp with _ _ hdp_args
    simp only [List.cons.injEq, and_true] at hdp_args
    rcases hdp_args with ⟨_, hblk_eq⟩
    rw [← hblk_eq] at hblk_addr
    have ext_m2 : Heap.Extends m2 h' := ev917.heap_extends.trans ev896.heap_extends
    match Obs.«Ingress::get_ci_rprj».obs ev896 with
    | .run (v166 := v166) (m167 := m167) (he170 := he170) (hm169 := hm169) (ev176 := ev176) .. =>
      match Obs.«Convert::convert_recursor».obs ev176 with
      | .run (he237 := he237) .. =>
        rw [he170, hm169, Ingress.loadValue_snoc] at hld
        have hv : v166 = v := Except.ok.inj hld
        subst hv
        subst he237
        match Obs.«KernelCheck::check_const».obs ev_chk with
        | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) ..
        | .Axiom_other_other (hv37 := hv) ..
        | .Defn (hv269 := hv) .. | .Thm (hv526 := hv) ..
        | .Opaque (hv825 := hv) .. | .Quot (hv1076 := hv) ..
        | .Induct_n0 (hv1240 := hv) .. | .Induct_other_n0 (hv1240 := hv) ..
        | .Induct_other_other (hv1240 := hv) ..
        | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
        | .Ctor_other_n0 (hv1989 := hv) .. | .Ctor_other_other (hv1989 := hv) .. =>
          injection hv with _ htag _
          exact absurd htag (by decide)
        | .Rec_n0 (x_rec_block := xblk) (m2789 := m2637) (m2857 := m2705) (m2900 := m2718)
            (v2929 := r_mk) (m2930 := m_mk) (cs2940 := cs_mk)
            (ev14 := ev1) (hv2727 := hv_rec) (ev2801 := ev2)
            (hm2865 := hm2705) (ev2838 := ev3) (ev2882 := ev4) (ev2912 := ev_rules)
            (ev2942 := ev_mk) (hc3093 := hc') ..
        | .Rec_other (x_rec_block := xblk) (m2789 := m2637) (m2857 := m2705) (m2900 := m2718)
            (v2929 := r_mk) (m2930 := m_mk) (cs2940 := cs_mk)
            (ev14 := ev1) (hv2727 := hv_rec) (ev2801 := ev2)
            (hm2865 := hm2705) (ev2838 := ev3) (ev2882 := ev4) (ev2912 := ev_rules)
            (ev2942 := ev_mk) (hc3182 := hc') .. =>
          injection hv_rec with _ _ hargs
          injection hargs with _ hargs; injection hargs with _ hargs
          injection hargs with _ hargs; injection hargs with _ hargs
          injection hargs with _ hargs; injection hargs with _ hargs
          injection hargs with _ hargs; injection hargs with _ hargs
          injection hargs with _ hargs; injection hargs with hblk _
          subst hblk
          have e_2705 : Heap.Extends m2637 m2705 := by rw [hm2705]; exact Heap.Extends.snoc _ _
          have hext : Heap.Extends h' m2718 :=
            ev1.heap_extends.trans (ev2.heap_extends.trans
              (e_2705.trans (ev3.heap_extends.trans (ev4.heap_extends.trans
                ev_rules.heap_extends))))
          exact ⟨_, r_mk, m2718, m_mk, cs_mk, BaseSeams.addr_mono (ext_m2.trans hext) hblk_addr, ev_mk,
            fun cl hcl => hsub_chk cl (by rw [hc']; simp [hcl])⟩

private def BlockKindsCheckedOg (calls : List (Call F)) (B : _root_.Address) : Prop :=
  ∃ (x r : SV) (h₁ h₂ : Heap F) (cs₁ : List (Call F)),
    BaseSeams.addr h₁ x B ∧ ObsFn Obs.W "KernelCheck::check_block_member_kinds" [x] h₁ r h₂ cs₁ ∧
    (∀ cl ∈ cs₁, cl ∈ calls)

private theorem blockLoad_inLogic_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hbl : Claim.BlockLoad calls B cb ms) (hk : BlockKindsCheckedOg calls B)
    (hmem : ∃ m ∈ ms.toList, Assembly.MemberHasLogic m) :
    ∀ cb', recordOf E₀ B = some cb' → InLogic cb' := by
  intro cb' hcb'
  obtain ⟨hrecB, hinfoB⟩ := hbl.stored hH
  have e : cb' = cb := Option.some.inj (hcb'.symm.trans hrecB)
  subst e
  obtain ⟨x, r, h₁, h₂, cs₁, ha, ev, hsub⟩ := hk
  exact Assembly.block_inLogic_of_member_kinds hS ha ev hsub
    ((hS.recordOf_eq_recordAt B).symm.trans hrecB) hinfoB hmem

private theorem loaded_proj_canonical_ogc {calls : List (Call F)} {raw : ByteArray}
    {c : Ixon.Constant} {A : _root_.Address}
    (hh : Hashed calls raw) (hba : Address.blake3Pure raw = A)
    (hx : Ixon.deConstantExact raw = .ok c) (htv : Ingress.ConstantTablesValid c)
    (hproj : Assembly.IsProjInfo c.info) :
    Hashed calls (Ixon.serConstant ⟨c.info, #[], #[], #[], #[]⟩) ∧ A = Core.projAddr c.info := by
  obtain ⟨hcanon, hA⟩ := Claim.proj_canon hba hx htv hproj
  have hemp : Ix.Kernel.Reader.emptyTables c = true := by rw [hcanon]; rfl
  obtain ⟨hraw, -⟩ := Assembly.deConstantExact_proj_eq_serConstant hx hemp hproj
  have hser : Ixon.serConstant ⟨c.info, #[], #[], #[], #[]⟩ = raw := by
    rw [hraw]; exact congrArg Ixon.serConstant hcanon.symm
  refine ⟨by rw [hser]; exact hh, ?_⟩
  rw [hA]; exact congrArg (fun x => Address.blake3Pure (Ixon.serConstant x)) hcanon

private theorem get_ci_dprj_kinds_at_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) {A : _root_.Address} {c : Ixon.Constant}
    {p : Ixon.DefinitionProj} (hrec : recordOf E₀ A = some c) (hci : c.info = .dPrj p)
    {ap ptr : SV} {h h' : Heap F} {cs : List (Call F)}
    (ha : BaseSeams.addr h ap A) (ev : ObsFn Obs.W "Ingress::get_ci" [ap] h ptr h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) : BlockKindsCheckedOg calls p.block := by
  obtain ⟨ab, hab, rfl⟩ := ha
  obtain ⟨raw, c', -, hh, hba, hx, htv, hhead⟩ := Claim.get_ci_head hab ev
  have hcc : c' = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrec) (Core.hashed_mono hsub hh) hba hx
  subst c'
  obtain ⟨hhp, hAeq⟩ := loaded_proj_canonical_ogc (Core.hashed_mono hsub hh) hba hx htv
    (by rw [hci]; exact True.intro)
  obtain ⟨i, B⟩ := p
  rw [hci] at hhp hAeq
  obtain ⟨cb, ms, d, ⟨bytes, -, -, hbB, -, -⟩, -⟩ := hhead.dPrj i B hci
  have hBsz : B.hash.size = 32 := by
    rw [← hbB]
    exact (Blake3.Pure.hash _).property
  exact get_ci_dprj_block_kinds_ogc hS hBsz hhp ⟨ab, hab, hAeq⟩ ev hsub

private theorem checkedLimAt_iprj_kinds_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {A : _root_.Address} {lim : Option Nat}
    {c : Ixon.Constant} {p : Ixon.InductiveProj}
    (hS : LoadedReads.RunStore calls E₀) (hrec : recordOf E₀ A = some c) (hci : c.info = .iPrj p)
    (hchk : Claim.CheckedLimAt calls bAddr t A lim) : BlockKindsCheckedOg calls p.block := by
  obtain ⟨h, m, h', rc, ap, ptr, v, r, cs, cs_chk, -, -, ⟨ab, hab, hA⟩, -,
    ev, -, hsub, hld, ev_chk, -, hsub_chk⟩ := hchk
  subst hA
  obtain ⟨raw, c', -, hh, hba, hx, htv, hhead⟩ := Claim.get_ci_head hab ev
  have hcc : c' = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrec) (Core.hashed_mono hsub hh) hba hx
  subst c'
  obtain ⟨hhp, hAeq⟩ := loaded_proj_canonical_ogc (Core.hashed_mono hsub hh) hba hx htv
    (by rw [hci]; exact True.intro)
  obtain ⟨i, B⟩ := p
  rw [hci] at hhp hAeq
  obtain ⟨cb, ms, ind, -, -, -, nl, ty, np, ni, x_blk, b, -, -, hbeq⟩ := hhead.iPrj i B hci
  have hBsz : B.hash.size = 32 := by rw [← hbeq]; exact Core.ixAddr_size b
  exact get_ci_iprj_block_kinds_ogc hS hBsz hhp ⟨ab, hab, hAeq⟩ ev hsub hld ev_chk hsub_chk

private theorem checkedLimAt_rprj_kinds_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {A : _root_.Address} {lim : Option Nat}
    {c : Ixon.Constant} {p : Ixon.RecursorProj}
    (hS : LoadedReads.RunStore calls E₀) (hrec : recordOf E₀ A = some c) (hci : c.info = .rPrj p)
    (hchk : Claim.CheckedLimAt calls bAddr t A lim) : BlockKindsCheckedOg calls p.block := by
  obtain ⟨h, m, h', rc, ap, ptr, v, r, cs, cs_chk, -, -, ⟨ab, hab, hA⟩, -,
    ev, -, hsub, hld, ev_chk, -, hsub_chk⟩ := hchk
  subst hA
  obtain ⟨raw, c', -, hh, hba, hx, htv, hhead⟩ := Claim.get_ci_head hab ev
  have hcc : c' = c :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrec) (Core.hashed_mono hsub hh) hba hx
  subst c'
  obtain ⟨hhp, hAeq⟩ := loaded_proj_canonical_ogc (Core.hashed_mono hsub hh) hba hx htv
    (by rw [hci]; exact True.intro)
  obtain ⟨i, B⟩ := p
  rw [hci] at hhp hAeq
  obtain ⟨cb, ms, rcr, -, -, nl, ty, np, ni, nm, nmin, rules, k, x_blk, b, -, -, hbeq⟩ :=
    hhead.rPrj i B hci
  have hBsz : B.hash.size = 32 := by rw [← hbeq]; exact Core.ixAddr_size b
  exact get_ci_rprj_block_kinds_ogc hS hBsz hhp ⟨ab, hab, hAeq⟩ ev hsub hld ev_chk hsub_chk

private theorem memberChecked_block_kinds_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {B : _root_.Address}
    {ms : Array Ixon.MutConst} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀)
    (hmc : Claim.MemberCheckedLimAt calls bAddr t B ms 0 lim) :
    BlockKindsCheckedOg calls B := by
  obtain ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
    cs_pa, cs_load, cs_chk, hmem_rep, ⟨bb, rbb, hbb⟩, ev_pa, -, hsub_pa,
    -, -, ev_ld, -, hsub_ld, hld, ev_chk, -, hsub_chk⟩ := hmc
  subst hbb
  obtain ⟨-, -, -, mc, ba, -, rba, hba_eq, hh_proj⟩ :=
    Ingress.projection_addr_hashed_spec hmem_rep rbb ev_pa
  have hhp' := Core.hashed_mono hsub_pa hh_proj
  have hBsz : (ixAddr bb).hash.size = 32 := bb.size_toArray
  cases mc with
  | defn d =>
    exact get_ci_dprj_block_kinds_ogc hS (B := ixAddr bb) hBsz hhp' ⟨ba, rba, hba_eq⟩ ev_ld hsub_ld
  | indc ind =>
    exact get_ci_iprj_block_kinds_ogc hS (B := ixAddr bb) hBsz hhp' ⟨ba, rba, hba_eq⟩ ev_ld hsub_ld
      hld ev_chk hsub_chk
  | recr rcr =>
    exact get_ci_rprj_block_kinds_ogc hS (B := ixAddr bb) hBsz hhp' ⟨ba, rba, hba_eq⟩ ev_ld hsub_ld
      hld ev_chk hsub_chk

private theorem bound_safe_axiom_ogc {a₁ a₂ u : SV}
    (hvs : RoleVal.BoundValueSafe (.construct "KernelTypes::KConstantInfo" "Axiom" [a₁, a₂, u])) :
    u = .field 0 := by
  rcases hvs with ⟨h, h', cs, ev⟩ | ⟨nl', ty', val', hint', hv⟩
  · match Obs.«KernelCheck::is_unsafe_ci».obs ev with
    | .Axiom (hv15 := hv) (he35 := he) .. =>
      injection hv with _ _ hargs
      injection hargs with _ hargs; injection hargs with _ hargs; injection hargs with hu _
      rw [hu]; exact he.symm
    | .Defn_Safe (hv43 := hv) .. | .Defn_other (hv43 := hv) .. | .Thm (hv105 := hv) ..
    | .Opaque (hv133 := hv) .. | .Quot (hv167 := hv) .. | .Induct (hv195 := hv) ..
    | .Ctor (hv253 := hv) .. | .Rec (hv311 := hv) .. =>
      injection hv with _ htag _; exact absurd htag (by decide)
  · injection hv with _ htag _; exact absurd htag (by decide)

private theorem bound_safe_induct_ogc {a₁ a₂ a₃ a₄ a₅ u a₇ a₈ : SV}
    (hvs : RoleVal.BoundValueSafe
      (.construct "KernelTypes::KConstantInfo" "Induct" [a₁, a₂, a₃, a₄, a₅, u, a₇, a₈])) :
    u = .field 0 := by
  rcases hvs with ⟨h, h', cs, ev⟩ | ⟨nl', ty', val', hint', hv⟩
  · match Obs.«KernelCheck::is_unsafe_ci».obs ev with
    | .Induct (hv195 := hv) (he245 := he) .. =>
      injection hv with _ _ hargs
      injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with _ hargs; injection hargs with hu _
      rw [hu]; exact he.symm
    | .Axiom (hv15 := hv) .. | .Defn_Safe (hv43 := hv) .. | .Defn_other (hv43 := hv) ..
    | .Thm (hv105 := hv) .. | .Opaque (hv133 := hv) .. | .Quot (hv167 := hv) ..
    | .Ctor (hv253 := hv) .. | .Rec (hv311 := hv) .. =>
      injection hv with _ htag _; exact absurd htag (by decide)
  · injection hv with _ htag _; exact absurd htag (by decide)

private theorem bound_safe_ctor_ogc {a₁ a₂ a₃ a₄ a₅ a₆ a₇ u : SV}
    (hvs : RoleVal.BoundValueSafe
      (.construct "KernelTypes::KConstantInfo" "Ctor" [a₁, a₂, a₃, a₄, a₅, a₆, a₇, u])) :
    u = .field 0 := by
  rcases hvs with ⟨h, h', cs, ev⟩ | ⟨nl', ty', val', hint', hv⟩
  · match Obs.«KernelCheck::is_unsafe_ci».obs ev with
    | .Ctor (hv253 := hv) (he303 := he) .. =>
      injection hv with _ _ hargs
      injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with _ hargs; injection hargs with hu _
      rw [hu]; exact he.symm
    | .Axiom (hv15 := hv) .. | .Defn_Safe (hv43 := hv) .. | .Defn_other (hv43 := hv) ..
    | .Thm (hv105 := hv) .. | .Opaque (hv133 := hv) .. | .Quot (hv167 := hv) ..
    | .Induct (hv195 := hv) .. | .Rec (hv311 := hv) .. =>
      injection hv with _ htag _; exact absurd htag (by decide)
  · injection hv with _ htag _; exact absurd htag (by decide)

private theorem bound_safe_rec_ogc {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ u a₁₀ a₁₁ : SV}
    (hvs : RoleVal.BoundValueSafe
      (.construct "KernelTypes::KConstantInfo" "Rec" [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, u, a₁₀, a₁₁])) :
    u = .field 0 := by
  rcases hvs with ⟨h, h', cs, ev⟩ | ⟨nl', ty', val', hint', hv⟩
  · match Obs.«KernelCheck::is_unsafe_ci».obs ev with
    | .Rec (hv311 := hv) (he379 := he) .. =>
      injection hv with _ _ hargs
      injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with _ hargs; injection hargs with _ hargs
      injection hargs with hu _
      rw [hu]; exact he.symm
    | .Axiom (hv15 := hv) .. | .Defn_Safe (hv43 := hv) .. | .Defn_other (hv43 := hv) ..
    | .Thm (hv105 := hv) .. | .Opaque (hv133 := hv) .. | .Quot (hv167 := hv) ..
    | .Induct (hv195 := hv) .. | .Ctor (hv253 := hv) .. =>
      injection hv with _ htag _; exact absurd htag (by decide)
  · injection hv with _ htag _; exact absurd htag (by decide)

private theorem safetyDecline_none_of_defn_safe_ogc {d : Ixon.Definition}
    {tyPtr valPtr hint nl ty val hint' : SV}
    (hv : Ingress.defnValShape d tyPtr valPtr hint = .construct "KernelTypes::KConstantInfo" "Defn"
      [nl, ty, val, .construct "Ixon::DefinitionSafety" "Safe" [], hint']) :
    Ix.Kernel.Reader.safetyDecline d = none := by
  cases hk : d.kind with
  | defn =>
    simp only [Ingress.defnValShape, hk] at hv
    injection hv with _ _ hargs
    injection hargs with _ hargs; injection hargs with _ hargs
    injection hargs with _ hargs; injection hargs with hs _
    have hsafe : d.safety = .safe := by
      cases hds : d.safety with
      | safe => rfl
      | unsaf => rw [hds] at hs; simp [Ingress.repDefSafetyVal] at hs
      | part => rw [hds] at hs; simp [Ingress.repDefSafetyVal] at hs
    rw [Ix.Kernel.Reader.safetyDecline, hk, hsafe]
    decide
  | opaq =>
    simp only [Ingress.defnValShape, hk] at hv
    injection hv with _ htag _; exact absurd htag (by decide)
  | thm =>
    simp only [Ingress.defnValShape, hk] at hv
    injection hv with _ htag _; exact absurd htag (by decide)

private theorem safetyDecline_none_of_thm_shape_ogc {d : Ixon.Definition}
    {tyPtr valPtr hint nl ty val : SV}
    (hv : Ingress.defnValShape d tyPtr valPtr hint =
      .construct "KernelTypes::KConstantInfo" "Thm" [nl, ty, val]) :
    Ix.Kernel.Reader.safetyDecline d = none := by
  cases hk : d.kind with
  | thm =>
    rw [Ix.Kernel.Reader.safetyDecline, hk]
    cases d.safety <;> decide
  | defn =>
    simp only [Ingress.defnValShape, hk] at hv
    injection hv with _ htag _; exact absurd htag (by decide)
  | opaq =>
    simp only [Ingress.defnValShape, hk] at hv
    injection hv with _ htag _; exact absurd htag (by decide)

private theorem defn_safe_of_bound_ogc {d : Ixon.Definition} {tyPtr valPtr hint : SV}
    (hvs : RoleVal.BoundValueSafe (Ingress.defnValShape d tyPtr valPtr hint)) :
    Ix.Kernel.Reader.safetyDecline d = none := by
  rcases hvs with ⟨h, h', cs, ev⟩ | ⟨nl, ty, val, hint', hv⟩
  · exact Assembly.safetyDecline_none_of_unsafe_ci_zero ev
  · exact safetyDecline_none_of_defn_safe_ogc hv

private theorem sourceSafe_self_ogc {E₀ : Ixon.Env} {A : _root_.Address} {c : Ixon.Constant}
    (hrec : recordOf E₀ A = some c) (hl : InLogic c) (hown : Ix.Cert.ownerOf A c = A) :
    InLogic c ∧ ∀ cb, recordOf E₀ (Ix.Cert.ownerOf A c) = some cb → InLogic cb := by
  refine ⟨hl, fun cb hcb => ?_⟩
  rw [hown, hrec] at hcb
  rw [← Option.some.inj hcb]
  exact hl

private theorem sourceSafe_of_bound_load_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    {bAddr : _root_.Address} {t : RoleTable} {lim : Option Nat}
    {recs : List (Claim.TopRec calls bAddr t lim)} (hcl : Claim.TopRecsClosed recs)
    {A : _root_.Address} (hA : A ∈ recs.map (·.addr)) (hsafe : RoleVal.BoundLoadSafeIn calls A) :
    Claim.SourceSafe E₀ A := by
  obtain ⟨h, h', ap, ptr, v, cs, ha, ev, hsub, hld, hvs⟩ := hsafe
  obtain ⟨ab, hab, rfl⟩ := ha
  obtain ⟨raw, c, hsz, hh, hba, hx, htv, hhead⟩ := Claim.get_ci_head hab ev
  have hhc := Core.hashed_mono hsub hh
  have hrec : recordOf E₀ (ixAddr ab) = some c := by
    rw [← hba]
    exact Claim.recordOf_of_hashed hH hhc hsz hx
  have hrecAt : Ix.Cert.recordAt E₀ (ixAddr ab) = some c :=
    (hS.recordOf_eq_recordAt _).symm.trans hrec
  obtain ⟨raw', c', hh', hba', hx', htrace⟩ := Ingress.get_ci_trace_spec hab ev
  have hc' : c' = c := hS.record_eq hrecAt (Core.hashed_mono hsub hh') hba' hx'
  subst c'
  obtain ⟨r, hr, hra⟩ := List.mem_map.mp hA
  have hrc : r.c = c := by
    have h1 := topRec_recordOf_og hH r
    rw [hra, hrec] at h1
    exact (Option.some.inj h1).symm
  have hrchk : Claim.CheckedLimAt calls bAddr t (ixAddr ab) lim := by
    rcases r.hchecked with ⟨ms', hms', -⟩ | hchk
    · rw [hrc] at hms'; exact absurd hms' (hhead.notMuts ms')
    · rw [hra] at hchk; exact hchk
  suffices hmain : InLogic c ∧
      ∀ cb, recordOf E₀ (Ix.Cert.ownerOf (ixAddr ab) c) = some cb → InLogic cb by
    intro c₁ hc₁
    rw [Option.some.inj (hc₁.symm.trans hrec)]
    exact hmain
  cases hci : c.info with
  | muts ms => exact absurd hci (hhead.notMuts ms)
  | defn d =>
    unfold Ingress.GetCITraceResult at htrace
    rw [hci] at htrace
    obtain ⟨blobs, tree, v', -, -, hld', htr⟩ := htrace
    have hv : v' = v := Except.ok.inj (hld'.symm.trans hld)
    subst hv
    obtain ⟨-, tyPtr, valPtr, hint, -, -, hvshape, -⟩ := htr
    rw [hvshape] at hvs
    have hl : InLogic c := by simp only [InLogic, hci]; exact defn_safe_of_bound_ogc hvs
    exact sourceSafe_self_ogc hrec hl (by simp only [Ix.Cert.ownerOf, hci])
  | axio ax =>
    obtain ⟨nl, ty, hldv⟩ := hhead.axio ax hci
    have hv := Except.ok.inj (hldv.symm.trans hld)
    rw [← hv] at hvs
    have hf := Assembly.repBoolField_zero_false (bound_safe_axiom_ogc hvs)
    have hl : InLogic c := by simp only [InLogic, hci, hf]
    exact sourceSafe_self_ogc hrec hl (by simp only [Ix.Cert.ownerOf, hci])
  | quot q =>
    have hl : InLogic c := by simp only [InLogic, hci]
    exact sourceSafe_self_ogc hrec hl (by simp only [Ix.Cert.ownerOf, hci])
  | recr rcr =>
    obtain ⟨nl, ty, np, ni, nm, nmin, rules, k, x_a, hldv⟩ := hhead.recr rcr hci
    have hv := Except.ok.inj (hldv.symm.trans hld)
    rw [← hv] at hvs
    have hf := Assembly.repBoolField_zero_false (bound_safe_rec_ogc hvs)
    have hl : InLogic c := by simp only [InLogic, hci, hf]
    exact sourceSafe_self_ogc hrec hl (by simp only [Ix.Cert.ownerOf, hci])
  | dPrj p =>
    have hk := get_ci_dprj_kinds_at_ogc hS hrec hci ⟨ab, hab, rfl⟩ ev hsub
    obtain ⟨i, B⟩ := p
    obtain ⟨cb, ms, d, hbl, hmem⟩ := hhead.dPrj i B hci
    unfold Ingress.GetCITraceResult at htrace
    rw [hci] at htrace
    obtain ⟨-, blkBytes, cbt, mst, dt, blobs, tree, v', hhb, hbb, hxb, hinfot, hmemt, -, -, hld', htr⟩ := htrace
    have hv : v' = v := Except.ok.inj (hld'.symm.trans hld)
    subst hv
    obtain ⟨hrecB, -⟩ := (hbl.mono hsub).stored hH
    have hcbeq : cbt = cb := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecB)
      (Core.hashed_mono hsub hhb) hbb hxb
    subst cbt
    have hms : mst = ms := Ixon.ConstantInfo.muts.inj (hinfot.symm.trans hbl.info)
    subst mst
    have hdt : dt = d := Ixon.MutConst.defn.inj (Option.some.inj (hmemt.symm.trans hmem))
    subst dt
    obtain ⟨-, tyPtr, valPtr, hint, -, -, hvshape, -⟩ := htr
    rw [hvshape] at hvs
    have hsd := defn_safe_of_bound_ogc hvs
    refine ⟨by simp only [InLogic, hci], fun cb' hcb' => ?_⟩
    have hown : Ix.Cert.ownerOf (ixAddr ab) c = B := by simp only [Ix.Cert.ownerOf, hci]
    rw [hown] at hcb'
    exact blockLoad_inLogic_ogc hS hH (hbl.mono hsub) hk
      ⟨.defn d, List.mem_of_getElem? hmem, hsd⟩ cb' hcb'
  | iPrj p =>
    have hk := checkedLimAt_iprj_kinds_ogc hS hrec hci hrchk
    obtain ⟨i, B⟩ := p
    obtain ⟨cb, ms, ind, hbl, hmem, -, nl, ty, np, ni, x_blk, b, hldv, -, -⟩ := hhead.iPrj i B hci
    have hv := Except.ok.inj (hldv.symm.trans hld)
    rw [← hv] at hvs
    have hf := Assembly.repBoolField_zero_false (bound_safe_induct_ogc hvs)
    refine ⟨by simp only [InLogic, hci], fun cb' hcb' => ?_⟩
    have hown : Ix.Cert.ownerOf (ixAddr ab) c = B := by simp only [Ix.Cert.ownerOf, hci]
    rw [hown] at hcb'
    exact blockLoad_inLogic_ogc hS hH (hbl.mono hsub) hk
      ⟨.indc ind, List.mem_of_getElem? hmem, Or.inl hf⟩ cb' hcb'
  | rPrj p =>
    have hk := checkedLimAt_rprj_kinds_ogc hS hrec hci hrchk
    obtain ⟨i, B⟩ := p
    obtain ⟨cb, ms, rcr, hbl, hmem, nl, ty, np, ni, nm, nmin, rules, k, x_blk, b, hldv, -, -⟩ :=
      hhead.rPrj i B hci
    have hv := Except.ok.inj (hldv.symm.trans hld)
    rw [← hv] at hvs
    have hf := Assembly.repBoolField_zero_false (bound_safe_rec_ogc hvs)
    refine ⟨by simp only [InLogic, hci], fun cb' hcb' => ?_⟩
    have hown : Ix.Cert.ownerOf (ixAddr ab) c = B := by simp only [Ix.Cert.ownerOf, hci]
    rw [hown] at hcb'
    exact blockLoad_inLogic_ogc hS hH (hbl.mono hsub) hk
      ⟨.recr rcr, List.mem_of_getElem? hmem, hf⟩ cb' hcb'
  | cPrj p =>
    obtain ⟨i, j, B⟩ := p
    obtain ⟨cb, ms, ind, hbl, hmem, hlt, ctor, hctor, nl, ty, ci, np, nf, x_blk, b, hldv, -, -⟩ :=
      hhead.cPrj i j B hci
    have hv := Except.ok.inj (hldv.symm.trans hld)
    rw [← hv] at hvs
    have hf := Assembly.repBoolField_zero_false (bound_safe_ctor_ogc hvs)
    obtain ⟨hrecB, hinfoB⟩ := (hbl.mono hsub).stored hH
    have hk : BlockKindsCheckedOg calls B := by
      have hproj : Claim.IsProjRec r.c := by rw [hrc]; exact .inr (.inr (.inl ⟨_, hci⟩))
      obtain ⟨r', hr', hra', -⟩ := (hcl r hr).1 hproj
      have hown : Ix.Cert.ownerOf r.addr r.c = B := by rw [hrc]; simp only [Ix.Cert.ownerOf, hci]
      rw [hown] at hra'
      have hrc' : r'.c = cb := by
        have h1 := topRec_recordOf_og hH r'
        rw [hra', hrecB] at h1
        exact (Option.some.inj h1).symm
      have hpos : 0 < ms.size := by
        have := (List.getElem?_eq_some_iff.mp hmem).1
        rw [Array.length_toList] at this; omega
      rcases r'.hchecked with ⟨ms', hms', hkm⟩ | hchk'
      · rw [hrc', hinfoB] at hms'; injection hms' with hms'; subst hms'
        have hm0 := hkm 0 hpos
        rw [hra'] at hm0
        exact memberChecked_block_kinds_ogc hS hm0
      · exfalso
        rw [hra'] at hchk'
        exact Claim.checked_not_block hS hrecB hinfoB hchk'
    refine ⟨by simp only [InLogic, hci], fun cb' hcb' => ?_⟩
    have hown : Ix.Cert.ownerOf (ixAddr ab) c = B := by simp only [Ix.Cert.ownerOf, hci]
    rw [hown] at hcb'
    exact blockLoad_inLogic_ogc hS hH (hbl.mono hsub) hk
      ⟨.indc ind, List.mem_of_getElem? hmem, Or.inr ⟨ctor, List.mem_of_getElem? hctor, hf⟩⟩ cb' hcb'

private theorem sourceSafe_of_thm_load_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    {A : _root_.Address} (hthm : RoleVal.GetThmCiIn calls A) : Claim.SourceSafe E₀ A := by
  obtain ⟨h, h', ap, ptr, nl₀, tty, val₀, cs, ha, ev, -, hsub, hld⟩ := hthm
  obtain ⟨ab, hab, rfl⟩ := ha
  obtain ⟨raw, c, hsz, hh, hba, hx, htv, hhead⟩ := Claim.get_ci_head hab ev
  have hhc := Core.hashed_mono hsub hh
  have hrec : recordOf E₀ (ixAddr ab) = some c := by
    rw [← hba]
    exact Claim.recordOf_of_hashed hH hhc hsz hx
  have hrecAt : Ix.Cert.recordAt E₀ (ixAddr ab) = some c :=
    (hS.recordOf_eq_recordAt _).symm.trans hrec
  obtain ⟨raw', c', hh', hba', hx', htrace⟩ := Ingress.get_ci_trace_spec hab ev
  have hc' : c' = c := hS.record_eq hrecAt (Core.hashed_mono hsub hh') hba' hx'
  subst c'
  suffices hmain : InLogic c ∧
      ∀ cb, recordOf E₀ (Ix.Cert.ownerOf (ixAddr ab) c) = some cb → InLogic cb by
    intro c₁ hc₁
    rw [Option.some.inj (hc₁.symm.trans hrec)]
    exact hmain
  have tag_ne : ∀ {tag : String} {args : List SV}, tag ≠ "Thm" →
      loadValue h' ptr = .ok (.construct "KernelTypes::KConstantInfo" tag args) → False := by
    intro tag args hne hl
    have hv := Except.ok.inj (hl.symm.trans hld)
    injection hv with _ htag _
    exact hne htag
  cases hci : c.info with
  | muts ms => exact absurd hci (hhead.notMuts ms)
  | defn d =>
    unfold Ingress.GetCITraceResult at htrace
    rw [hci] at htrace
    obtain ⟨blobs, tree, v', -, -, hld', htr⟩ := htrace
    obtain ⟨-, tyPtr, valPtr, hint, -, -, hvshape, -⟩ := htr
    have hv : v' = _ := Except.ok.inj (hld'.symm.trans hld)
    rw [hvshape] at hv
    have hl : InLogic c := by simp only [InLogic, hci]; exact safetyDecline_none_of_thm_shape_ogc hv
    exact sourceSafe_self_ogc hrec hl (by simp only [Ix.Cert.ownerOf, hci])
  | axio ax => obtain ⟨nl, ty, hldv⟩ := hhead.axio ax hci; exact (tag_ne (by decide) hldv).elim
  | quot q => obtain ⟨nl, ty, hldv⟩ := hhead.quot q hci; exact (tag_ne (by decide) hldv).elim
  | recr rcr => obtain ⟨nl, ty, np, ni, nm, nmin, rules, k, x_a, hldv⟩ := hhead.recr rcr hci; exact (tag_ne (by decide) hldv).elim
  | iPrj p => obtain ⟨cb, ms, ind, -, -, -, nl, ty, np, ni, x_blk, b, hldv, -, -⟩ := hhead.iPrj p.1 p.2 hci; exact (tag_ne (by decide) hldv).elim
  | rPrj p => obtain ⟨cb, ms, rcr, -, -, nl, ty, np, ni, nm, nmin, rules, k, x_blk, b, hldv, -, -⟩ := hhead.rPrj p.1 p.2 hci; exact (tag_ne (by decide) hldv).elim
  | cPrj p => obtain ⟨cb, ms, ind, -, -, -, ctor, -, nl, ty, ci, np, nf, x_blk, b, hldv, -, -⟩ := hhead.cPrj p.idx p.cidx p.block hci; exact (tag_ne (by decide) hldv).elim
  | dPrj p =>
    have hk := get_ci_dprj_kinds_at_ogc hS hrec hci ⟨ab, hab, rfl⟩ ev hsub
    obtain ⟨i, B⟩ := p
    obtain ⟨cb, ms, d, hbl, hmem⟩ := hhead.dPrj i B hci
    unfold Ingress.GetCITraceResult at htrace
    rw [hci] at htrace
    obtain ⟨-, blkBytes, cbt, mst, dt, blobs, tree, v', hhb, hbb, hxb, hinfot, hmemt, -, -, hld', htr⟩ := htrace
    obtain ⟨hrecB, -⟩ := (hbl.mono hsub).stored hH
    have hcbeq : cbt = cb := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecB)
      (Core.hashed_mono hsub hhb) hbb hxb
    subst cbt
    have hms : mst = ms := Ixon.ConstantInfo.muts.inj (hinfot.symm.trans hbl.info)
    subst mst
    have hdt : dt = d := Ixon.MutConst.defn.inj (Option.some.inj (hmemt.symm.trans hmem))
    subst dt
    obtain ⟨-, tyPtr, valPtr, hint, -, -, hvshape, -⟩ := htr
    have hv : v' = _ := Except.ok.inj (hld'.symm.trans hld)
    rw [hvshape] at hv
    have hsd := safetyDecline_none_of_thm_shape_ogc hv
    refine ⟨by simp only [InLogic, hci], fun cb' hcb' => ?_⟩
    have hown : Ix.Cert.ownerOf (ixAddr ab) c = B := by simp only [Ix.Cert.ownerOf, hci]
    rw [hown] at hcb'
    exact blockLoad_inLogic_ogc hS hH (hbl.mono hsub) hk
      ⟨.defn d, List.mem_of_getElem? hmem, hsd⟩ cb' hcb'

set_option maxRecDepth 100000 in
private theorem specKind_four_of_inert_ogc (ro : Ix.Kernel.Role) (h : ro.inert = true) :
    RoleVal.roleSpecKindNat ro = 4 := by
  cases ro <;> first | rfl | exact absurd h (by decide)

set_option maxRecDepth 100000 in
private theorem roleHasEquations_of_kind5_ogc (r : Ix.Kernel.Role) :
    RoleVal.roleSpecKindNat r = 5 → RoleVal.roleHasEquations r = true := by
  cases r <;> decide

set_option maxRecDepth 100000 in
private theorem eqnsAnchor_specKind_one_ogc (r ar : Ix.Kernel.Role) :
    ar ∈ RoleVal.eqnsAnchorsOf r → RoleVal.roleSpecKindNat ar = 1 := by
  have hall : ∀ r, (RoleVal.eqnsAnchorsOf r).all (fun x => RoleVal.roleSpecKindNat x == 1) = true := by
    intro r; cases r <;> decide
  intro h
  exact beq_iff_eq.mp (List.all_eq_true.mp (hall r) ar h)

set_option maxRecDepth 100000 in
private theorem roleGroup_eq_groupRoles_ogc :
    ∀ g, g < 80 → roleGroup g = RoleVal.groupRoles g := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem groupOf_lt_80_ogc (r : Ix.Kernel.Role) : Ix.SpecDigest.groupOf r < 80 := by
  cases r <;> decide

set_option maxRecDepth 100000 in
private theorem role_mem_groupRoles_ogc (r : Ix.Kernel.Role) :
    r ∈ RoleVal.groupRoles (Ix.SpecDigest.groupOf r) := by
  cases r <;> decide

set_option maxRecDepth 100000 in
private theorem groupOf_of_mem_roleGroup_ogc :
    ∀ g, g < 80 → ∀ r ∈ roleGroup g, Ix.SpecDigest.groupOf r = g := by
  have hall : (List.range 80).all (fun g =>
      (roleGroup g).all (fun r => decide (Ix.SpecDigest.groupOf r = g))) = true := by
    decide +kernel
  intro g hg r hr
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall g (List.mem_range.mpr hg)) r hr)

set_option maxRecDepth 100000 in
private theorem evidence_specKind_ogc {r : Ix.Kernel.Role}
    (he : RoleVal.roleHasEquations r = true) :
    RoleVal.roleSpecKindNat r = 2 ∨ RoleVal.roleSpecKindNat r = 5 := by
  cases r <;> first | exact absurd he (by decide) | decide

private theorem validate_role_inert_record_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {g : Nat} {ro : Ix.Kernel.Role}
    (hv : RoleVal.ValidateRoleIn calls bAddr t g ro) (hk : RoleVal.roleSpecKindNat ro = 4) :
    ∃ (a : _root_.Address) (rawBytes : ByteArray) (c : Ixon.Constant) (ax : Ixon.Axiom),
      t.addressOf? ro = some a ∧ rawBytes.size < 4294967296 ∧ Hashed calls rawBytes ∧
      _root_.Address.blake3Pure rawBytes = a ∧ Ixon.deConstant rawBytes = .ok c ∧
      Ixon.deConstantExact rawBytes = .ok c ∧ c.info = .axio ax ∧ ax.isUnsafe = false := by
  obtain ⟨h, h', x_rc, x_tbl, res, cs, -, htbl, ev, hsub⟩ := hv
  cases Obs.«KernelRoles::validate_role».obs ev with
  | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    rw [hk] at hsk_f
    exact absurd (Aiur.Value.field.inj hsk_f) (by decide)
  | n4 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs332
      ev14 ev47 ld41 ev80 ev100 _ ev124 ev334 hc367 =>
    obtain ⟨-, a, ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htbl.toTableRep ev14
    obtain ⟨ab, hab, rfl⟩ := ha_m2
    match Obs.«KernelRoles::validate_inert_axiom».obs ev334 with
    | .run (hv15 := hci) (heq58 := hu) .. =>
      rw [hci] at ld41
      obtain ⟨rawBytes, c, ax, hsz, hh, hblk, hde, hdeE, hinfo, hu'⟩ :=
        Claim.get_ci_axiom_record hab ev47 ld41
      have hsafe : ax.isUnsafe = false := by
        cases hb : ax.isUnsafe with
        | false => rfl
        | true =>
          rw [hb, hu] at hu'
          have e : (Aiur.Value.field (0 : F) : SV) = .field 1 := hu'
          exact absurd (Aiur.Value.field.inj e) zero_ne_one
      have hsub45 : ∀ cl ∈ cs45, cl ∈ calls := fun cl hm => hsub cl (by rw [hc367]; simp [hm])
      exact ⟨_, rawBytes, c, ax, had, hsz, Core.hashed_mono hsub45 hh, hblk, hde, hdeE, hinfo, hsafe⟩

private theorem addressOf_role_inj_ogc {t : RoleTable} (hwf : t.wf = true)
    {r₁ r₂ : Ix.Kernel.Role} {a : _root_.Address}
    (h1 : t.addressOf? r₁ = some a) (h2 : t.addressOf? r₂ = some a) : r₁ = r₂ :=
  Ix.Kernel.Key.role.inj ((Core.keyOf_of_addressOf hwf h1).symm.trans (Core.keyOf_of_addressOf hwf h2))

private theorem not_inert_of_topRec_refAllowed_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {g : Nat}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hval : ∀ k, k < 80 → ∀ r ∈ RoleVal.groupRoles k, RoleVal.ValidateRoleIn calls bAddr t k r)
    (htwf : t.wf = true)
    (r : Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))
    (hal : Claim.RefAllowedIn calls t bAddr (some (RoleVal.groupValLimit g)) r.addr) :
    ¬ InertAt t r.addr := by
  rintro ⟨ro, hin, had⟩
  have hlt := groupOf_lt_80_ogc ro
  obtain ⟨a', raw, c', ax, had', hsz, hh, hblk, hde, hdeE, hinfo, hsafe⟩ :=
    validate_role_inert_record_ogc (hval _ hlt ro (role_mem_groupRoles_ogc ro))
      (specKind_four_of_inert_ogc ro hin)
  have ea : a' = r.addr := Option.some.inj (had'.symm.trans had)
  subst ea
  have hrec' : recordOf E₀ r.addr = some c' := by
    rw [← hblk]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
  have hrecR : recordOf E₀ r.addr = some r.c := topRec_recordOf_og hH r
  have ec : c' = r.c := Option.some.inj (hrec'.symm.trans hrecR)
  subst ec
  have hdir : Claim.CheckedLimAt calls bAddr t r.addr (some (RoleVal.groupValLimit g)) := by
    rcases r.hchecked with ⟨ms, hms, -⟩ | hdir
    · rw [hinfo] at hms; cases hms
    · exact hdir
  have hlog : InLogic r.c := by simp only [InLogic, hinfo, hsafe]
  obtain ⟨ro', had'', hcase⟩ :=
    Claim.checkedLimAt_standing_role hS hrecR hlog (Or.inl ⟨ax, hinfo⟩) hdir
  have eRo : ro' = ro := addressOf_role_inj_ogc htwf had'' had
  subst eRo
  obtain ⟨n, hn, hle⟩ := Claim.refAllowed_inert hal hin had
  have en : n = RoleVal.groupValLimit g := (Option.some.inj hn).symm
  subst en
  rcases hcase with ⟨_, hltG, -⟩ | ⟨⟨q, hq⟩, -⟩
  · have := hltG (RoleVal.groupValLimit g) rfl
    omega
  · rw [hinfo] at hq; cases hq

private theorem validateRole_walks_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {g : Nat} {ro : Ix.Kernel.Role}
    (hv : RoleVal.ValidateRoleIn calls bAddr t g ro) :
    RoleVal.RoleValidatedAt t calls g ro := by
  obtain ⟨h, h', x_rc, x_tbl, res, cs, hrc, htbl, ev, hsub⟩ := hv
  obtain ⟨-, hrv⟩ := RoleVal.validate_role_walks hrc.toRCRep htbl.toTableRep ev
  exact hrv.mono hsub

private theorem ordinaryCertRefs_safe_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hval : ∀ k, k < 80 → ∀ r ∈ RoleVal.groupRoles k, RoleVal.ValidateRoleIn calls bAddr t k r)
    {r : Ix.Kernel.Role} {arr : Array (Ix.Kernel.Evidence _root_.Address)} {thm x : _root_.Address}
    (h2 : RoleVal.roleSpecKindNat r = 2) (hm : (r, arr) ∈ t.evidence.toList)
    (hthm : Ix.Kernel.Evidence.proof thm ∈ arr.toList) (hu : UsedRef E₀ thm x)
    (hne : t.addressOf? r ≠ some x)
    (hnc : ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit (Ix.SpecDigest.groupOf r))) x) :
    Claim.SourceSafe E₀ x := by
  have hv := hval _ (groupOf_lt_80_ogc r) r (role_mem_groupRoles_ogc r)
  obtain ⟨a₀, had, -⟩ := validateRole_walks_ogc hv
  obtain ⟨rawBytes, c, hsz, hh, hbl, hde, hg, -⟩ :=
    RoleVal.ValidateRoleIn.op_certificate_walks hv h2 had hm hthm
  have hrec : recordOf E₀ thm = some c := by
    rw [← hbl]
    exact Claim.recordOf_hashed hS hH hh hsz (Ingress.deConstant_of_deConstantExact hde) hde
  obtain ⟨c', i, hc', hi, hx⟩ := hu
  have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
  rw [ec] at hi hx
  obtain ⟨hlt, hxe⟩ := Array.getElem?_eq_some_iff.mp hx
  have hlt' : i < c.refs.toList.length := by simpa using hlt
  have hxl : c.refs.toList[i]'hlt' = x := by simpa using hxe
  obtain ⟨h₁, h₁', x_rc, x_refs, x_used, x_a, r₁, cs₁, hrc, hrefs, hidx, ha, ev, hs⟩ := hg
  have hbnd : c.refs.toList.length < 8589934592 := by
    have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound rawBytes c hde
    have hrs : c.refs.size ≤ c.resourceSize := by dsimp [Ixon.Constant.resourceSize]; omega
    rw [Array.length_toList]; omega
  have hsafe := Claim.assert_safe_refs_except_spec
    (lim := some (RoleVal.groupValLimit (Ix.SpecDigest.groupOf r))) hS hbnd hrc hrefs hidx ha ev hs
    i hlt' (by rw [Assembly.usedRefIdxs_eq]; exact hi)
    (by rw [hxl]; intro e; exact hne (by rw [e]; exact had))
    (by rw [hxl]; exact hnc)
  rw [hxl] at hsafe
  exact hsafe

private theorem usedRef_guard_form_ogc {E₀ : Ixon.Env} {a x : _root_.Address} {c : Ixon.Constant}
    (hc : recordOf E₀ a = some c) (hu : UsedRef E₀ a x) :
    ∃ i ∈ Core.BaseSeams.usedRefIdxs c, c.refs.toList[i]? = some x := by
  obtain ⟨c', i, hc', hi, hx⟩ := hu
  have e : c' = c := Option.some.inj (hc'.symm.trans hc)
  subst e
  exact ⟨i, by rw [Assembly.usedRefIdxs_eq]; exact hi, by simpa using hx⟩

private theorem ordinaryGroupReach_safe {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hval : ∀ k, k < 80 → ∀ r ∈ RoleVal.groupRoles k, RoleVal.ValidateRoleIn calls bAddr t k r)
    (hax : OrdinaryAxiomRolesDeclared t E₀)
    {g : Nat} (hg : g < 80)
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    (hw : OrdinaryGroupWalked calls bAddr t E₀ g recs)
    {a : _root_.Address} (ha : OrdinaryGroupReach t E₀ g a) :
    Claim.SourceSafe E₀ a := by
  have hvalG : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r := by
    rw [roleGroup_eq_groupRoles_ogc g hg]; exact hval g hg
  induction ha with
  | @root r a hr hwk had =>
    have hv := hvalG r hr
    obtain ⟨a', had', hsafe⟩ :=
      RoleVal.ValidateRoleIn.bound_load_safe hv (RoleVal.roleSpecKind_of_walked r hwk)
    obtain ⟨a'', recs', had'', hcl', hmem'⟩ := RoleVal.ValidateRoleIn.lim_walks hv hwk
    have e1 : a' = a := Option.some.inj (had'.symm.trans had)
    have e2 : a'' = a := Option.some.inj (had''.symm.trans had)
    subst e1 e2
    exact sourceSafe_of_bound_load_ogc hS hH hcl' hmem' hsafe
  | @eqnsProof r arr thm hr h5 hm hthm =>
    have hv := hvalG r hr
    have hwf : t.wf = true := by obtain ⟨_, _, _, _, _, _, _, htbl, _, _⟩ := hv; exact htbl.1
    obtain ⟨_, _, _, -, heqns⟩ := validateRole_walks_ogc hv
    obtain ⟨arr₀, hm₀, -, hprf⟩ := heqns (roleHasEquations_of_kind5_ogc r h5)
    have harr : arr = arr₀ := RoleVal.evidence_eq_of_wf hwf hm hm₀
    subst harr
    exact sourceSafe_of_thm_load_ogc hS hH (hprf thm hthm).1
  | @eqnsAnchor r ar a hr h5 har had =>
    have hvAr := hval _ (groupOf_lt_80_ogc ar) ar (role_mem_groupRoles_ogc ar)
    obtain ⟨a', had', hsafe⟩ :=
      RoleVal.ValidateRoleIn.bound_load_safe hvAr (Or.inr (Or.inl (eqnsAnchor_specKind_one_ogc r ar har)))
    have hvR := hvalG r hr
    obtain ⟨a'', recs', had'', hcl', hmem'⟩ := RoleVal.ValidateRoleIn.eqns_anchors_walks hvR h5 har
    have e1 : a' = a := Option.some.inj (had'.symm.trans had)
    have e2 : a'' = a := Option.some.inj (had''.symm.trans had)
    subst e1 e2
    exact sourceSafe_of_bound_load_ogc hS hH hcl' hmem' hsafe
  | @evidenceRef r arr thm x hr hm hthm hu hne hns =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    have hv := hvalG r hr
    have hwf : t.wf = true := by obtain ⟨_, _, _, _, _, _, _, htbl, _, _⟩ := hv; exact htbl.1
    rcases evidence_specKind_ogc (RoleVal.evidence_roleHasEquations_of_wf hwf hm) with h2 | h5
    · have hgr := groupOf_of_mem_roleGroup_ogc g hg r hr
      exact ordinaryCertRefs_safe_ogc hS hH hval h2 hm hthm hu hne (by rw [hgr]; exact hnc)
    · obtain ⟨recs', hcl', hmem'⟩ := RoleVal.ValidateRoleIn.eqns_evidence_walks hv h5 hm hthm
      obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem'
      have hc : recordOf E₀ thm = some y.c := by rw [← hya]; exact topRec_recordOf_og hH y
      have hgd : Claim.RecordRefsIn calls t bAddr (some (RoleVal.groupValLimit g)) thm y.c := by
        have := y.hguard; rwa [hya] at this
      obtain ⟨i, hi', hx⟩ := usedRef_guard_form_ogc hc hu
      obtain ⟨_, _, _, -, heqns⟩ := validateRole_walks_ogc hv
      obtain ⟨arr₀, hm₀, -, hprf⟩ := heqns (roleHasEquations_of_kind5_ogc r h5)
      have harr : arr = arr₀ := RoleVal.evidence_eq_of_wf hwf hm hm₀
      subst harr
      exact Claim.RecordRefsIn.safe hS hH hc (sourceSafe_of_thm_load_ogc hS hH (hprf thm hthm).1)
        hgd i (by rw [← Assembly.usedRefIdxs_eq]; exact hi') x hx hnc
  | @axiomRef r a x hr hs had hu hns =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    have hv := hvalG r hr
    obtain ⟨a', raw, c, had', hsz, hh, hblk, hde, hdeE, hguard⟩ :=
      RoleVal.ValidateRoleIn.axiom_guard hv ((RoleVal.specKind_three_iff r).mpr hs)
    have e : a = a' := Option.some.inj (had.symm.trans had')
    subst e
    have hc : recordOf E₀ a = some c := by
      rw [← hblk]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
    obtain ⟨c₂, ax, hc₂, hi, hsf⟩ := hax r hs a had
    have ec : c₂ = c := Option.some.inj (hc₂.symm.trans hc)
    subst ec
    have hsafeAx : Claim.SourceSafe E₀ a := fun c' hc' =>
      Option.some.inj (hc'.symm.trans hc) ▸
        sourceSafe_self_ogc hc (by simp only [InLogic, hi, hsf]) (by simp only [Ix.Cert.ownerOf, hi])
    obtain ⟨i, hi', hx⟩ := usedRef_guard_form_ogc hc hu
    exact Claim.RecordRefsIn.safe hS hH hc hsafeAx hguard i
      (by rw [← Assembly.usedRefIdxs_eq]; exact hi') x hx hnc
  | @ref a x ha hu hns ih =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    obtain ⟨y, hy, hya⟩ := ha.listed hH hw
    have hc := topRec_recordOf_og hH y
    rw [hya] at hc
    have hgd := y.hguard
    rw [hya] at hgd
    obtain ⟨i, hi', hx⟩ := usedRef_guard_form_ogc hc hu
    exact Claim.RecordRefsIn.safe hS hH hc ih hgd i
      (by rw [← Assembly.usedRefIdxs_eq]; exact hi') x hx hnc
  | @owner a c ha hc hp ih =>
    obtain ⟨y, hy, hya⟩ := ha.listed hH hw
    have hyc : y.c = c := by
      have h1 := topRec_recordOf_og hH y
      rw [hya, hc] at h1
      exact (Option.some.inj h1).symm
    obtain ⟨cb₀, hcb₀, hca⟩ := topRec_proj_member_og hS hH y (hyc ▸ hp)
    rw [hya, hyc] at hcb₀ hca
    have hnp : ¬ IsProj cb₀ := by
      intro hpb
      rcases hca with ⟨-, hst⟩ | ⟨ms, -, -, hms, -, -⟩
      · exact standalone_not_proj hst hpb
      · exact proj_not_block hpb ⟨ms, hms⟩
    obtain ⟨-, hown⟩ := ih c hc
    have hl : InLogic cb₀ := hown cb₀ hcb₀
    intro cb hcb
    have e : cb = cb₀ := Option.some.inj (hcb.symm.trans hcb₀)
    subst e
    refine ⟨hl, fun cb' hcb' => ?_⟩
    have hownB : Ix.Cert.ownerOf (Ix.Cert.ownerOf a c) cb = Ix.Cert.ownerOf a c := by
      unfold Ix.Cert.ownerOf
      cases hi : cb.info with
      | dPrj p => exact absurd (Or.inl ⟨p, hi⟩) hnp
      | iPrj p => exact absurd (Or.inr (Or.inl ⟨p, hi⟩)) hnp
      | cPrj p => exact absurd (Or.inr (Or.inr (Or.inl ⟨p, hi⟩))) hnp
      | rPrj p => exact absurd (Or.inr (Or.inr (Or.inr ⟨p, hi⟩))) hnp
      | _ => rfl
    rw [hownB, hcb₀] at hcb'
    rw [← Option.some.inj hcb']
    exact hl

set_option maxRecDepth 100000 in
private theorem walked_not_inert_ogc (r : Ix.Kernel.Role)
    (hwk : RoleVal.roleWalksBound r = true ∨ RoleVal.anchorWalked r = true) :
    r.inert = false := by
  cases r <;> first | rfl | (rcases hwk with h | h <;> cases h)

private theorem ordinaryGroupReach_notInert {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hval : ∀ k, k < 80 → ∀ r ∈ RoleVal.groupRoles k, RoleVal.ValidateRoleIn calls bAddr t k r)
    (htwf : t.wf = true)
    {g : Nat} (hg : g < 80)
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    (hw : OrdinaryGroupWalked calls bAddr t E₀ g recs)
    {a : _root_.Address} (ha : OrdinaryGroupReach t E₀ g a) :
    ¬ InertAt t a := by
  have hvalG : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r := by
    rw [roleGroup_eq_groupRoles_ogc g hg]; exact hval g hg
  have hnoInertBlock : ∀ {x : _root_.Address} {cb : Ixon.Constant},
      recordOf E₀ x = some cb → IsBlock cb → ¬ InertAt t x := by
    rintro x cb hcb ⟨ms, hms⟩ ⟨ro, hin, had⟩
    obtain ⟨a', raw, c', ax, had', hsz, hh, hblk, hde, hdeE, hinfo, -⟩ :=
      validate_role_inert_record_ogc (hval _ (groupOf_lt_80_ogc ro) ro (role_mem_groupRoles_ogc ro))
        (specKind_four_of_inert_ogc ro hin)
    have ea : a' = x := Option.some.inj (had'.symm.trans had)
    have hrec' : recordOf E₀ x = some c' := by
      rw [← ea, ← hblk]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
    have ec : c' = cb := Option.some.inj (hrec'.symm.trans hcb)
    rw [ec, hms] at hinfo; cases hinfo
  cases ha with
  | @root r _ hr hwk had =>
    rintro ⟨ro, hin, had'⟩
    have e : r = ro := addressOf_role_inj_ogc htwf had had'
    subst e
    rw [walked_not_inert_ogc r hwk] at hin; cases hin
  | axiomRef hr hs had hu hns =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    obtain ⟨y, hy, hya⟩ := hw.axiomRefs _ hr hs _ had _ hu hnc
    obtain ⟨a', raw, c, recs', had', hsz, hh, hblk, hde, hdeE, hcl', hrefs⟩ :=
      RoleVal.ValidateRoleIn.axiom_refs (hvalG _ hr) ((RoleVal.specKind_three_iff _).mpr hs)
    have ea : a' = _ := Option.some.inj (had'.symm.trans had)
    subst ea
    have hc : recordOf E₀ a' = some c := by
      rw [← hblk]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
    obtain ⟨c', i, hc', hi, hx⟩ := hu
    have ec : c' = c := Option.some.inj (hc'.symm.trans hc)
    rw [ec] at hi hx
    obtain ⟨hlt, hxe⟩ := Array.getElem?_eq_some_iff.mp hx
    have hlt' : i < c.refs.toList.length := by simpa using hlt
    have hxl : c.refs.toList[i]'hlt' = a := by simpa using hxe
    have hal := (hrefs i hlt' (by rw [Assembly.usedRefIdxs_eq]; exact hi)).1
    rw [hxl, ← hya] at hal
    rw [← hya]
    exact not_inert_of_topRec_refAllowed_ogc hS hH hval htwf y hal
  | ref ha' hu hns =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    obtain ⟨y, hy, hya⟩ := ha'.listed hH hw
    obtain ⟨c, i, hc, hi, hx⟩ := hu
    have hrec := topRec_recordOf_og hH y
    rw [hya] at hrec
    have ec : c = y.c := Option.some.inj (hc.symm.trans hrec)
    rw [ec] at hi hx
    obtain ⟨hal, hrest⟩ := (hw.closed y hy).2 i (by rw [Assembly.usedRefIdxs_eq]; exact hi) _ hx
    rcases hrest with ⟨-, r', hr', e, -⟩ | hcov
    · rw [← e] at hal ⊢
      exact not_inert_of_topRec_refAllowed_ogc hS hH hval htwf r' hal
    · exact absurd hcov hnc
  | @owner a₀ c₀ ha' hc hp =>
    obtain ⟨y, hy, hya⟩ := ha'.listed hH hw
    have hyc : y.c = c₀ := by
      have h1 := topRec_recordOf_og hH y
      rw [hya, hc] at h1
      exact (Option.some.inj h1).symm
    obtain ⟨cb, hcb, hca⟩ := topRec_proj_member_og hS hH y (hyc ▸ hp)
    rw [hya, hyc] at hcb hca
    have hblk : IsBlock cb := by
      rcases hca with ⟨hBa, hsb⟩ | ⟨ms, _, _, hms, -, -⟩
      · rw [← hBa, hc] at hcb
        exact (standalone_not_proj (Option.some.inj hcb ▸ hsb) hp).elim
      · exact ⟨ms, hms⟩
    exact hnoInertBlock hcb hblk
  | @evidenceRef r arr thm _ hr hm hthm hu hne hns =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    have hv := hvalG r hr
    obtain ⟨y, hy, hya⟩ := hw.evidenceRefs r hr arr thm _ hm hthm hu hne hnc
    rcases evidence_specKind_ogc (RoleVal.evidence_roleHasEquations_of_wf htwf hm) with h2 | h5
    · obtain ⟨a₀, had₀, -⟩ := validateRole_walks_ogc hv
      obtain ⟨raw, c, hsz, hh, hbl, hde, _, hrefs⟩ :=
        RoleVal.ValidateRoleIn.op_certificate_walks hv h2 had₀ hm hthm
      have hc : recordOf E₀ thm = some c := by
        rw [← hbl]; exact Claim.recordOf_hashed hS hH hh hsz (Ingress.deConstant_of_deConstantExact hde) hde
      obtain ⟨c', i, hc', hi, hx⟩ := hu
      have ec : c' = c := Option.some.inj (hc'.symm.trans hc)
      rw [ec] at hi hx
      obtain ⟨hlt, hxe⟩ := Array.getElem?_eq_some_iff.mp hx
      have hlt' : i < c.refs.toList.length := by simpa using hlt
      have hxl : c.refs.toList[i]'hlt' = a := by simpa using hxe
      have hne' : c.refs.toList[i]'hlt' ≠ a₀ := by rw [hxl]; intro e; exact hne (by rw [e]; exact had₀)
      obtain ⟨⟨h₁, h₁', rc, xp, r₁, cs₁, hrc, hx_a, ev_al, hs₁⟩, -⟩ :=
        hrefs i hlt' (by rw [Assembly.usedRefIdxs_eq]; exact hi) hne'
      have hal : Claim.RefAllowedIn calls t bAddr (some (RoleVal.groupValLimit g)) y.addr := by
        rw [hya, ← hxl]
        exact ⟨h₁, h₁', rc, xp, r₁, cs₁, hrc, hx_a, ev_al, hs₁⟩
      rw [← hya]
      exact not_inert_of_topRec_refAllowed_ogc hS hH hval htwf y hal
    · obtain ⟨rT, hrT, hrTa⟩ := hw.eqnsProofs _ hr h5 _ _ hm hthm
      obtain ⟨c, i, hc, hi, hx⟩ := hu
      have hrec := topRec_recordOf_og hH rT
      rw [hrTa] at hrec
      have ec : c = rT.c := Option.some.inj (hc.symm.trans hrec)
      rw [ec] at hi hx
      obtain ⟨hal, -⟩ := (hw.closed rT hrT).2 i (by rw [Assembly.usedRefIdxs_eq]; exact hi) _ hx
      rw [← hya] at hal ⊢
      exact not_inert_of_topRec_refAllowed_ogc hS hH hval htwf y hal
  | eqnsProof hr h5 hm hthm =>
    rintro ⟨ro, hin, had⟩
    have hv := hvalG _ hr
    obtain ⟨_, _, _, -, heqns⟩ := validateRole_walks_ogc hv
    obtain ⟨arr₀, hm₀, -, hprf⟩ := heqns (roleHasEquations_of_kind5_ogc _ h5)
    have harr : _ = arr₀ := RoleVal.evidence_eq_of_wf htwf hm hm₀
    subst harr
    obtain ⟨h, h', ap, ptr, nl₀, tty, val₀, cs, ⟨ab, hab, hEq⟩, ev, -, hsub, hld⟩ := (hprf _ hthm).1
    subst hEq
    obtain ⟨raw, c, hsz, hh, hba, hx, -, hhead⟩ := Claim.get_ci_head hab ev
    have hrec : recordOf E₀ (ixAddr ab) = some c := by
      rw [← hba]; exact Claim.recordOf_of_hashed hH (Core.hashed_mono hsub hh) hsz hx
    obtain ⟨a', raw', c', ax, had', hsz', hh', hblk', hde', hdeE', hinfo', -⟩ :=
      validate_role_inert_record_ogc (hval _ (groupOf_lt_80_ogc ro) ro (role_mem_groupRoles_ogc ro))
        (specKind_four_of_inert_ogc ro hin)
    have ea : a' = ixAddr ab := Option.some.inj (had'.symm.trans had)
    subst ea
    have hrec' : recordOf E₀ (ixAddr ab) = some c' := by
      rw [← hblk']; exact Claim.recordOf_hashed hS hH hh' hsz' hde' hdeE'
    have ec : c' = c := Option.some.inj (hrec'.symm.trans hrec)
    subst ec
    obtain ⟨nl, ty, hldv⟩ := hhead.axio ax hinfo'
    have hvEq := Except.ok.inj (hldv.symm.trans hld)
    injection hvEq with _ htag _
    exact absurd htag (by decide)
  | @eqnsAnchor r ar _ hr h5 har had =>
    rintro ⟨ro, hin, had'⟩
    have e : ar = ro := addressOf_role_inj_ogc htwf had had'
    subst e
    have h1 := eqnsAnchor_specKind_one_ogc r ar har
    have h4 := specKind_four_of_inert_ogc ar hin
    omega

private theorem localMemberGetCI_canonical_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    {B x : _root_.Address} {child : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hchild : recordOf E₀ x = some child)
    (hloc : LocalMemberGetCI calls child B x) :
    ∃ cb, recordOf E₀ B = some cb ∧ ConstAddrOf B cb x ∧
      IsProj child ∧ Ix.Cert.ownerOf x child = B ∧ child.refs = #[] := by
  obtain ⟨hmem, ax, ptr, r, h, h', cs, hax, rfl, hsub, ev⟩ := hloc
  obtain ⟨raw, c', -, hh, hba, hx, htv, hhead⟩ := Claim.get_ci_head hax ev
  have hcc : c' = child :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hchild)
      (Core.hashed_mono hsub hh) hba hx
  subst c'
  rcases hmem with ⟨⟨idx, blk⟩, hp, hblk⟩ | ⟨⟨idx, cidx, blk⟩, hp, hblk⟩
  · subst hblk
    have hproj : Assembly.IsProjInfo child.info := by rw [hp]; exact True.intro
    obtain ⟨hcanon, hab_eq⟩ := Claim.proj_canon hba hx htv hproj
    obtain ⟨cb, ms, ind, hbl, hmem', -⟩ := hhead.iPrj idx blk hp
    obtain ⟨hrec, hinfo⟩ := (hbl.mono hsub).stored hH
    have hcm : child = memberProjection blk idx.toNat (.indc ind) := by
      rw [Claim.memberProjection_indc, ← hp]; exact hcanon
    rw [hcm] at hab_eq
    refine ⟨cb, hrec, Or.inr ⟨ms, idx.toNat, .indc ind, hinfo,
      by rw [← Array.getElem?_toList]; exact hmem', Or.inl hab_eq⟩,
      Or.inr (Or.inl ⟨⟨idx, blk⟩, hp⟩), by simp [Ix.Cert.ownerOf, hp], ?_⟩
    rw [hcanon]
  · subst hblk
    have hproj : Assembly.IsProjInfo child.info := by rw [hp]; exact True.intro
    obtain ⟨hcanon, hab_eq⟩ := Claim.proj_canon hba hx htv hproj
    obtain ⟨cb, ms, ind, hbl, hmem', hlt, -⟩ := hhead.cPrj idx cidx blk hp
    obtain ⟨hrec, hinfo⟩ := (hbl.mono hsub).stored hH
    have hcm : child = constructorProjection blk idx.toNat cidx.toNat := by
      rw [Claim.constructorProjection_toNat, ← hp]; exact hcanon
    rw [hcm] at hab_eq
    refine ⟨cb, hrec, Or.inr ⟨ms, idx.toNat, .indc ind, hinfo,
      by rw [← Array.getElem?_toList]; exact hmem',
      Or.inr ⟨ind, cidx.toNat, rfl, by rw [← Array.length_toList]; exact hlt, hab_eq⟩⟩,
      Or.inr (Or.inr (Or.inl ⟨⟨idx, cidx, blk⟩, hp⟩)), by simp [Ix.Cert.ownerOf, hp], ?_⟩
    rw [hcanon]

set_option maxRecDepth 100000 in
private theorem standingRole_cases_ogc :
    ∀ ro ∈ Typing.standingRoles, (ro ∈ standardAxioms ∧ 6 ≤ Ix.SpecDigest.groupOf ro) ∨
      ro ∈ TableInhabit.basisRoleOrder := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem basisRoles_in_basisRows_ogc :
    TableInhabit.basisRoleOrder.all (fun r =>
      basisRows.any (fun e => RoleVal.committedDefaultRoleTable.addressOf? r == some e.1)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem role_mem_roleGroup_ogc (r : Ix.Kernel.Role) :
    r ∈ roleGroup (Ix.SpecDigest.groupOf r) := by
  cases r <;> decide

private theorem roleVal_groupValLimit_le_ogc (g : Nat) : RoleVal.groupValLimit g ≤ g := by
  unfold RoleVal.groupValLimit
  split
  · exact Nat.le_refl g
  · split
    · omega
    · split <;> omega

private theorem topRec_not_axiomLike_new_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hb : OrdinaryBasisRowsLoaded E₀) (hpre : PreludePinned t)
    (hax : OrdinaryAxiomRolesDeclared t E₀)
    {g : Nat} (hg6 : 6 ≤ g)
    (r : Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))
    (hlog : InLogic r.c) (hninert : ¬ InertAt t r.addr)
    (hnew : GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
      (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) r.addr) :
    ¬ IsAxiomLikeOg r.c := by
  intro hal
  have hrec := topRec_recordOf_og hH r
  have hdir : Claim.CheckedLimAt calls bAddr t r.addr (some (RoleVal.groupValLimit g)) := by
    rcases r.hchecked with ⟨ms, hms, -⟩ | hdir
    · rcases hal with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hms] at h <;> cases h
    · exact hdir
  obtain ⟨ro, had, hcase⟩ := Claim.checkedLimAt_standing_role hS hrec hlog hal hdir
  have hbasStored : ∀ ro' ∈ TableInhabit.basisRoleOrder, t.addressOf? ro' = some r.addr →
      OrdinaryStoredBelow calls bAddr t E₀ g r.addr := by
    intro ro' hbas had'
    have hdef := List.all_eq_true.mp basisRoles_in_basisRows_ogc ro' hbas
    simp only [List.any_eq_true, beq_iff_eq] at hdef
    obtain ⟨e, he, hra⟩ := hdef
    have hta : t.addressOf? ro' = some e.1 := by
      obtain ⟨b₀, t₀, hdef, hadm, heq⟩ := hpre
      have hroPre : ro' ∈ IxVM.Consistency.preludeRoles := by
        cases ro' <;> first | decide | exact absurd hbas (by decide)
      rw [heq ro' hroPre, RoleVal.admitBinding_committedDefault hdef hadm]
      exact hra
    have hae : r.addr = e.1 := Option.some.inj (had'.symm.trans hta)
    rw [hae]
    have hre := StoreInhabit.store_record_of_mem he
    unfold recordOf at hre
    cases hgt : basisStore.consts.get? e.1 with
    | none => rw [hgt] at hre; cases hre
    | some _ => exact Or.inl (by rw [hgt]; rfl)
  have hstored : OrdinaryStoredBelow calls bAddr t E₀ g r.addr := by
    rcases hcase with ⟨_, hlt, hst | hin⟩ | ⟨⟨q, hq⟩, hst⟩
    · rcases standingRole_cases_ogc ro hst with ⟨hsa, h6⟩ | hbas
      · exact Or.inr ⟨Ix.SpecDigest.groupOf ro, h6,
          Nat.lt_of_lt_of_le (hlt _ rfl) (roleVal_groupValLimit_le_ogc g),
          Or.inl (Or.inr (Or.inr ⟨ro, role_mem_roleGroup_ogc ro, hsa, had⟩))⟩
      · exact hbasStored ro hbas had
    · exact (hninert ⟨ro, hin, had⟩).elim
    · rcases standingRole_cases_ogc ro hst with ⟨hsa, -⟩ | hbas
      · obtain ⟨c', ax, hc', hax', -⟩ := hax ro hsa r.addr had
        have ec : c' = r.c := Option.some.inj (hc'.symm.trans hrec)
        rw [ec, hq] at hax'; cases hax'
      · exact hbasStored ro hbas had
  have hR0 : recordOf (ordinaryGroupStore' calls bAddr t E₀ g) r.addr = some r.c :=
    (ordinaryGroupStore'_recordOf hb hg6).mpr ⟨hstored, hrec⟩
  rw [hnew.2] at hR0
  cases hR0

private theorem checkFamilyCallAt_of_ordinaryFamOf_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {g : Nat} {B rb : _root_.Address}
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hfb : ordinaryFamOf calls bAddr t g B = some rb) :
    CheckFamilyCallAt calls bAddr t E₀ (some (RoleVal.groupValLimit g)) B rb := by
  obtain ⟨_, _, rc, blk, h₀, loc, mid, aft, own, recA, hrc, _, ⟨_, ev_loc⟩, hown, hBeq,
    hrecA, hrbEq, _, ⟨recBytes, c, hh, hbl, hsz, hde⟩, out, cs_fam, hcfMem, ev_fam, hsub_fam⟩ :=
    ordinaryFamOf_spec hfb
  have hrec : recordOf E₀ rb = some c := by
    rw [← hbl]; exact Claim.recordOf_of_hashed hH hh hsz hde
  exact ⟨rc, blk, loc, out, mid, aft, cs_fam, own, recA, c,
    hrc.mono ev_loc.heap_extends,
    Bytes.repAddressRef_heapMono₂ Core.addrTy ev_loc.heap_extends hown, hBeq,
    hrecA, hrbEq, hcfMem, ev_fam, hsub_fam, hrec⟩

private theorem checkedRecord_inLogic_ogc {calls : List (Call F)} {E₀ : Ixon.Env}
    {block locator : SV} {recAddr owner : ByteAddr} {after : Heap F} {crb : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀)
    (hrec : recordOf E₀ (ixAddr recAddr) = some crb)
    (hchk : CheckedRecord calls block locator recAddr owner after)
    (hnoColl : ¬ HashConflict calls) :
    InLogic crb := by
  obtain ⟨bytes, c, rs, _, _, _, _, _, _, _, _, _, _,
    hHash, hBlake, hDe, hMuts, _, _, hOnly, _, hSib, _⟩ := hchk
  have hEqC : c = crb := by
    unfold recordOf at hrec
    cases hget : E₀.consts.get? (ixAddr recAddr) with
    | none => rw [hget] at hrec; cases hrec
    | some lc =>
      rw [hget] at hrec; simp only [Option.bind_some] at hrec
      obtain ⟨hHashLC, hBlakeLC⟩ := hS.loaded.1 (ixAddr recAddr) lc hget
      have hBytesEq : bytes = lc.rawBytes := by
        by_contra hne
        exact hnoColl ⟨bytes, lc.rawBytes, hHash, hHashLC, hne, hBlake.trans hBlakeLC.symm⟩
      rw [← hBytesEq, hDe] at hrec
      exact Option.some.inj hrec
  subst hEqC
  simp only [InLogic, hMuts]
  intro m hm
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
  have hgi : rs[i]? = some rs[i] := Array.getElem?_eq_getElem (by simpa using hi)
  obtain ⟨r, hr⟩ := hOnly rs[i] (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hgi))
  rw [hr] at hgi
  change InLogicMut rs[i]
  rw [hr]
  exact (hSib i r hgi).1

private theorem ordinaryFamRecRecord_of_ordinaryFamOf_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {g : Nat} {B rb : _root_.Address}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hnoColl : ¬ HashConflict calls)
    (hfb : ordinaryFamOf calls bAddr t g B = some rb) :
    ∃ crb rs, OrdinaryFamRecRecord E₀ rb crb rs ∧ 1 < rs.size ∧ InLogic crb := by
  obtain ⟨_, _, _, _, _, _, _, _, _, recA, _, _, _, _, _, _, hrbEq, hchk,
    ⟨recBytes, c, hh, hbl, hsz, hde⟩, _⟩ := ordinaryFamOf_spec hfb
  have hrec : recordOf E₀ rb = some c := by
    rw [← hbl]; exact Claim.recordOf_of_hashed hH hh hsz hde
  rw [← hrbEq] at hrec ⊢
  obtain ⟨rs, hR, hgt1⟩ := ordinaryFamRecRecord_of_checkedRecord hS hH hrec hchk hnoColl
  exact ⟨c, rs, hR, hgt1, checkedRecord_inLogic_ogc hS hrec hchk hnoColl⟩

private theorem localMember_from_proj_block_ogc {h h' : Heap F} {c : Ixon.Constant} {x_c r : SV}
    {cs : List (Call F)} (hrep : Claim.RepConstant h c x_c) (shape : LocalKind x_c)
    (ev : ObsFn Obs.W "KernelModeled::projection_block" [x_c] h r h' cs) :
    h' = h ∧ ∃ b : ByteAddr, AddressRef h b r ∧ LocalMember c (ixAddr b) := by
  obtain ⟨infoVal, _, _, _, _, rfl, hinfo, -, -, -, -⟩ := hrep
  match Obs.«KernelModeled::projection_block».obs ev with
  | .IPrj (hv15 := hv) (he95 := hr) (he96 := hh) .. =>
    injection hv with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [hargs.1] at hinfo
    cases hc : c.info with
    | iPrj p =>
      rw [hc] at hinfo
      obtain ⟨pv, hpv, blkPtr, hmk, b, hb_rep, hb_eq⟩ := hinfo
      injection hpv with _ _ hpa; simp only [List.cons.injEq, and_true] at hpa
      rw [← hpa] at hmk; injection hmk with _ _ hpa2; simp only [List.cons.injEq, and_true] at hpa2
      rw [← hpa2.2] at hb_rep; subst hr
      exact ⟨hh, b, hb_rep, .inl ⟨p, hc, by rw [hb_eq]⟩⟩
    | defn _ | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | dPrj _ | muts _ =>
      rw [hc] at hinfo; obtain ⟨_, hbad, -⟩ := hinfo; simp at hbad
  | .CPrj (hv15 := hv) (he145 := hr) (he146 := hh) .. =>
    injection hv with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [hargs.1] at hinfo
    cases hc : c.info with
    | cPrj p =>
      rw [hc] at hinfo
      obtain ⟨pv, hpv, blkPtr, hmk, b, hb_rep, hb_eq⟩ := hinfo
      injection hpv with _ _ hpa; simp only [List.cons.injEq, and_true] at hpa
      rw [← hpa] at hmk; injection hmk with _ _ hpa2; simp only [List.cons.injEq, and_true] at hpa2
      rw [← hpa2.2.2] at hb_rep; subst hr
      exact ⟨hh, b, hb_rep, .inr ⟨p, hc, by rw [hb_eq]⟩⟩
    | defn _ | recr _ | axio _ | quot _ | iPrj _ | rPrj _ | dPrj _ | muts _ =>
      rw [hc] at hinfo; obtain ⟨_, hbad, -⟩ := hinfo; simp at hbad
  | .RPrj (hv15 := hv) .. | .DPrj (hv15 := hv) .. =>
    rw [hv] at shape
    obtain ⟨_, _, _, _, _, eq | eq⟩ := shape <;> simp at eq

private theorem check_family_refs_from_full_ogc {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {B : _root_.Address}
    (hH : LoadedReads.HashedRecordsStored calls E₀) :
    ∀ (refs : List _root_.Address) (i : Nat) {idxs : List Nat} {rc bp rp up r : SV}
      {h h' : Heap F} {cs : List (Call F)},
      i + refs.length < 8589934592 →
      Claim.RCLimRep t b lim h rc →
      BaseSeams.addr h bp B →
      RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs rp →
      Claim.RepSortedIdxFrom h idxs i up →
      ObsFn Obs.W "KernelModeled::check_family_refs_from" [rc, bp, rp, up, .field (i : F)] h r h' cs →
      (∀ cl ∈ cs, cl ∈ calls) →
      ∀ j (hj : j < refs.length), i + j ∈ idxs → ¬ Claim.CoveredAt t lim refs[j] →
        (∃ child, recordOf E₀ refs[j] = some child ∧ LocalMemberGetCI calls child B refs[j]) ∨
        (Claim.RefAllowedIn calls t b lim refs[j] ∧
          Claim.OpOrderedAt t lim refs[j] ∧
          ∃ recs : List (Claim.TopRec calls b t lim),
            Claim.TopRecsClosed recs ∧ Claim.TopRecsOrdered recs ∧
            (∃ y ∈ recs, y.addr = refs[j]) ∧
            ∃ cs_x, cs_x.length < cs.length ∧ WalkCallIn calls b t lim refs[j] cs_x) := by
  intro refs
  induction refs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hj; cases hj
  | cons a rest ih =>
    intro i idxs rc bp rp up r h h' cs hbound hrc hB hrep pending ev hsub
    match Obs.«KernelModeled::check_family_refs_from».obs ev with
    | .Nil (ld_bolbylmd := nil) .. => cases Lib.rep_nil_of_load hrep nil
    | .Cons (x_a := x_a) (x_rest := x_rest) (m_sszfdvej := afterHead)
        (cs_tlqgjtrw := cs_later) (ld_bolbylmd := cons) (ev_wwwxraaz := pop)
        (sg_opqpxwys := head) (op_sfthdhtg := inc) (ev_auidqgnf := later) (hc_gtnunfxa := parts) .. =>
      obtain ⟨_, _, eq, ha, tail⟩ := Lib.rep_cons_of_load hrep cons
      injection eq with he ht; subst he ht
      obtain ⟨rfl, hit, pending'⟩ := Claim.sorted_pop_spec idxs (by simp at hbound; omega) pending pop
      have hseg : Heap.Extends h afterHead ∧
          (i ∈ idxs → ¬ Claim.CoveredAt t lim a →
            (∃ child, recordOf E₀ a = some child ∧ LocalMemberGetCI calls child B a) ∨
            (Claim.RefAllowedIn calls t b lim a ∧
              Claim.OpOrderedAt t lim a ∧
              ∃ recs : List (Claim.TopRec calls b t lim),
                Claim.TopRecsClosed recs ∧ Claim.TopRecsOrdered recs ∧
                (∃ y ∈ recs, y.addr = a) ∧
                ∃ cs_x, cs_x.length < cs.length ∧ WalkCallIn calls b t lim a cs_x)) := by
        match head with
        | .n1_IPrj_n1 (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_jekfurcv := proj)
            (ev_evdntviv := eq) (ev_pdwwvmqu := get) (he_tdidpmgr := endHeap)
            (hc_vbttvlrf := hcs_seg) .. =>
          rw [endHeap]
          have ext := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans <| eq.heap_extends.trans get.heap_extends
          refine ⟨ext, fun _ _ => Or.inl ?_⟩
          obtain ⟨step, raw, c, hsz, hh, hbl, _, hexact, rep, _⟩ :=
            Claim.load_verified_constant_de (BaseSeams.addr_mono allow.heap_extends ha) load
          have hcE : recordOf E₀ a = some c := by
            rw [← hbl]
            exact Claim.recordOf_of_hashed hH
              (Core.hashed_mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])) hh) hsz hexact
          obtain ⟨rfl, b_blk, held, member⟩ := localMember_from_proj_block_ogc rep ⟨_, _, _, _, _, .inl rfl⟩ proj
          obtain ⟨a_blk, actual, hBeq⟩ := BaseSeams.addr_mono (allow.heap_extends.trans step) hB
          have hcmp := (Lib.address_eq_spec eq held actual).1
          have heqB : b_blk = a_blk := by
            by_cases test : b_blk = a_blk
            · exact test
            · rw [ite_eq_right test] at hcmp; exact (one_ne_zero (Aiur.Value.field.inj hcmp)).elim
          subst heqB; rw [hBeq] at member
          obtain ⟨ax, hax, hixA⟩ :=
            BaseSeams.addr_mono (allow.heap_extends.trans (load.heap_extends.trans eq.heap_extends)) ha
          exact ⟨c, hcE, member, ax, x_a, _, _, _, _, hax, hixA,
            fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl]), get⟩
        | .n1_IPrj_other_n0 (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_jekfurcv := proj)
            (ev_evdntviv := eq) (ev_asuqxcfl := cov) (ev_niyocvrr := ctx)
            (ev_rvyzaitg := recursed) (hc_lzfhsbsa := hcs_seg) .. =>
          have extPre := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans <| eq.heap_extends.trans cov.heap_extends
          have ext := extPre.trans (ctx.heap_extends.trans recursed.heap_extends)
          refine ⟨ext, fun _ hnc => Or.inr ?_⟩
          have hal : Claim.RefAllowedIn calls t b lim a :=
            ⟨_, _, _, _, _, _, hrc, ha, allow, fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])⟩
          have hordA := Claim.walk_ctx_ordered (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) ctx
          obtain ⟨ext_wc, hwc⟩ := Claim.walk_ctx_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) ctx
          rcases hwc with rfl | ⟨hcov, -⟩
          · obtain ⟨-, recs, hmem, hcl, hord, -⟩ :=
              Claim.run_check_transitive_lim_ordered (hrc.mono (extPre.trans ext_wc))
                (BaseSeams.addr_mono (extPre.trans ext_wc) ha) recursed
            obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
            refine ⟨hal, hordA,
              recs.map (Claim.TopRec.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl]))),
              hcl.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])),
              hord.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])),
              ⟨y.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])),
                List.mem_map.mpr ⟨y, hy, rfl⟩, hya⟩,
              ⟨_, by rw [parts, hcs_seg]; simp only [List.length_cons, List.length_append]; omega,
                _, x_a, _, _, _, hrc.mono (extPre.trans ext_wc),
                BaseSeams.addr_mono (extPre.trans ext_wc) ha, recursed,
                fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])⟩⟩
          · exact (hnc hcov).elim
        | .n1_IPrj_other_other (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_jekfurcv := proj)
            (ev_evdntviv := eq) (ev_asuqxcfl := cov) (hne_isbppksl := nonzero)
            (he_wgnnyyvb := endHeap) .. =>
          rw [endHeap]
          have extPre := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans eq.heap_extends
          refine ⟨extPre.trans cov.heap_extends, fun _ hnc => ?_⟩
          obtain ⟨-, hv⟩ := Claim.walk_covered_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) cov
          rcases hv with hv0 | hcov
          · exact absurd hv0 nonzero
          · exact (hnc hcov).elim
        | .n1_CPrj_n1 (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_ogqbglyq := proj)
            (ev_mlkabjcr := eq) (ev_wrapoprg := get) (he_hysqhcqs := endHeap)
            (hc_tolrqqxc := hcs_seg) .. =>
          rw [endHeap]
          have ext := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans <| eq.heap_extends.trans get.heap_extends
          refine ⟨ext, fun _ _ => Or.inl ?_⟩
          obtain ⟨step, raw, c, hsz, hh, hbl, _, hexact, rep, _⟩ :=
            Claim.load_verified_constant_de (BaseSeams.addr_mono allow.heap_extends ha) load
          have hcE : recordOf E₀ a = some c := by
            rw [← hbl]
            exact Claim.recordOf_of_hashed hH
              (Core.hashed_mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])) hh) hsz hexact
          obtain ⟨rfl, b_blk, held, member⟩ := localMember_from_proj_block_ogc rep ⟨_, _, _, _, _, .inr rfl⟩ proj
          obtain ⟨a_blk, actual, hBeq⟩ := BaseSeams.addr_mono (allow.heap_extends.trans step) hB
          have hcmp := (Lib.address_eq_spec eq held actual).1
          have heqB : b_blk = a_blk := by
            by_cases test : b_blk = a_blk
            · exact test
            · rw [ite_eq_right test] at hcmp; exact (one_ne_zero (Aiur.Value.field.inj hcmp)).elim
          subst heqB; rw [hBeq] at member
          obtain ⟨ax, hax, hixA⟩ :=
            BaseSeams.addr_mono (allow.heap_extends.trans (load.heap_extends.trans eq.heap_extends)) ha
          exact ⟨c, hcE, member, ax, x_a, _, _, _, _, hax, hixA,
            fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl]), get⟩
        | .n1_CPrj_other_n0 (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_ogqbglyq := proj)
            (ev_mlkabjcr := eq) (ev_hrnqzlnx := cov) (ev_qhivnsqn := ctx)
            (ev_bayujvru := recursed) (hc_mdogjxmx := hcs_seg) .. =>
          have extPre := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans <| eq.heap_extends.trans cov.heap_extends
          have ext := extPre.trans (ctx.heap_extends.trans recursed.heap_extends)
          refine ⟨ext, fun _ hnc => Or.inr ?_⟩
          have hal : Claim.RefAllowedIn calls t b lim a :=
            ⟨_, _, _, _, _, _, hrc, ha, allow, fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])⟩
          have hordA := Claim.walk_ctx_ordered (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) ctx
          obtain ⟨ext_wc, hwc⟩ := Claim.walk_ctx_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) ctx
          rcases hwc with rfl | ⟨hcov, -⟩
          · obtain ⟨-, recs, hmem, hcl, hord, -⟩ :=
              Claim.run_check_transitive_lim_ordered (hrc.mono (extPre.trans ext_wc))
                (BaseSeams.addr_mono (extPre.trans ext_wc) ha) recursed
            obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
            refine ⟨hal, hordA,
              recs.map (Claim.TopRec.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl]))),
              hcl.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])),
              hord.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])),
              ⟨y.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])),
                List.mem_map.mpr ⟨y, hy, rfl⟩, hya⟩,
              ⟨_, by rw [parts, hcs_seg]; simp only [List.length_cons, List.length_append]; omega,
                _, x_a, _, _, _, hrc.mono (extPre.trans ext_wc),
                BaseSeams.addr_mono (extPre.trans ext_wc) ha, recursed,
                fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])⟩⟩
          · exact (hnc hcov).elim
        | .n1_CPrj_other_other (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_ogqbglyq := proj)
            (ev_mlkabjcr := eq) (ev_hrnqzlnx := cov) (hne_ifuijhli := nonzero)
            (he_qqsilipx := endHeap) .. =>
          rw [endHeap]
          have extPre := allow.heap_extends.trans <| load.heap_extends.trans <|
            proj.heap_extends.trans eq.heap_extends
          refine ⟨extPre.trans cov.heap_extends, fun _ hnc => ?_⟩
          obtain ⟨-, hv⟩ := Claim.walk_covered_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) cov
          rcases hv with hv0 | hcov
          · exact absurd hv0 nonzero
          · exact (hnc hcov).elim
        | .n1_other_other_n0 (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_vpcrwfvg := cov)
            (ev_lgopuymf := ctx) (ev_eefiocap := recursed) (hc_ukzoqrpk := hcs_seg) .. =>
          have extPre := allow.heap_extends.trans <| load.heap_extends.trans cov.heap_extends
          have ext := extPre.trans (ctx.heap_extends.trans recursed.heap_extends)
          refine ⟨ext, fun _ hnc => Or.inr ?_⟩
          have hal : Claim.RefAllowedIn calls t b lim a :=
            ⟨_, _, _, _, _, _, hrc, ha, allow, fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])⟩
          have hordA := Claim.walk_ctx_ordered (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) ctx
          obtain ⟨ext_wc, hwc⟩ := Claim.walk_ctx_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) ctx
          rcases hwc with rfl | ⟨hcov, -⟩
          · obtain ⟨-, recs, hmem, hcl, hord, -⟩ :=
              Claim.run_check_transitive_lim_ordered (hrc.mono (extPre.trans ext_wc))
                (BaseSeams.addr_mono (extPre.trans ext_wc) ha) recursed
            obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
            refine ⟨hal, hordA,
              recs.map (Claim.TopRec.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl]))),
              hcl.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])),
              hord.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])),
              ⟨y.mono (fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])),
                List.mem_map.mpr ⟨y, hy, rfl⟩, hya⟩,
              ⟨_, by rw [parts, hcs_seg]; simp only [List.length_cons, List.length_append]; omega,
                _, x_a, _, _, _, hrc.mono (extPre.trans ext_wc),
                BaseSeams.addr_mono (extPre.trans ext_wc) ha, recursed,
                fun cl hcl => hsub cl (by rw [parts, hcs_seg]; simp [hcl])⟩⟩
          · exact (hnc hcov).elim
        | .n1_other_other_other (ev_icqlvczq := allow) (ev_mkofklti := load) (ev_vpcrwfvg := cov)
            (hne_icgudccs := nonzero) (he_rykqoiox := endHeap) .. =>
          rw [endHeap]
          have extPre := allow.heap_extends.trans load.heap_extends
          refine ⟨extPre.trans cov.heap_extends, fun _ hnc => ?_⟩
          obtain ⟨-, hv⟩ := Claim.walk_covered_lim_spec (hrc.mono extPre) (BaseSeams.addr_mono extPre ha) cov
          rcases hv with hv0 | hcov
          · exact absurd hv0 nonzero
          · exact (hnc hcov).elim
        | .other (hne_yeueqpng := miss) (he_eemargwo := endHeap) .. =>
          rw [endHeap]
          exact ⟨Heap.Extends.refl _, fun hin => absurd (hit.mpr hin) miss⟩
      obtain ⟨ext1, hhead⟩ := hseg
      simp only [evalBinOp, Except.ok.injEq] at inc
      subst inc
      have plus : (i : F) + 1 = ((i + 1 : Nat) : F) := by push_cast; rfl
      rw [plus] at later
      intro j hj hij hnc
      cases j with
      | zero => exact hhead (by simpa using hij) (by simpa using hnc)
      | succ j' =>
        have hj' : j' < rest.length := by simpa using hj
        have hij' : i + 1 + j' ∈ idxs := by
          have : i + 1 + j' = i + (j' + 1) := by omega
          rwa [this]
        exact (ih (i + 1) (by simp at hbound; omega) (hrc.mono ext1) (BaseSeams.addr_mono ext1 hB)
          (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext1 tail)
          (pending'.mono ext1) later (fun cl hcl => hsub cl (by rw [parts]; simp [hcl]))
          j' hj' hij' (by simpa using hnc)).imp_right (fun ⟨hal, hordA, recs, hcl, hord, hy, cs_x, hlt, hwx⟩ =>
            ⟨hal, hordA, recs, hcl, hord, hy, cs_x,
              Nat.lt_trans hlt (by rw [parts]; simp only [List.length_cons, List.length_append]; omega), hwx⟩)

private theorem check_family_refs_ev_lt_ogc {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {B rb x : _root_.Address}
    {rc block recBlock out : SV} {h h' : Heap F} {cs_fam : List (Call F)}
    {own recA : ByteAddr}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hrc : Claim.RCLimRep t b lim h rc)
    (hown : AddressRef h own block) (hBeq : ixAddr own = B)
    (hrecA : AddressRef h recA recBlock) (hrbEq : ixAddr recA = rb)
    (ev : ObsFn W "KernelModeled::check_family" [rc, block, recBlock] h out h' cs_fam)
    (hsub : ∀ cl ∈ cs_fam, cl ∈ calls)
    (hu : UsedRef E₀ rb x) (hnc : ¬ Claim.CoveredAt t lim x) :
    Claim.SourceSafe E₀ x ∧
    ((∃ child, recordOf E₀ x = some child ∧ LocalMemberGetCI calls child B x) ∨
      (Claim.RefAllowedIn calls t b lim x ∧
        Claim.OpOrderedAt t lim x ∧
        ∃ recs : List (Claim.TopRec calls b t lim),
          Claim.TopRecsClosed recs ∧ Claim.TopRecsOrdered recs ∧
          (∃ y ∈ recs, y.addr = x) ∧
          ∃ cs_x, cs_x.length < cs_fam.length ∧ WalkCallIn calls b t lim x cs_x)) := by
  match Obs.«KernelModeled::check_family».obs ev with
  | .run (v_nqyptozu := clean) (m_rxbgpaux := start) (cs_ssgrvicb := cs_rw)
      (ev_spdgszmw := strip) (ev_txlftlfq := refWalk) (hc1474 := hcs_fam) .. =>
    have hcleanEq : clean = rc := role_ctx_without_axioms_eq_ogc hrc strip
    subst clean
    have extPre : Heap.Extends h start :=
      (ev.call_heap_bounds
        (cl := ⟨"KernelModeled::check_family_refs", [rc, block, recBlock], start⟩)
        (by rw [hcs_fam]; simp)).1
    have hsub_rw : ∀ cl ∈ cs_rw, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcs_fam]; simp [hcl])
    match Obs.«KernelModeled::check_family_refs».obs refWalk with
    | .run (m_ykagbojo := hm) (x_refs := rp) (cs_zvqrcazh := csSafeOuter) (cs_fqztgrhh := csWalk)
        (ev_crkizsgj := rd) (ev_hrjqjhbj := idxs)
        (ev_cibsergi := safe) (ev_gpjwpkhv := walk) (hc_sgljalbe := hcs_rw) .. =>
      obtain ⟨ext_rd, rawBytes, c, hsz, hh_rd, hbl_rd, _, hexact_rd, rep_rd, _⟩ :=
        Claim.load_verified_constant_de
          (BaseSeams.addr_mono extPre ⟨recA, hrecA, hrbEq⟩) rd
      obtain ⟨c', idx, hc', hused, hget⟩ := hu
      have hcc : c = c' :=
        hS.record_eq ((hS.recordOf_eq_recordAt rb).symm.trans hc')
          (Core.hashed_mono (fun cl hcl => hsub_rw cl (by rw [hcs_rw]; simp [hcl])) hh_rd)
          hbl_rd hexact_rd
      subst c'
      obtain ⟨ext_idx, hsorted⟩ := Claim.const_idxs_of_spec rep_rd idxs
      have ext_ord := ext_idx.trans safe.heap_extends
      have hrefs_rep : RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem hm
          c.refs.toList rp := by
        obtain ⟨_, _, _, _, _, eq, _, _, hrefs, _, _⟩ := rep_rd
        simp only [Aiur.Value.construct.injEq, List.cons.injEq, and_true, true_and] at eq
        rcases eq with ⟨_, _, e, _, _⟩
        rw [← e] at hrefs
        exact repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext_idx hrefs
      have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound rawBytes c hexact_rd
      have hrefs_bound : 0 + c.refs.toList.length < 8589934592 := by
        have : c.refs.size ≤ c.resourceSize := by dsimp [Ixon.Constant.resourceSize]; omega
        rw [Nat.zero_add, Array.length_toList]; omega
      obtain ⟨hi, hx⟩ := Array.getElem?_eq_some_iff.mp hget
      have hi' : idx < c.refs.toList.length := by simpa using hi
      have hgetL : c.refs.toList[idx]'hi' = x := by simpa using hx
      have hsafeX : Claim.SourceSafe E₀ x := by
        match Obs.«KernelModeled::assert_inner_refs_safe».obs safe with
        | .run (cs_svbeyhut := csSafe) (ev_mxwoukvn := evSafe) (hc_sgljalbe := hcsSafe) .. =>
          have hsubSafe : ∀ cl ∈ csSafe, cl ∈ calls :=
            fun cl hcl => hsub_rw cl (by rw [hcs_rw]; simp [show cl ∈ csSafeOuter by rw [hcsSafe]; simp [hcl]])
          have hfull := Claim.assert_safe_used_refs_full_spec hS c.refs.toList 0 hrefs_bound
            ((hrc.mono extPre).mono (ext_rd.trans ext_idx)) hrefs_rep hsorted evSafe hsubSafe
          have h1 := (hfull idx hi' (by rw [Nat.zero_add, Assembly.usedRefIdxs_eq]; exact hused)).2
          rw [hgetL] at h1
          exact h1 hnc
      have hfull := check_family_refs_from_full_ogc hH c.refs.toList 0 hrefs_bound
        ((hrc.mono extPre).mono (ext_rd.trans ext_ord))
        (BaseSeams.addr_mono (extPre.trans (ext_rd.trans ext_ord)) ⟨own, hown, hBeq⟩)
        (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ safe.heap_extends hrefs_rep)
        (hsorted.mono safe.heap_extends) walk
        (fun cl hcl => hsub_rw cl (by rw [hcs_rw]; simp [hcl]))
        idx hi' (by rw [Nat.zero_add, Assembly.usedRefIdxs_eq]; exact hused)
        (by rw [hgetL]; exact hnc)
      rw [hgetL] at hfull
      have hltW : csWalk.length < cs_fam.length := by
        have h1 : csWalk.length < cs_rw.length := by
          rw [hcs_rw]; simp only [List.length_cons, List.length_append]; omega
        have h2 : cs_rw.length < cs_fam.length := by
          rw [hcs_fam]; simp only [List.length_cons, List.length_append]; omega
        exact Nat.lt_trans h1 h2
      exact ⟨hsafeX, hfull.imp_right fun ⟨hal, hordA, recs, hcl, hord, hy, cs_x, hlt, hwx⟩ =>
        ⟨hal, hordA, recs, hcl, hord, hy, cs_x, Nat.lt_trans hlt hltW, hwx⟩⟩

private theorem check_family_refs_full_ogc {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat} {B rb x : _root_.Address}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hcf : CheckFamilyCallAt calls b t E₀ lim B rb)
    (hu : UsedRef E₀ rb x) (hnc : ¬ Claim.CoveredAt t lim x) :
    Claim.SourceSafe E₀ x ∧
    ((∃ child, recordOf E₀ x = some child ∧ LocalMemberGetCI calls child B x) ∨
      (Claim.RefAllowedIn calls t b lim x ∧
        Claim.OpOrderedAt t lim x ∧
        ∃ recs : List (Claim.TopRec calls b t lim),
          Claim.TopRecsClosed recs ∧ Claim.TopRecsOrdered recs ∧
          (∃ y ∈ recs, y.addr = x) ∧
          ∃ cs_x, WalkCallIn calls b t lim x cs_x)) := by
  obtain ⟨rc, block, recBlock, out, h, h', cs_fam, own, recA, _, hrc, hown, hBeq, hrecA, hrbEq,
    _, ev, hsub, _⟩ := hcf
  have h1 := check_family_refs_ev_lt_ogc hS hH hrc hown hBeq hrecA hrbEq ev hsub hu hnc
  exact ⟨h1.1, h1.2.imp_right fun ⟨hal, hordA, recs, hcl, hord, hy, cs_x, _, hwx⟩ =>
    ⟨hal, hordA, recs, hcl, hord, hy, cs_x, hwx⟩⟩

/-- 3-way invariant for `OrdinaryPayReach`: every address reached through `ordinaryPay` in group
`g` (`6 ≤ g < 80`) is either an authenticated ordinary recursor block `rb = ordinaryFamOf g B`,
a safe non-inert walked record in some closed list, or a local projection member of a safe walked block. -/
private theorem ordinaryPayReach_cases {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (htwf : t.wf = true)
    {g : Nat} (_hg6 : 6 ≤ g) (hg : g < 80)
    {recsW : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    (hw : OrdinaryGroupWalked calls bAddr t E₀ g recsW)
    {a : _root_.Address} (hpr : OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g a) :
    (∃ B, ordinaryFamOf calls bAddr t g B = some a ∧
      ∃ recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
        Claim.TopRecsClosed recs ∧ ∃ rB ∈ recs, rB.addr = B ∧ Claim.SourceSafe E₀ B) ∨
    (∃ recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
      Claim.TopRecsClosed recs ∧ ∃ r ∈ recs, r.addr = a ∧ Claim.SourceSafe E₀ a ∧ ¬ InertAt t a) ∨
    (∃ B child, recordOf E₀ a = some child ∧ LocalMemberGetCI calls child B a ∧
      ∃ recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
        Claim.TopRecsClosed recs ∧ ∃ rB ∈ recs, rB.addr = B ∧ Claim.SourceSafe E₀ B) := by
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hax := ordinaryAxiomRolesDeclared_of_validated hH hrun.validated
  have hnoColl : ¬ HashConflict calls := by
    intro ⟨b₁, b₂, h1, h2, hne, hbl⟩
    exact hne (hS.hashed_inj h1 h2 hbl)
  induction hpr with
  | @payload B rb hB hpay =>
    obtain ⟨rB, hrB, hrBa⟩ := hB.listed hH hw
    exact Or.inl ⟨B, hpay, recsW, hw.closed, rB, hrB, hrBa,
      ordinaryGroupReach_safe hS hH hrun.validated hax hg hw hB⟩
  | @payloadOf B rb hB hpay ih =>
    rcases ih with ⟨B₀, hfb₀, -⟩ | ⟨recs, hcl, rB, hrB, hrBa, hsafeB, -⟩ | ⟨B₀, child, hch, hloc, -⟩
    · exfalso
      obtain ⟨crb₀, rs₀, hR₀, _, _⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb₀
      have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hpay
      obtain ⟨cb, ms, ind₀, _, _, _, _, _, hcbE, hmsB, hm0, -⟩ :=
        checkFamilyCallAt_ind0_motiveCarrier0 hS hH hrun.bounded hcf
      have ec : crb₀ = cb := Option.some.inj (hR₀.record.symm.trans hcbE)
      have ems : rs₀ = ms := Ixon.ConstantInfo.muts.inj ((ec ▸ hR₀.muts).symm.trans hmsB)
      obtain ⟨r₀, hbad⟩ := hR₀.recs (.indc ind₀) (ems ▸ Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm0))
      cases hbad
    · exact Or.inl ⟨B, hpay, recs, hcl, rB, hrB, hrBa, hsafeB⟩
    · exfalso
      obtain ⟨_, _, _, hproj, -⟩ := localMemberGetCI_canonical_ogc hS hH hch hloc
      have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hpay
      obtain ⟨cb, ms, _, _, _, _, _, _, hcbE, hmsB, -⟩ :=
        checkFamilyCallAt_ind0_motiveCarrier0 hS hH hrun.bounded hcf
      have e : child = cb := Option.some.inj (hch.symm.trans hcbE)
      rw [e] at hproj
      exact proj_not_block hproj ⟨ms, hmsB⟩
  | @ref x y hx hu hns ih =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    rcases ih with ⟨B, hfb, recsB, hclB, rB, hrB, hrBa, hsafeB⟩ |
        ⟨recs, hcl, r, hr, hra, hsafeX, -⟩ | ⟨B, child, hch, hloc, -⟩
    · have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hfb
      obtain ⟨hsafeY, ⟨child, hchild, hlocM⟩ | ⟨hal, _, recsY, hclY, _, ⟨rY, hrY, hrYa⟩, -⟩⟩ :=
        check_family_refs_full_ogc hS hH hcf hu hnc
      · exact Or.inr (Or.inr ⟨B, child, hchild, hlocM, recsB, hclB, rB, hrB, hrBa, hsafeB⟩)
      · have hninY : ¬ InertAt t y := by
          rw [← hrYa] at hal ⊢
          exact not_inert_of_topRec_refAllowed_ogc hS hH hrun.validated htwf rY hal
        exact Or.inr (Or.inl ⟨recsY, hclY, rY, hrY, hrYa, hsafeY, hninY⟩)
    · obtain ⟨c, i, hc, hi, hget⟩ := hu
      have hrec := topRec_recordOf_og hH r
      rw [hra] at hrec
      have ec : c = r.c := Option.some.inj (hc.symm.trans hrec)
      rw [ec] at hi hget
      obtain ⟨hal, hrest⟩ := (hcl r hr).2 i (by rw [Assembly.usedRefIdxs_eq]; exact hi) y hget
      rcases hrest with ⟨-, r', hr', e, -⟩ | hcov
      · have hgd := r.hguard
        rw [hra] at hgd
        have hsafeY : Claim.SourceSafe E₀ y :=
          Claim.RecordRefsIn.safe hS hH hrec hsafeX hgd i hi
            y (by simpa using hget) hnc
        have hninY : ¬ InertAt t y := by
          rw [← e] at hal ⊢
          exact not_inert_of_topRec_refAllowed_ogc hS hH hrun.validated htwf r' hal
        exact Or.inr (Or.inl ⟨recs, hcl, r', hr', e, hsafeY, hninY⟩)
      · exact absurd hcov hnc
    · exfalso
      obtain ⟨_, _, _, _, _, hrefs⟩ := localMemberGetCI_canonical_ogc hS hH hch hloc
      obtain ⟨c', i, hc', _, hget⟩ := hu
      have ec : c' = child := Option.some.inj (hc'.symm.trans hch)
      rw [ec, hrefs] at hget
      simp at hget
  | @owner x c hx hc hp ih =>
    rcases ih with ⟨B, hfb, -⟩ | ⟨recs, hcl, r, hr, hra, hsafeX, -⟩ |
        ⟨B, child, hch, hloc, recsB, hclB, rB, hrB, hrBa, hsafeB⟩
    · exfalso
      obtain ⟨crb, rs, hR, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
      have e : crb = c := Option.some.inj (hR.record.symm.trans hc)
      rw [← e] at hp
      exact proj_not_block hp ⟨rs, hR.muts⟩
    · have hrc : r.c = c := by
        have h1 := topRec_recordOf_og hH r
        rw [hra, hc] at h1
        exact (Option.some.inj h1).symm
      obtain ⟨r', hr', e, -⟩ := (hcl r hr).1 (hrc ▸ hp)
      rw [hra, hrc] at e
      obtain ⟨cb₀, hcb₀, hca⟩ := topRec_proj_member_og hS hH r (hrc ▸ hp)
      rw [hra, hrc] at hcb₀ hca
      have hblk : IsBlock cb₀ := by
        rcases hca with ⟨hBa, hsb⟩ | ⟨ms, _, _, hms, -, -⟩
        · rw [← hBa, hc] at hcb₀
          exact (standalone_not_proj (Option.some.inj hcb₀ ▸ hsb) hp).elim
        · exact ⟨ms, hms⟩
      have hnp : ¬ IsProj cb₀ := fun hpb => proj_not_block hpb hblk
      have hsafeOwn : Claim.SourceSafe E₀ (Ix.Cert.ownerOf x c) := by
        obtain ⟨-, hown⟩ := hsafeX c hc
        have hl := hown cb₀ hcb₀
        intro cb hcb
        have ecb : cb = cb₀ := Option.some.inj (hcb.symm.trans hcb₀)
        subst ecb
        refine ⟨hl, fun cb' hcb' => ?_⟩
        have hownB : Ix.Cert.ownerOf (Ix.Cert.ownerOf x c) cb = Ix.Cert.ownerOf x c := by
          unfold Ix.Cert.ownerOf
          cases hi : cb.info with
          | dPrj p => exact absurd (Or.inl ⟨p, hi⟩) hnp
          | iPrj p => exact absurd (Or.inr (Or.inl ⟨p, hi⟩)) hnp
          | cPrj p => exact absurd (Or.inr (Or.inr (Or.inl ⟨p, hi⟩))) hnp
          | rPrj p => exact absurd (Or.inr (Or.inr (Or.inr ⟨p, hi⟩))) hnp
          | _ => rfl
        rw [hownB, hcb₀] at hcb'
        rw [← Option.some.inj hcb']
        exact hl
      have hninOwn : ¬ InertAt t (Ix.Cert.ownerOf x c) := by
        rintro ⟨ro, hin, had⟩
        obtain ⟨a', raw, c', ax, had', hsz, hh, hblk', hde, hdeE, hinfo, -⟩ :=
          validate_role_inert_record_ogc (hrun.validated _ (groupOf_lt_80_ogc ro) ro (role_mem_groupRoles_ogc ro))
            (specKind_four_of_inert_ogc ro hin)
        have ea : a' = Ix.Cert.ownerOf x c := Option.some.inj (had'.symm.trans had)
        have hrec' : recordOf E₀ (Ix.Cert.ownerOf x c) = some c' := by
          rw [← ea, ← hblk']; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
        have ec' : c' = cb₀ := Option.some.inj (hrec'.symm.trans hcb₀)
        obtain ⟨ms, hms⟩ := hblk
        rw [ec', hms] at hinfo; cases hinfo
      exact Or.inr (Or.inl ⟨recs, hcl, r', hr', e, hsafeOwn, hninOwn⟩)
    · obtain ⟨cb, hcb, _, _, hownEq, _⟩ := localMemberGetCI_canonical_ogc hS hH hch hloc
      have ec : child = c := Option.some.inj (hch.symm.trans hc)
      subst ec
      rw [hownEq]
      have hninB : ¬ InertAt t B := by
        rintro ⟨ro, hin, had⟩
        obtain ⟨a', raw, c', ax, had', hsz, hh, hblk', hde, hdeE, hinfo, -⟩ :=
          validate_role_inert_record_ogc (hrun.validated _ (groupOf_lt_80_ogc ro) ro (role_mem_groupRoles_ogc ro))
            (specKind_four_of_inert_ogc ro hin)
        have ea : a' = B := Option.some.inj (had'.symm.trans had)
        have hrec' : recordOf E₀ B = some c' := by
          rw [← ea, ← hblk']; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
        have ec' : c' = cb := Option.some.inj (hrec'.symm.trans hcb)
        rcases localMemberGetCI_canonical_ogc hS hH hch hloc with ⟨cb', hcb', hca', _, _, _⟩
        have ecb' : cb' = cb := Option.some.inj (hcb'.symm.trans hcb)
        subst ecb'
        rcases hca' with ⟨hBa, hsb⟩ | ⟨ms, _, _, hms, -, -⟩
        · rw [← hBa, hch] at hcb
          exact standalone_not_proj (Option.some.inj hcb ▸ hsb) hp
        · rw [ec', hms] at hinfo; cases hinfo
      exact Or.inr (Or.inl ⟨recsB, hclB, rB, hrB, hrBa, hsafeB, hninB⟩)

/-- **Unconditional `OrdinaryPayloadFacts`** for any `OrdinaryBindingRun'`. -/
theorem ordinaryPayloadFacts_of_run {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs) :
    OrdinaryPayloadFacts calls bAddr t E₀ := by
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hax := ordinaryAxiomRolesDeclared_of_validated hH hrun.validated
  have hnoColl : ¬ HashConflict calls := by
    intro ⟨b₁, b₂, h1, h2, hne, hbl⟩
    exact hne (hS.hashed_inj h1 h2 hbl)
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have htwf : t.wf = true := by
    have hchk := ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
    unfold Ix.Kernel.RoleTable.wf; rw [hchk]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg6 hg a hpr
    obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
    rcases ordinaryPayReach_cases hrun htwf hg6 hg hw hpr with
      ⟨B, hfb, -⟩ | ⟨_, _, r, _, hra, -⟩ | ⟨B, child, hch, -⟩
    · obtain ⟨crb, _, hR, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
      exact ⟨crb, hR.record⟩
    · rw [← hra]; exact ⟨r.c, topRec_recordOf_og hH r⟩
    · exact ⟨child, hch⟩
  · intro g hg6 hg B c ms hpr hc hms i m hm
    obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
    rcases ordinaryPayReach_cases hrun htwf hg6 hg hw hpr with
      ⟨B₀, hfb, -⟩ | ⟨_, _, r, _, hra, -⟩ | ⟨B₀, child, hch, hloc, -⟩
    · obtain ⟨crb, rs, hR, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
      have ec : crb = c := Option.some.inj (hR.record.symm.trans hc)
      subst ec
      have ems : rs = ms := Ixon.ConstantInfo.muts.inj (hR.muts.symm.trans hms)
      subst ems
      refine ⟨hR.members i m hm, fun ind j hind _ => ?_⟩
      obtain ⟨r', hbad⟩ := hR.recs m (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm))
      rw [hind] at hbad; cases hbad
    · have hrec := topRec_recordOf_og hH r
      rw [hra] at hrec
      have ec : c = r.c := Option.some.inj (hc.symm.trans hrec)
      have hms' : r.c.info = .muts ms := by rw [← ec]; exact hms
      have := topRec_block_members_og hS hH r hms' hm
      rwa [hra] at this
    · exfalso
      obtain ⟨_, _, _, hproj, -⟩ := localMemberGetCI_canonical_ogc hS hH hch hloc
      have e : child = c := Option.some.inj (hch.symm.trans hc)
      rw [e] at hproj
      exact proj_not_block hproj ⟨ms, hms⟩
  · intro g hg6 hg a c hpr hc hp
    obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
    rcases ordinaryPayReach_cases hrun htwf hg6 hg hw hpr with
      ⟨B, hfb, -⟩ | ⟨_, _, r, _, hra, -⟩ | ⟨B, child, hch, hloc, -⟩
    · exfalso
      obtain ⟨crb, rs, hR, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
      have e : crb = c := Option.some.inj (hR.record.symm.trans hc)
      rw [← e] at hp
      exact proj_not_block hp ⟨rs, hR.muts⟩
    · have hrec := topRec_recordOf_og hH r
      rw [hra] at hrec
      have ec : c = r.c := Option.some.inj (hc.symm.trans hrec)
      have := topRec_proj_member_og hS hH r (ec ▸ hp)
      rwa [hra, ← ec] at this
    · obtain ⟨cb, hcb, hca, _, hownEq, _⟩ := localMemberGetCI_canonical_ogc hS hH hch hloc
      have e : child = c := Option.some.inj (hch.symm.trans hc)
      subst e
      rw [hownEq]
      exact ⟨cb, hcb, hca⟩
  · intro g hg6 hg a c hpr hc
    obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
    rcases ordinaryPayReach_cases hrun htwf hg6 hg hw hpr with
      ⟨B, hfb, -⟩ | ⟨_, _, r, _, hra, hsafe, -⟩ | ⟨B, child, hch, hloc, -⟩
    · obtain ⟨crb, _, hR, _, hlogR⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
      have e : crb = c := Option.some.inj (hR.record.symm.trans hc)
      exact e ▸ hlogR
    · exact (hsafe c hc).1
    · obtain ⟨_, _, _, hproj, -⟩ := localMemberGetCI_canonical_ogc hS hH hch hloc
      have e : child = c := Option.some.inj (hch.symm.trans hc)
      rw [← e]
      rcases hproj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [InLogic, h]
  · intro g hg6 hg a c hpr hnew hc
    obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
    rcases ordinaryPayReach_cases hrun htwf hg6 hg hw hpr with
      ⟨B, hfb, -⟩ | ⟨_, _, r, _, hra, hsafe, hnin⟩ | ⟨B, child, hch, hloc, -⟩
    · obtain ⟨crb, rs, hR, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
      have e : crb = c := Option.some.inj (hR.record.symm.trans hc)
      rw [← e]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;> rw [hR.muts] at h <;> cases h
    · have hrec := topRec_recordOf_og hH r
      rw [hra] at hrec
      have ec : c = r.c := Option.some.inj (hc.symm.trans hrec)
      rw [ec]
      rw [← hra] at hnin hnew
      exact topRec_not_axiomLike_new_ogc hS hH hrun.basisLoaded hrun.preludePinned hax hg6 r
        (ec ▸ (hsafe c hc).1) hnin hnew
    · obtain ⟨_, _, _, hproj, -⟩ := localMemberGetCI_canonical_ogc hS hH hch hloc
      have e : child = c := Option.some.inj (hch.symm.trans hc)
      rw [← e]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;>
        rcases hproj with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h] at h' <;> cases h'

/-! ### 3.2 Operation order (`opsOwn`), role-unit separation (`unitsLast`), and `UsedClosed R₁` -/

set_option maxRecDepth 100000 in
private theorem op_group_bounds_ogc {r : Ix.Kernel.Role} (hop : r ∈ RoleOps.opRoles) :
    7 ≤ Ix.SpecDigest.groupOf r ∧ Ix.SpecDigest.groupOf r ≤ 40 := by
  cases r <;> first | decide | exact absurd hop (by decide)

set_option maxRecDepth 100000 in
private theorem op_walksBound_ogc {r : Ix.Kernel.Role} (hop : r ∈ RoleOps.opRoles) :
    RoleVal.roleWalksBound r = true := by
  cases r <;> first | decide | exact absurd hop (by decide)

set_option maxRecDepth 100000 in
private theorem specKind_two_iff_op_ogc (r : Ix.Kernel.Role) :
    RoleVal.roleSpecKindNat r = 2 ↔ r ∈ RoleOps.opRoles := by
  cases r <;> decide

set_option maxRecDepth 100000 in
private theorem stdAxiom_group_lt_33_ogc (r : Ix.Kernel.Role) (h : r ∈ standardAxioms) :
    Ix.SpecDigest.groupOf r < 33 := by
  cases r <;> first | decide | exact absurd h (by decide)

private theorem valLimit_of_lt_33_ogc {g : Nat} (h : g < 33) :
    RoleVal.groupValLimit g = g := by
  unfold RoleVal.groupValLimit; simp [h]

private theorem valLimit_ge_41_ogc {g : Nat} (h : 41 ≤ g) :
    41 ≤ RoleVal.groupValLimit g := by
  unfold RoleVal.groupValLimit
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem claimInfo_defn_ogc {h : Heap F} {info : Ixon.ConstantInfo} {v : SV}
    (hrep : Claim.RepConstantInfo h info (Aiur.Value.construct "Ixon::ConstantInfo" "Defn" [v])) :
    ∃ d, info = .defn d := by
  cases info with
  | defn d => exact ⟨d, rfl⟩
  | _ => obtain ⟨_, hv, _⟩ := hrep; simp at hv

private theorem validate_role_op_is_defn_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {g : Nat} {r : Ix.Kernel.Role}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hv : RoleVal.ValidateRoleIn calls bAddr t g r) (hop : r ∈ RoleOps.opRoles) :
    ∃ (a : _root_.Address) (c : Ixon.Constant) (d : Ixon.Definition),
      t.addressOf? r = some a ∧ recordOf E₀ a = some c ∧ c.info = .defn d := by
  obtain ⟨h, h', x_rc, x_tbl, res, cs, hrc, htbl, ev, hsubV⟩ := hv
  have hk2 : RoleVal.roleSpecKindNat r = 2 := (specKind_two_iff_op_ogc r).mpr hop
  cases Obs.«KernelRoles::validate_role».obs ev with
  | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    rw [hk2] at hsk_f
    exact absurd (Aiur.Value.field.inj hsk_f) (by decide)
  | n2 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs236
      ev14 ev47 ld41 ev80 ev100 heq109 ev124 ev238 hc279 =>
    have hsub236 : ∀ cl ∈ cs236, cl ∈ calls := fun cl hm => hsubV cl (by rw [hc279]; simp [hm])
    obtain ⟨ext_ba, a, ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htbl.toTableRep ev14
    have ext_m111 : Heap.Extends m2 m111 :=
      ev47.heap_extends.trans (ev80.heap_extends.trans (ev100.heap_extends.trans ev124.heap_extends))
    match Obs.«KernelRoles::validate_op».obs ev238 with
    | .other (heq575 := hbad) .. => exact (zero_ne_one (Aiur.Value.field.inj hbad)).elim
    | .Defn (cs12 := csLd) (ev14 := rawLoad) (hc544 := hca) .. =>
      have hsubLd : ∀ cl ∈ csLd, cl ∈ calls := fun cl hm => hsub236 cl (by rw [hca]; simp [hm])
      obtain ⟨-, rawBytes, c, hsz, hh, hblk, hde, hdeE, hrep, -⟩ :=
        Claim.load_verified_constant_de (BaseSeams.addr_mono ext_m111 ha_m2) rawLoad
      obtain ⟨iv, _, _, _, _, hmk, hiv, -⟩ := hrep
      have hargs := (Aiur.Value.construct.inj hmk).2.2
      injection hargs with hiv_eq
      rw [← hiv_eq] at hiv
      obtain ⟨d, hinfo⟩ := claimInfo_defn_ogc hiv
      have hcE : recordOf E₀ a = some c := by
        rw [← hblk]; exact Claim.recordOf_hashed hS hH (Core.hashed_mono hsubLd hh) hsz hde hdeE
      exact ⟨a, c, d, had, hcE, hinfo⟩

private def OpEarlierOg (t : RoleTable) (g : Nat) (y : _root_.Address) : Prop :=
  ∀ ro : Ix.Kernel.Role, t.addressOf? ro = some y → ro ∈ RoleOps.opRoles →
    Ix.SpecDigest.groupOf ro < g

private theorem ordinaryStoredBelow_of_op_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {r : Ix.Kernel.Role} (hop : r ∈ RoleOps.opRoles)
    {a : _root_.Address} (had : t.addressOf? r = some a) {g : Nat}
    (hlt : Ix.SpecDigest.groupOf r < g) :
    OrdinaryStoredBelow calls bAddr t E₀ g a :=
  Or.inr ⟨Ix.SpecDigest.groupOf r, by have := (op_group_bounds_ogc hop).1; omega, hlt,
    Or.inl (Or.inl (OrdinaryGroupReach.root (role_mem_roleGroup_ogc r)
      (Or.inl (op_walksBound_ogc hop)) had))⟩

private theorem opEarlier_of_ordered_ogc {t : RoleTable} {g : Nat} (hg : g < 33)
    {y : _root_.Address} (h : Claim.OpOrderedAt t (some (RoleVal.groupValLimit g)) y) :
    OpEarlierOg t g y := by
  intro ro had hop
  have h' := h ro had ((specKind_two_iff_op_ogc ro).mpr hop) (RoleVal.groupValLimit g) rfl
    (by rw [valLimit_of_lt_33_ogc hg]; exact hg)
  rwa [valLimit_of_lt_33_ogc hg] at h'

private theorem opEarlier_of_late_ogc {t : RoleTable} {g : Nat} (hg : 41 ≤ g)
    {y : _root_.Address} : OpEarlierOg t g y := by
  intro ro _ hop
  have h1 := (op_group_bounds_ogc hop).2
  omega

private structure WalkStepsOrderedOg (t : RoleTable) (E₀ : Ixon.Env) (g : Nat) : Prop where
  refs : ∀ x y, OrdinaryGroupReach t E₀ g x → UsedRef E₀ x y →
    ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) y → OpEarlierOg t g y
  evidence : ∀ r ∈ roleGroup g, ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address))
    (thm y : _root_.Address), (r, arr) ∈ t.evidence.toList →
    Ix.Kernel.Evidence.proof thm ∈ arr.toList → UsedRef E₀ thm y → t.addressOf? r ≠ some y →
    ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) y → OpEarlierOg t g y

private theorem ordinaryGroupReach_orderedListed_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    {g : Nat} (_hg : g < 80)
    (hval : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r)
    {a : _root_.Address} (ha : OrdinaryGroupReach t E₀ g a) :
    ∃ recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
      Claim.TopRecsClosed recs ∧ Claim.TopRecsOrdered recs ∧ ∃ y ∈ recs, y.addr = a := by
  induction ha with
  | @root r a hr hwk had =>
    obtain ⟨a₁, recs, had₁, hcl, hord, hmem⟩ :=
      RoleVal.ValidateRoleIn.lim_walks_ordered (hval r hr) hwk
    have e : a₁ = a := Option.some.inj (had₁.symm.trans had)
    rw [e] at hmem
    obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
    exact ⟨recs, hcl, hord, y, hy, hya⟩
  | @axiomRef r a x hr hs had hu hns =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    obtain ⟨a₁, rawBytes, c, recs, had₁, hsz, hh, hblk, hde, hdeE, hcl, hord, hrefs⟩ :=
      RoleVal.ValidateRoleIn.axiom_refs_ordered (hval r hr) ((RoleVal.specKind_three_iff r).mpr hs)
    have e : a₁ = a := Option.some.inj (had₁.symm.trans had)
    have hrec : recordOf E₀ a = some c := by
      rw [← e, ← hblk]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
    obtain ⟨c', i, hc', hi, hx⟩ := hu
    have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
    rw [ec] at hi hx
    obtain ⟨hlt, hxe⟩ := Array.getElem?_eq_some_iff.mp hx
    have hlt' : i < c.refs.toList.length := by simpa using hlt
    have hxl : c.refs.toList[i]'hlt' = x := by simpa using hxe
    obtain ⟨-, hrest⟩ := hrefs i hlt' (by rw [Assembly.usedRefIdxs_eq]; exact hi)
    rw [hxl] at hrest
    rcases hrest with hin | hcov
    · obtain ⟨y, hy, hya⟩ := List.mem_map.mp hin
      exact ⟨recs, hcl, hord, y, hy, hya⟩
    · exact absurd hcov hnc
  | @ref a x ha hu hns ih =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    obtain ⟨recs, hcl, hord, y, hy, hya⟩ := ih
    obtain ⟨c, i, hc, hi, hx⟩ := hu
    have hrec := topRec_recordOf_og hH y
    rw [hya] at hrec
    have ec : c = y.c := Option.some.inj (hc.symm.trans hrec)
    rw [ec] at hi hx
    obtain ⟨-, hrest⟩ := (hcl y hy).2 i (by rw [Assembly.usedRefIdxs_eq]; exact hi) x hx
    rcases hrest with ⟨-, r', hr', e, -⟩ | hcov
    · exact ⟨recs, hcl, hord, r', hr', e⟩
    · exact absurd hcov hnc
  | @owner a c ha hc hp ih =>
    obtain ⟨recs, hcl, hord, y, hy, hya⟩ := ih
    have hrec := topRec_recordOf_og hH y
    rw [hya] at hrec
    have ec : c = y.c := Option.some.inj (hc.symm.trans hrec)
    rw [ec] at hp ⊢
    obtain ⟨r', hr', e, -⟩ := (hcl y hy).1 hp
    rw [hya] at e
    exact ⟨recs, hcl, hord, r', hr', e⟩
  | @evidenceRef r arr thm x hr hm hthm hu hne hns =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    have hv := hval r hr
    have hwf : t.wf = true := by obtain ⟨_, _, _, _, _, _, _, htbl, _, _⟩ := hv; exact htbl.1
    rcases evidence_specKind_ogc (RoleVal.evidence_roleHasEquations_of_wf hwf hm) with h2 | h5
    · obtain ⟨a₀, had, -⟩ := validateRole_walks_ogc hv
      obtain ⟨rawBytes, c, hsz, hh, hbl, hde, hwk⟩ :=
        RoleVal.ValidateRoleIn.op_certificate_walks_ordered hv h2 had hm hthm
      have hrec : recordOf E₀ thm = some c := by
        rw [← hbl]; exact Claim.recordOf_hashed hS hH hh hsz (Ingress.deConstant_of_deConstantExact hde) hde
      obtain ⟨c', i, hc', hi, hx⟩ := hu
      have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
      rw [ec] at hi hx
      obtain ⟨hlt, hxe⟩ := Array.getElem?_eq_some_iff.mp hx
      have hlt' : i < c.refs.toList.length := by simpa using hlt
      have hxl : c.refs.toList[i]'hlt' = x := by simpa using hxe
      have hne' : c.refs.toList[i]'hlt' ≠ a₀ := by rw [hxl]; intro e; exact hne (by rw [e]; exact had)
      obtain ⟨-, hrest⟩ := hwk i hlt' (by rw [Assembly.usedRefIdxs_eq]; exact hi) hne'
      rw [hxl] at hrest
      rcases hrest with hcov | ⟨recs, hcl, hord, hmem⟩
      · exact absurd hcov hnc
      · obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
        exact ⟨recs, hcl, hord, y, hy, hya⟩
    · obtain ⟨recs, hcl, hord, hmem⟩ :=
        RoleVal.ValidateRoleIn.eqns_evidence_walks_ordered hv h5 hm hthm
      obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
      obtain ⟨c, i, hc, hi, hx⟩ := hu
      have hrec := topRec_recordOf_og hH y
      rw [hya] at hrec
      have ec : c = y.c := Option.some.inj (hc.symm.trans hrec)
      rw [ec] at hi hx
      obtain ⟨-, hrest⟩ := (hcl y hy).2 i (by rw [Assembly.usedRefIdxs_eq]; exact hi) x hx
      rcases hrest with ⟨-, r', hr', e, -⟩ | hcov
      · exact ⟨recs, hcl, hord, r', hr', e⟩
      · exact absurd hcov hnc
  | @eqnsProof r arr thm hr h5 hm hthm =>
    obtain ⟨recs, hcl, hord, hmem⟩ :=
      RoleVal.ValidateRoleIn.eqns_evidence_walks_ordered (hval r hr) h5 hm hthm
    obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
    exact ⟨recs, hcl, hord, y, hy, hya⟩
  | @eqnsAnchor r ar a hr h5 har had =>
    obtain ⟨a₁, recs, had₁, hcl, hord, hmem⟩ :=
      RoleVal.ValidateRoleIn.eqns_anchors_walks_ordered (hval r hr) h5 har
    have e : a₁ = a := Option.some.inj (had₁.symm.trans had)
    rw [e] at hmem
    obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
    exact ⟨recs, hcl, hord, y, hy, hya⟩

private theorem walkStepsOrdered_nonWf_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    {g : Nat} (hg : g < 80)
    (hval : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r)
    (hreg : g < 33 ∨ 41 ≤ g) : WalkStepsOrderedOg t E₀ g := by
  rcases hreg with hg33 | hg41
  swap
  · exact ⟨fun _ _ _ _ _ => opEarlier_of_late_ogc hg41,
      fun _ _ _ _ _ _ _ _ _ _ => opEarlier_of_late_ogc hg41⟩
  refine ⟨fun x y hx hu hnc => ?_, fun r hr arr thm y hm hthm hu hne hnc => ?_⟩
  · obtain ⟨recs, -, hord, z, hz, hza⟩ := ordinaryGroupReach_orderedListed_ogc hS hH hg hval hx
    obtain ⟨c, i, hc, hi, hy⟩ := hu
    have hrec := topRec_recordOf_og hH z
    rw [hza] at hrec
    have ec : c = z.c := Option.some.inj (hc.symm.trans hrec)
    rw [ec] at hi hy
    rcases hord z hz i (by rw [Assembly.usedRefIdxs_eq]; exact hi) y hy with h | h
    · exact opEarlier_of_ordered_ogc hg33 h
    · exact absurd h hnc
  · have hv := hval r hr
    have hwf : t.wf = true := by obtain ⟨_, _, _, _, _, _, _, htbl, _, _⟩ := hv; exact htbl.1
    rcases evidence_specKind_ogc (RoleVal.evidence_roleHasEquations_of_wf hwf hm) with h2 | h5
    · obtain ⟨a₀, had, -⟩ := validateRole_walks_ogc hv
      obtain ⟨rawBytes, c, hsz, hh, hbl, hde, hwk⟩ :=
        RoleVal.ValidateRoleIn.op_certificate_walks_ordered hv h2 had hm hthm
      have hrec : recordOf E₀ thm = some c := by
        rw [← hbl]; exact Claim.recordOf_hashed hS hH hh hsz (Ingress.deConstant_of_deConstantExact hde) hde
      obtain ⟨c', i, hc', hi, hx⟩ := hu
      have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
      rw [ec] at hi hx
      obtain ⟨hlt, hxe⟩ := Array.getElem?_eq_some_iff.mp hx
      have hlt' : i < c.refs.toList.length := by simpa using hlt
      have hxl : c.refs.toList[i]'hlt' = y := by simpa using hxe
      have hne' : c.refs.toList[i]'hlt' ≠ a₀ := by rw [hxl]; intro e; exact hne (by rw [e]; exact had)
      obtain ⟨hor, -⟩ := hwk i hlt' (by rw [Assembly.usedRefIdxs_eq]; exact hi) hne'
      rw [hxl] at hor
      exact opEarlier_of_ordered_ogc hg33 hor
    · obtain ⟨recs, -, hord, hmem⟩ :=
        RoleVal.ValidateRoleIn.eqns_evidence_walks_ordered hv h5 hm hthm
      obtain ⟨z, hz, hza⟩ := List.mem_map.mp hmem
      obtain ⟨c, i, hc, hi, hy⟩ := hu
      have hrec := topRec_recordOf_og hH z
      rw [hza] at hrec
      have ec : c = z.c := Option.some.inj (hc.symm.trans hrec)
      rw [ec] at hi hy
      rcases hord z hz i (by rw [Assembly.usedRefIdxs_eq]; exact hi) y hy with h | h
      · exact opEarlier_of_ordered_ogc hg33 h
      · exact absurd h hnc

private theorem axiomSteps_ordered_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    {g : Nat} (hg : g < 80)
    (hval : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r) :
    ∀ r ∈ roleGroup g, r ∈ standardAxioms → ∀ a, t.addressOf? r = some a → ∀ y,
      UsedRef E₀ a y → ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) y →
      OpEarlierOg t g y := by
  intro r hr hs a had y hu hnc
  have hg33 : g < 33 := by
    rw [← groupOf_of_mem_roleGroup_ogc g hg r hr]
    exact stdAxiom_group_lt_33_ogc r hs
  obtain ⟨a₁, rawBytes, c, recs, had₁, hsz, hh, hblk, hde, hdeE, -, -, hrefs⟩ :=
    RoleVal.ValidateRoleIn.axiom_refs_ordered (hval r hr) ((RoleVal.specKind_three_iff r).mpr hs)
  have e : a = a₁ := Option.some.inj (had.symm.trans had₁)
  have hrec : recordOf E₀ a = some c := by
    rw [e, ← hblk]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
  obtain ⟨c', i, hc', hi, hx⟩ := hu
  have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
  rw [ec] at hi hx
  obtain ⟨hlt, hxe⟩ := Array.getElem?_eq_some_iff.mp hx
  have hlt' : i < c.refs.toList.length := by simpa using hlt
  have hxl : c.refs.toList[i]'hlt' = y := by simpa using hxe
  obtain ⟨hor, -⟩ := hrefs i hlt' (by rw [Assembly.usedRefIdxs_eq]; exact hi)
  rw [hxl] at hor
  rcases hor with h | h
  · exact opEarlier_of_ordered_ogc hg33 h
  · exact absurd h hnc

private theorem ordinaryGroupReach_root_or_earlier_ogc {t : RoleTable} {E₀ : Ixon.Env} {g : Nat}
    (hsteps : WalkStepsOrderedOg t E₀ g)
    (haxSteps : ∀ r ∈ roleGroup g, r ∈ standardAxioms → ∀ a, t.addressOf? r = some a → ∀ y,
      UsedRef E₀ a y → ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) y →
      OpEarlierOg t g y)
    {a : _root_.Address} (ha : OrdinaryGroupReach t E₀ g a) :
    (∃ r ∈ roleGroup g, t.addressOf? r = some a) ∨
    OpEarlierOg t g a ∨
    (∃ x c, OrdinaryGroupReach t E₀ g x ∧ recordOf E₀ x = some c ∧ IsProj c ∧
      Ix.Cert.ownerOf x c = a) ∨
    (∃ r ∈ roleGroup g, RoleVal.roleSpecKindNat r = 5 ∧
      ∃ arr, (r, arr) ∈ t.evidence.toList ∧ Ix.Kernel.Evidence.proof a ∈ arr.toList) ∨
    (∃ r ∈ roleGroup g, RoleVal.roleSpecKindNat r = 5 ∧
      ∃ ar ∈ RoleVal.eqnsAnchorsOf r, t.addressOf? ar = some a) := by
  cases ha with
  | root hr _ had => exact Or.inl ⟨_, hr, had⟩
  | axiomRef hr hs had hu hns =>
    exact Or.inr (Or.inl (haxSteps _ hr hs _ had _ hu (OrdinaryAlreadyStoredRole.not_covered hns)))
  | ref ha' hu hns =>
    exact Or.inr (Or.inl (hsteps.refs _ _ ha' hu (OrdinaryAlreadyStoredRole.not_covered hns)))
  | owner ha' hc hp => exact Or.inr (Or.inr (Or.inl ⟨_, _, ha', hc, hp, rfl⟩))
  | evidenceRef hr hm hthm hu hne hns =>
    exact Or.inr (Or.inl (hsteps.evidence _ hr _ _ _ hm hthm hu hne
      (OrdinaryAlreadyStoredRole.not_covered hns)))
  | eqnsProof hr h5 hm hthm => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hr, h5, _, hm, hthm⟩)))
  | eqnsAnchor hr h5 har had => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hr, h5, _, har, had⟩)))

private theorem ordinaryPayReach_opEarlier_lt33_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    {g : Nat} (hg6 : 6 ≤ g) (hg33 : g < 33)
    {a : _root_.Address} (hpr : OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g a) :
    OpEarlierOg t g a := by
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hnoColl : ¬ HashConflict calls := fun ⟨b₁, b₂, h1, h2, hne, hbl⟩ => hne (hS.hashed_inj h1 h2 hbl)
  have hvalG : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r := by
    rw [roleGroup_eq_groupRoles_ogc g (by omega)]; exact hrun.validated g (by omega)
  have hnonOpBlock : ∀ x c, recordOf E₀ x = some c → IsBlock c → OpEarlierOg t g x := by
    intro x c hc ⟨ms, hms⟩ ro had hop
    exfalso
    obtain ⟨a', c', d', had', hc', hd'⟩ :=
      validate_role_op_is_defn_ogc hS hH (hrun.validated _ (groupOf_lt_80_ogc ro) ro (role_mem_groupRoles_ogc ro)) hop
    have ea : a' = x := Option.some.inj (had'.symm.trans had)
    rw [ea, hc] at hc'
    have ec : c' = c := Option.some.inj hc'.symm
    rw [ec, hms] at hd'; cases hd'
  have hnonOpProj : ∀ x c, recordOf E₀ x = some c → IsProj c → OpEarlierOg t g x := by
    intro x c hc hp ro had hop
    exfalso
    obtain ⟨a', c', d', had', hc', hd'⟩ :=
      validate_role_op_is_defn_ogc hS hH (hrun.validated _ (groupOf_lt_80_ogc ro) ro (role_mem_groupRoles_ogc ro)) hop
    have ea : a' = x := Option.some.inj (had'.symm.trans had)
    rw [ea, hc] at hc'
    have ec : c' = c := Option.some.inj hc'.symm
    rw [← ec] at hp
    exact standalone_not_proj (Or.inl ⟨d', hd'⟩) hp
  suffices hinv :
      (∃ B, ordinaryFamOf calls bAddr t g B = some a ∧
        ∃ recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
          Claim.TopRecsClosed recs ∧ Claim.TopRecsOrdered recs ∧ ∃ rB ∈ recs, rB.addr = B) ∨
      (∃ B c, recordOf E₀ a = some c ∧ IsProj c ∧ Ix.Cert.ownerOf a c = B ∧ c.refs = #[] ∧
        ∃ recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
          Claim.TopRecsClosed recs ∧ Claim.TopRecsOrdered recs ∧ ∃ rB ∈ recs, rB.addr = B) ∨
      (OpEarlierOg t g a ∧
        ∃ recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
          Claim.TopRecsClosed recs ∧ Claim.TopRecsOrdered recs ∧ ∃ y ∈ recs, y.addr = a) by
    rcases hinv with ⟨B, hfb, -⟩ | ⟨_, c, hc, hp, -⟩ | ⟨hop, -⟩
    · obtain ⟨crb, _, hR, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
      exact hnonOpBlock a crb hR.record ⟨_, hR.muts⟩
    · exact hnonOpProj a c hc hp
    · exact hop
  induction hpr with
  | @payload B rb hB hpay =>
    exact Or.inl ⟨B, hpay, ordinaryGroupReach_orderedListed_ogc hS hH (by omega) hvalG hB⟩
  | @payloadOf B rb hB hpay ih =>
    rcases ih with ⟨B₀, hfb₀, -⟩ | ⟨_, c, hc, hp, -⟩ | ⟨_, recs, hcl, hord, rB, hrB, hrBa⟩
    · exfalso
      obtain ⟨crb₀, rs₀, hR₀, _, _⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb₀
      have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hpay
      obtain ⟨cb, ms, ind₀, _, _, _, _, _, hcbE, hmsB, hm0, -⟩ :=
        checkFamilyCallAt_ind0_motiveCarrier0 hS hH hrun.bounded hcf
      have ec : crb₀ = cb := Option.some.inj (hR₀.record.symm.trans hcbE)
      have ems : rs₀ = ms := Ixon.ConstantInfo.muts.inj ((ec ▸ hR₀.muts).symm.trans hmsB)
      obtain ⟨r₀, hbad⟩ := hR₀.recs (.indc ind₀) (ems ▸ Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm0))
      cases hbad
    · exfalso
      have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hpay
      obtain ⟨cb, ms, _, _, _, _, _, _, hcbE, hmsB, -⟩ :=
        checkFamilyCallAt_ind0_motiveCarrier0 hS hH hrun.bounded hcf
      exact proj_not_block (Option.some.inj (hc.symm.trans hcbE) ▸ hp) ⟨ms, hmsB⟩
    · exact Or.inl ⟨B, hpay, recs, hcl, hord, rB, hrB, hrBa⟩
  | @ref x y hx hu hns ih =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    rcases ih with ⟨B, hfb, recsB, hclB, hordB, rB, hrB, hrBa⟩ | ⟨_, c, hc, _, _, hrefs0, -⟩ |
        ⟨_, recs, hcl, hord, z, hz, hza⟩
    · have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hfb
      obtain ⟨_, ⟨child, hchild, hlocM⟩ | ⟨_, hordY, recsY, hclY, hordRecsY, ⟨w, hw, hwa⟩, -⟩⟩ :=
        check_family_refs_full_ogc hS hH hcf hu hnc
      · obtain ⟨_, _, _, hproj, hownY, hr0⟩ := localMemberGetCI_canonical_ogc hS hH hchild hlocM
        exact Or.inr (Or.inl ⟨B, child, hchild, hproj, hownY, hr0, recsB, hclB, hordB, rB, hrB, hrBa⟩)
      · exact Or.inr (Or.inr ⟨opEarlier_of_ordered_ogc hg33 hordY, recsY, hclY, hordRecsY, w, hw, hwa⟩)
    · exfalso
      obtain ⟨c', i, hc', _, hget⟩ := hu
      have ec : c' = c := Option.some.inj (hc'.symm.trans hc)
      rw [ec, hrefs0] at hget; simp at hget
    · obtain ⟨c, i, hc, hi, hget⟩ := hu
      have hrec := topRec_recordOf_og hH z
      rw [hza] at hrec
      have ec : c = z.c := Option.some.inj (hc.symm.trans hrec)
      rw [ec] at hi hget
      have hordY : OpEarlierOg t g y := by
        rcases hord z hz i (by rw [Assembly.usedRefIdxs_eq]; exact hi) y hget with h | h
        · exact opEarlier_of_ordered_ogc hg33 h
        · exact absurd h hnc
      obtain ⟨-, hrest⟩ := (hcl z hz).2 i (by rw [Assembly.usedRefIdxs_eq]; exact hi) y hget
      rcases hrest with ⟨-, r', hr', e, -⟩ | hcov
      · exact Or.inr (Or.inr ⟨hordY, recs, hcl, hord, r', hr', e⟩)
      · exact absurd hcov hnc
  | @owner x c hx hc hp ih =>
    have hblkOwn : ∃ cb, recordOf E₀ (Ix.Cert.ownerOf x c) = some cb ∧ IsBlock cb := by
      obtain ⟨cb, hcb, hca⟩ := (ordinaryPayloadFacts_of_run hrun).projMember g hg6 (by omega) x c hx hc hp
      refine ⟨cb, hcb, ?_⟩
      rcases hca with ⟨hBa, hst⟩ | ⟨ms, _, _, hms, -, -⟩
      · rw [← hBa, hc] at hcb; exact (standalone_not_proj (Option.some.inj hcb ▸ hst) hp).elim
      · exact ⟨ms, hms⟩
    obtain ⟨cb, hcb, hblk⟩ := hblkOwn
    rcases ih with ⟨B, hfb, -⟩ | ⟨B, c', hc', _, hownEq, _, recsB, hclB, hordB, rB, hrB, hrBa⟩ |
        ⟨_, recs, hcl, hord, z, hz, hza⟩
    · exfalso
      obtain ⟨crb, _, hR, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
      exact proj_not_block (Option.some.inj (hc.symm.trans hR.record) ▸ hp) ⟨_, hR.muts⟩
    · have ec : c' = c := Option.some.inj (hc'.symm.trans hc)
      subst ec
      rw [hownEq] at hcb ⊢
      exact Or.inr (Or.inr ⟨hnonOpBlock B cb hcb hblk, recsB, hclB, hordB, rB, hrB, hrBa⟩)
    · have hrec := topRec_recordOf_og hH z
      rw [hza] at hrec
      have ec : c = z.c := Option.some.inj (hc.symm.trans hrec)
      obtain ⟨r', hr', e, -⟩ := (hcl z hz).1 (ec ▸ hp)
      rw [hza, ← ec] at e
      exact Or.inr (Or.inr ⟨hnonOpBlock _ cb hcb hblk, recs, hcl, hord, r', hr', e⟩)

/-! #### 3.2b Well-founded block (`33 ≤ g ≤ 40`) operation-order scan, `opsOwn`, `unitsLast`, and `UsedClosed R₁` -/

private theorem role_idx_lt_bound_ogc (ro : Ix.Kernel.Role) : ro.idx < 72057594037927936 := by
  cases ro <;> decide

private theorem wf_group_role_op_ogc (ro : Ix.Kernel.Role) :
    33 ≤ Ix.SpecDigest.groupOf ro → Ix.SpecDigest.groupOf ro ≤ 40 →
    RoleVal.roleSpecKindNat ro = 2 ∧
    Core.RolesAux.evalLitTable (Core.RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body)
      (Core.roleNum ro) = some 1 := by
  cases ro <;> decide +kernel

private theorem specKind_four_inert_ogc (ro : Ix.Kernel.Role) :
    RoleVal.roleSpecKindNat ro = 4 → ro.inert = true := by
  cases ro <;> decide

private theorem roleSpecKind_cast_inj_ogc {ro : Ix.Kernel.Role} {k : Nat} (hk : k < 10)
    (h : ((RoleVal.roleSpecKindNat ro : Nat) : F) = (k : F)) :
    RoleVal.roleSpecKindNat ro = k := by
  have hlt : RoleVal.roleSpecKindNat ro < 10 := by cases ro <;> decide
  have hv := congrArg ZMod.val h
  rw [Core.RolesAux.val_natCast (by omega), Core.RolesAux.val_natCast (by omega)] at hv
  exact hv

private theorem anchorWalkedF_cases_ogc (ro : Ix.Kernel.Role) :
    RoleVal.anchorWalkedF ro = 0 ∨ RoleVal.anchorWalkedF ro = 1 := by
  cases ro <;> decide

private def NotOpOg (t : RoleTable) (x : _root_.Address) : Prop :=
  ∀ ro : Ix.Kernel.Role, t.addressOf? ro = some x → RoleVal.roleSpecKindNat ro ≠ 2

private def ScanSeamExtOg (x_tbl x_lim x_needs : SV) (h₀ : Heap F)
    (t : RoleTable) (Ok : _root_.Address → Prop) : Prop :=
  ∀ (a : _root_.Address) (x_a r : SV) (h h' : Heap F) (calls : List (Call F)),
    Heap.Extends h₀ h → BaseSeams.addr h x_a a →
    ObsFn Obs.W "KernelRoles::op_order_scan" [x_tbl, x_lim, x_needs, x_a] h r h' calls →
    Ok a ∨ (NotOpOg t a ∧ ∃ (r' : SV) (h₁ h₂ : Heap F) (cs : List (Call F)),
      Heap.Extends h h₁ ∧
      ObsFn Obs.W "KernelRoles::op_order_scan_refs" [x_tbl, x_lim, x_needs, x_a] h₁ r' h₂ cs ∧
      (∀ cl ∈ cs, cl ∈ calls) ∧ cs.length < calls.length)

private theorem sub_one_roleNum_scan_ogc {ro : Ix.Kernel.Role} {v : SV}
    (op : evalBinOp .sub (.field (Core.roleNum ro + 1)) (.field 1) = .ok v) :
    v = .field (Core.roleNum ro) := by
  simp only [evalBinOp, add_sub_cancel_right, Except.ok.injEq] at op
  exact op.symm

private theorem mul_one_of_bool_fields_ogc {a b : F}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hmul : evalBinOp .mul (.field a : SV) (.field b : SV) = .ok (.field 1 : SV)) :
    a = 1 ∧ b = 1 := by
  simp only [evalBinOp, Except.ok.injEq, Aiur.Value.field.injEq] at hmul
  rcases ha with rfl | rfl
  · simp at hmul
  · rcases hb with rfl | rfl
    · simp at hmul
    · exact ⟨rfl, rfl⟩

private theorem op_order_scan_step_ext_ogc (t : RoleTable) (bAddr : _root_.Address)
    (n : Nat) (needs : List Ix.Kernel.Role) (x_tbl x_needs : SV) (h₀ : Heap F)
    (hn : n < 4294967296) (htbl : Claim.TableFullRep t bAddr h₀ x_tbl)
    (hneeds : RepList Obs.Names.«Lists::Node<Field>» Claim.RepBoundedIdx h₀
      (needs.map (·.idx)) x_needs) :
    ScanSeamExtOg x_tbl (.field (n : F)) x_needs h₀ t (RoleVal.ScanStopsAt t n needs) := by
  intro a x_a r h h' calls hext ha ev
  have htbl_h := htbl.mono hext
  have hwf : t.wf = true := htbl_h.1
  have hnv : ZMod.val (n : F) = n := Core.RolesAux.val_natCast (Nat.lt_trans hn (by decide))
  match Obs.«KernelRoles::op_order_scan».obs ev with
  | .n0 (cs68 := cs68) (ev36 := ev36) (ev14 := ev14) (ev70 := ev70) (hc103 := hc) .. =>
    obtain ⟨rfl, rfl, hlk⟩ := Claim.addr_index_lookup htbl_h ha ev36 ev14
    rcases hlk with ⟨-, hnone⟩ | ⟨ro, hbad, -⟩
    · refine Or.inr ⟨fun ro had => (hnone ro had).elim, r, _, h', cs68, Heap.Extends.refl _,
        ev70, fun cl hm => by rw [hc]; simp [hm], ?_⟩
      rw [hc]; simp only [List.length_cons, List.length_append]; omega
    · exact (Core.RolesAux.roleNum_add_one_ne_zero ro (Aiur.Value.field.inj hbad).symm).elim
  | .other_n2 (ev36 := ev36) (ev14 := ev14) (hne104 := hne) (op123 := op123)
      (ev152 := ev152) (ev138 := ev138) (ev182 := ev182) (sg247 := sg) (heq274 := heq1) .. =>
    obtain ⟨rfl, rfl, hlk⟩ := Claim.addr_index_lookup htbl_h ha ev36 ev14
    rcases hlk with ⟨rfl, -⟩ | ⟨ro, rfl, hof⟩
    · exact (hne rfl).elim
    · rw [sub_one_roleNum_scan_ogc op123] at ev152 ev182 sg
      obtain ⟨rfl, rfl⟩ := Core.RolesAux.role_group_spec ev152
      obtain ⟨-, -, hlt_iff, -, rfl⟩ := Lib.less_than_fields_field ev138
      obtain ⟨hsk, rfl⟩ := RoleVal.role_spec_kind_spec ev182
      have hk2 : RoleVal.roleSpecKindNat ro = 2 := roleSpecKind_cast_inj_ogc (by decide)
        (Aiur.Value.field.inj hsk.symm)
      left
      refine ⟨ro, hof, Or.inl ⟨hk2, ?_⟩⟩
      cases sg with
      | n1 hv1 _ _ _ =>
        left
        have h1 := hlt_iff.mp hv1
        rw [Core.RolesAux.val_groupOf, hnv] at h1; exact h1
      | other cs219 _ ev221 _ =>
        right
        have hneeds_h := repList_heapMono₂ _ Claim.repBoundedIdx_heapMono₂ hext hneeds
        have ev221' : ObsFn Obs.W "KernelClaim::g_list_has"
            [x_needs, .field ((ro.idx : Nat) : F)] _ _ _ cs219 := ev221
        obtain ⟨-, hhas⟩ := Claim.g_list_has_spec (needs.map (·.idx)) (role_idx_lt_bound_ogc ro)
          hneeds_h ev221'
        obtain ⟨ro', hmem', hidx⟩ := List.mem_map.mp (hhas.mp heq1)
        rw [← Ix.Kernel.Role.idx_inj hidx]; exact hmem'
  | .other_n1_n1 (ev36 := ev36) (ev14 := ev14) (hne104 := hne) (op123 := op123)
      (ev152 := ev152) (ev138 := ev138) (ev182 := ev182) (ev_trfxbwiw := evAw)
      (op_uwfjvvdv := opMul) .. =>
    obtain ⟨rfl, rfl, hlk⟩ := Claim.addr_index_lookup htbl_h ha ev36 ev14
    rcases hlk with ⟨rfl, -⟩ | ⟨ro, rfl, hof⟩
    · exact (hne rfl).elim
    · rw [sub_one_roleNum_scan_ogc op123] at ev152 ev182 evAw
      obtain ⟨rfl, rfl⟩ := Core.RolesAux.role_group_spec ev152
      obtain ⟨-, -, hlt_iff, h01, rfl⟩ := Lib.less_than_fields_field ev138
      obtain ⟨hsk, rfl⟩ := RoleVal.role_spec_kind_spec ev182
      obtain ⟨rfl, rfl⟩ := RoleVal.anchor_walked_full evAw
      have hk1 : RoleVal.roleSpecKindNat ro = 1 := roleSpecKind_cast_inj_ogc (by decide)
        (Aiur.Value.field.inj hsk.symm)
      rcases h01 with rfl | rfl
      · obtain ⟨hbad, -⟩ := mul_one_of_bool_fields_ogc (Or.inl rfl) (anchorWalkedF_cases_ogc ro) opMul
        exact (zero_ne_one hbad).elim
      · obtain ⟨-, haw1⟩ := mul_one_of_bool_fields_ogc (Or.inr rfl) (anchorWalkedF_cases_ogc ro) opMul
        have hlt : Ix.SpecDigest.groupOf ro < n := by
          have h1 := hlt_iff.mp rfl
          rw [Core.RolesAux.val_groupOf, hnv] at h1; exact h1
        have haw : RoleVal.anchorWalked ro = true := by
          unfold RoleVal.anchorWalked; rw [haw1]; decide
        left
        refine ⟨ro, hof, Or.inr ⟨by omega, hlt, fun ⟨_, hf⟩ => by rw [haw] at hf; cases hf⟩⟩
  | .other_n1_other (cs_inseifvo := cs_rec) (ev36 := ev36) (ev14 := ev14) (hne104 := hne)
      (op123 := op123) (ev152 := ev152) (ev138 := ev138) (ev182 := ev182)
      (ev_trfxbwiw := evAw) (ev_oksdtpbz := evr) (hc_cpeakbbh := hc) .. =>
    obtain ⟨rfl, rfl, hlk⟩ := Claim.addr_index_lookup htbl_h ha ev36 ev14
    rcases hlk with ⟨rfl, -⟩ | ⟨ro, rfl, hof⟩
    · exact (hne rfl).elim
    · rw [sub_one_roleNum_scan_ogc op123] at ev152 ev182 evAw
      obtain ⟨rfl, rfl⟩ := Core.RolesAux.role_group_spec ev152
      obtain ⟨-, -, -, -, rfl⟩ := Lib.less_than_fields_field ev138
      obtain ⟨hsk, rfl⟩ := RoleVal.role_spec_kind_spec ev182
      obtain ⟨-, rfl⟩ := RoleVal.anchor_walked_full evAw
      have hk1 : RoleVal.roleSpecKindNat ro = 1 := roleSpecKind_cast_inj_ogc (by decide)
        (Aiur.Value.field.inj hsk.symm)
      refine Or.inr ⟨fun ro' had' h2 => ?_, r, _, h', cs_rec, Heap.Extends.refl _, evr,
        fun cl hm => by rw [hc]; simp [hm], ?_⟩
      · have e : ro' = ro := addressOf_role_inj_ogc hwf had' hof
        rw [e, hk1] at h2; cases h2
      · rw [hc]; simp only [List.length_cons, List.length_append]; omega
  | .other_other_n1 (ev36 := ev36) (ev14 := ev14) (hne104 := hne) (op123 := op123)
      (ev152 := ev152) (ev138 := ev138) (ev182 := ev182) (hne280 := hne2)
      (hne_arcdkpuy := hne1) .. =>
    obtain ⟨rfl, rfl, hlk⟩ := Claim.addr_index_lookup htbl_h ha ev36 ev14
    rcases hlk with ⟨rfl, -⟩ | ⟨ro, rfl, hof⟩
    · exact (hne rfl).elim
    · rw [sub_one_roleNum_scan_ogc op123] at ev152 ev182
      obtain ⟨rfl, rfl⟩ := Core.RolesAux.role_group_spec ev152
      obtain ⟨-, -, hlt_iff, -, rfl⟩ := Lib.less_than_fields_field ev138
      obtain ⟨hsk, rfl⟩ := RoleVal.role_spec_kind_spec ev182
      have hlt : Ix.SpecDigest.groupOf ro < n := by
        have h1 := hlt_iff.mp rfl
        rw [Core.RolesAux.val_groupOf, hnv] at h1; exact h1
      have hnk2 : RoleVal.roleSpecKindNat ro ≠ 2 := fun h2 => hne2 (by rw [hsk, h2]; rfl)
      have hnk1 : RoleVal.roleSpecKindNat ro ≠ 1 := fun h1 => hne1 (by rw [hsk, h1]; rfl)
      left
      exact ⟨ro, hof, Or.inr ⟨hnk2, hlt, fun ⟨h1, _⟩ => hnk1 h1⟩⟩
  | .other_other_other (cs310 := cs_rec) (ev36 := ev36) (ev14 := ev14) (hne104 := hne)
      (op123 := op123) (ev152 := ev152) (ev138 := ev138) (ev182 := ev182) (hne280 := hne2)
      (ev312 := evr) (hc345 := hc) .. =>
    obtain ⟨rfl, rfl, hlk⟩ := Claim.addr_index_lookup htbl_h ha ev36 ev14
    rcases hlk with ⟨rfl, -⟩ | ⟨ro, rfl, hof⟩
    · exact (hne rfl).elim
    · rw [sub_one_roleNum_scan_ogc op123] at ev152 ev182
      obtain ⟨rfl, rfl⟩ := Core.RolesAux.role_group_spec ev152
      obtain ⟨-, -, -, -, rfl⟩ := Lib.less_than_fields_field ev138
      obtain ⟨hsk, rfl⟩ := RoleVal.role_spec_kind_spec ev182
      have hnk2 : RoleVal.roleSpecKindNat ro ≠ 2 := fun h2 => hne2 (by rw [hsk, h2]; rfl)
      refine Or.inr ⟨fun ro' had' h2 => ?_, r, _, h', cs_rec, Heap.Extends.refl _, evr,
        fun cl hm => by rw [hc]; simp [hm], ?_⟩
      · have e : ro' = ro := addressOf_role_inj_ogc hwf had' hof
        exact hnk2 (e ▸ h2)
      · rw [hc]; simp only [List.length_cons, List.length_append]; omega

/-- Observed `KernelModeled::block_is_modeled = 0` on `x` inside `calls`. -/
private def BlockUnmodeledObsOg (calls : List (Call F)) (x : _root_.Address) : Prop :=
  ∃ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : ByteAddr),
    ObsFn Obs.W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs ∧
    (∀ cl ∈ cs, cl ∈ calls) ∧ Bytes.RepAddressRef addrTy h b bp ∧ ixAddr b = x

private theorem blockUnmodeledObs_mono_ogc {cs₁ cs₂ : List (Call F)} {x : _root_.Address}
    (hsub : ∀ cl ∈ cs₁, cl ∈ cs₂) (h : BlockUnmodeledObsOg cs₁ x) : BlockUnmodeledObsOg cs₂ x := by
  obtain ⟨bp, h0, h1, cs, b, ev, hcs, hb, hix⟩ := h
  exact ⟨bp, h0, h1, cs, b, ev, fun cl hm => hsub cl (hcs cl hm), hb, hix⟩

private def ScanEntryExtOg (calls : List (Call F)) (t : RoleTable) (Ok : _root_.Address → Prop)
    (within : List _root_.Address) (x : _root_.Address) : Prop :=
  ∃ (rawBytes : ByteArray) (c : Ixon.Constant),
    rawBytes.size < 4294967296 ∧ Hashed calls rawBytes ∧ Address.blake3Pure rawBytes = x ∧
    Ixon.deConstant rawBytes = .ok c ∧ Ixon.deConstantExact rawBytes = .ok c ∧
    (∀ ms, c.info = .muts ms → BlockUnmodeledObsOg calls x) ∧
    (Ok (Ix.Cert.ownerOf x c) ∨ (Ix.Cert.ownerOf x c ∈ within ∧ NotOpOg t (Ix.Cert.ownerOf x c)) ∨
      (¬ IsProj c ∧ Ix.Cert.ownerOf x c = x)) ∧
    ∀ j : Nat, (hj : j < c.refs.toList.length) → j ∈ BaseSeams.usedRefIdxs c →
      Ok c.refs.toList[j] ∨ (c.refs.toList[j] ∈ within ∧ NotOpOg t c.refs.toList[j])

private def ScanClosedExtOg (calls : List (Call F)) (t : RoleTable) (Ok : _root_.Address → Prop)
    (entered : List _root_.Address) : Prop :=
  ∀ x ∈ entered, ScanEntryExtOg calls t Ok entered x

private theorem ScanEntryExtOg.mono {cs₁ cs₂ : List (Call F)} {t : RoleTable}
    {Ok : _root_.Address → Prop} {w₁ w₂ : List _root_.Address} {x : _root_.Address}
    (hsub : ∀ cl ∈ cs₁, cl ∈ cs₂) (hw : ∀ y ∈ w₁, y ∈ w₂) (h : ScanEntryExtOg cs₁ t Ok w₁ x) :
    ScanEntryExtOg cs₂ t Ok w₂ x := by
  obtain ⟨rawBytes, c, hsz, hh, hb, hde, hdeExact, hnm, hown, hrefs⟩ := h
  refine ⟨rawBytes, c, hsz, Claim.hashed_mono hsub hh, hb, hde, hdeExact,
    fun ms hms => blockUnmodeledObs_mono_ogc hsub (hnm ms hms), ?_, ?_⟩
  · rcases hown with h | ⟨hm, hno⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hw _ hm, hno⟩)
    · exact Or.inr (Or.inr h)
  · intro j hj hu
    rcases hrefs j hj hu with h | ⟨hm, hno⟩
    · exact Or.inl h
    · exact Or.inr ⟨hw _ hm, hno⟩

private theorem ScanClosedExtOg.mono {cs₁ cs₂ : List (Call F)} {t : RoleTable}
    {Ok : _root_.Address → Prop} {entered : List _root_.Address}
    (hsub : ∀ cl ∈ cs₁, cl ∈ cs₂) (h : ScanClosedExtOg cs₁ t Ok entered) :
    ScanClosedExtOg cs₂ t Ok entered :=
  fun x hx => (h x hx).mono hsub (fun _ hy => hy)

private theorem scanClosedExtOg_nil (calls : List (Call F)) (t : RoleTable)
    (Ok : _root_.Address → Prop) : ScanClosedExtOg calls t Ok [] :=
  fun _ hx => (nomatch hx)

private theorem ScanClosedExtOg.append {calls : List (Call F)} {t : RoleTable}
    {Ok : _root_.Address → Prop} {e₁ e₂ : List _root_.Address}
    (h₁ : ScanClosedExtOg calls t Ok e₁) (h₂ : ScanClosedExtOg calls t Ok e₂) :
    ScanClosedExtOg calls t Ok (e₁ ++ e₂) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact (h₁ x h).mono (fun _ hc => hc) (fun _ hy => List.mem_append_left _ hy)
  · exact (h₂ x h).mono (fun _ hc => hc) (fun _ hy => List.mem_append_right _ hy)

private theorem refs_size_lt_bound_ext_ogc {rawBytes : ByteArray} {c : Ixon.Constant}
    (hsz : rawBytes.size < 4294967296)
    (hdeExact : Ixon.deConstantExact rawBytes = .ok c) :
    c.refs.size < 8589934592 := by
  have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound rawBytes c hdeExact
  have hrefs : c.refs.size ≤ c.resourceSize := by dsimp [Ixon.Constant.resourceSize]; omega
  omega

private theorem scan_ext_fuel_aux_ogc {x_tbl x_lim x_needs : SV} {h₀ : Heap F}
    {t : RoleTable} {Ok : _root_.Address → Prop}
    (seam : ScanSeamExtOg x_tbl x_lim x_needs h₀ t Ok) :
    ∀ (fuel : Nat),
      (∀ {a : _root_.Address} {x_a r : SV} {h h' : Heap F} {calls : List (Call F)},
         calls.length ≤ fuel → Heap.Extends h₀ h → BaseSeams.addr h x_a a →
         ObsFn Obs.W "KernelRoles::op_order_scan_refs" [x_tbl, x_lim, x_needs, x_a] h r h' calls →
         ∃ entered : List _root_.Address, a ∈ entered ∧ ScanClosedExtOg calls t Ok entered) ∧
      (∀ {i : Nat} {refs : List _root_.Address} {idxs : List Nat}
         {x_refs x_used r : SV} {h h' : Heap F} {calls : List (Call F)},
         calls.length ≤ fuel → Heap.Extends h₀ h →
         i + refs.length < 8589934592 →
         RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs x_refs →
         Claim.RepSortedIdxFrom h idxs i x_used →
         ObsFn Obs.W "KernelRoles::op_order_scan_list"
           [x_tbl, x_lim, x_needs, x_refs, x_used, .field (i : F)] h r h' calls →
         ∃ entered : List _root_.Address, ScanClosedExtOg calls t Ok entered ∧
           ∀ j : Nat, (hj : j < refs.length) → i + j ∈ idxs →
             Ok refs[j] ∨ (refs[j] ∈ entered ∧ NotOpOg t refs[j])) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    have scanAt : ∀ {b : _root_.Address} {x_b r : SV} {h h' : Heap F}
        {cs : List (Call F)}, cs.length < fuel → Heap.Extends h₀ h → BaseSeams.addr h x_b b →
        ObsFn Obs.W "KernelRoles::op_order_scan" [x_tbl, x_lim, x_needs, x_b] h r h' cs →
        ∃ entered : List _root_.Address, ScanClosedExtOg cs t Ok entered ∧
          (Ok b ∨ (b ∈ entered ∧ NotOpOg t b)) := by
      intro b x_b r h h' cs hlt hbase hb evs
      rcases seam b x_b r h h' cs hbase hb evs with
        hok | ⟨hno, r', h₁, h₂, cs', hext, evr, hsub, hlen⟩
      · exact ⟨[], scanClosedExtOg_nil cs t Ok, Or.inl hok⟩
      · obtain ⟨entered, hmem, hcl⟩ :=
          (ih cs'.length (by omega)).1 (Nat.le_refl _) (hbase.trans hext)
            (BaseSeams.addr_mono hext hb) evr
        exact ⟨entered, hcl.mono hsub, Or.inr ⟨hmem, hno⟩⟩
    refine ⟨?_, ?_⟩
    · intro a x_a r h h' calls hfuel hbase ha ev
      obtain ⟨m2, cs12, x_info, w39, x_refs, w40, w41, v407, m408, cs410, cs419, v426, m457,
        cs465, ev14, sg415, ev467, ev421, hc482⟩ :=
        Obs.«KernelRoles::op_order_scan_refs».obs ev
      obtain ⟨ext1, rawBytes, c, hsz, hh_load, hblk, hde, hdeExact, hrep, _⟩ :=
        Claim.load_verified_constant_de ha ev14
      have hlen410 : cs410.length < calls.length := by
        rw [hc482]; simp only [List.length_cons, List.length_append]; omega
      have hseg : Heap.Extends m2 m408 ∧
          (∀ ms, c.info = .muts ms → BlockUnmodeledObsOg cs410 a) ∧
          ∃ entered₁ : List _root_.Address,
            ScanClosedExtOg cs410 t Ok entered₁ ∧
            (Ok (Ix.Cert.ownerOf a c) ∨
              (Ix.Cert.ownerOf a c ∈ entered₁ ∧ NotOpOg t (Ix.Cert.ownerOf a c)) ∨
              (¬ IsProj c ∧ Ix.Cert.ownerOf a c = a)) := by
        obtain ⟨infoVal, _, _, _, _, hv_c, hinfo, _, _, _, _⟩ := hrep
        injection hv_c with _ _ hargs_c
        simp only [List.cons.injEq] at hargs_c
        rw [← hargs_c.1] at hinfo
        rcases sg415 with
          ⟨w104, x_b, cs118, hv81, ev120, hc153⟩ |
          ⟨w183, w184, x_b, cs203, hne155, hv160, ev205, hc238⟩ |
          ⟨w268, x_b, cs282, hne155, hne240, hv245, ev284, hc317⟩ |
          ⟨w347, x_b, cs361, hne155, hne240, hne319, hv324, ev363, hc396⟩ |
          ⟨wM, vM, mM, csM, hne155, hne240, hne319, hne398, hvM, evM, heqM, hrM, hhM, hcM⟩ |
          ⟨hne155, hne240, hne319, hne398, hneM, he404, he405, hc406⟩
        · rw [hv81] at hinfo
          cases hc_i : c.info <;> rw [hc_i] at hinfo
          case iPrj p =>
            obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
            rw [hpv] at hpv_eq
            injection hpv_eq with _ _ h1; simp only [List.cons.injEq, and_true] at h1
            injection h1 with _ _ hpargs; simp only [List.cons.injEq, and_true] at hpargs
            rw [← hpargs.2] at hblk_addr
            have hown : Ix.Cert.ownerOf a c = p.block := by simp [Ix.Cert.ownerOf, hc_i]
            have hlt : cs118.length < fuel := by
              have : cs118.length < cs410.length := by rw [hc153]; simp
              omega
            obtain ⟨entered₁, hcl, hmem⟩ := scanAt hlt (hbase.trans ext1) hblk_addr ev120
            refine ⟨ev120.heap_extends, (fun _ hms => by cases hms),
              entered₁, hcl.mono (fun cl hcl' => by rw [hc153]; simp [hcl']), ?_⟩
            rw [hown]
            rcases hmem with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
        · rw [hv160] at hinfo
          cases hc_i : c.info <;> rw [hc_i] at hinfo
          case cPrj p =>
            obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
            rw [hpv] at hpv_eq
            injection hpv_eq with _ _ h1; simp only [List.cons.injEq, and_true] at h1
            injection h1 with _ _ hpargs; simp only [List.cons.injEq, and_true] at hpargs
            rw [← hpargs.2.2] at hblk_addr
            have hown : Ix.Cert.ownerOf a c = p.block := by simp [Ix.Cert.ownerOf, hc_i]
            have hlt : cs203.length < fuel := by
              have : cs203.length < cs410.length := by rw [hc238]; simp
              omega
            obtain ⟨entered₁, hcl, hmem⟩ := scanAt hlt (hbase.trans ext1) hblk_addr ev205
            refine ⟨ev205.heap_extends, (fun _ hms => by cases hms),
              entered₁, hcl.mono (fun cl hcl' => by rw [hc238]; simp [hcl']), ?_⟩
            rw [hown]
            rcases hmem with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
        · rw [hv245] at hinfo
          cases hc_i : c.info <;> rw [hc_i] at hinfo
          case rPrj p =>
            obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
            rw [hpv] at hpv_eq
            injection hpv_eq with _ _ h1; simp only [List.cons.injEq, and_true] at h1
            injection h1 with _ _ hpargs; simp only [List.cons.injEq, and_true] at hpargs
            rw [← hpargs.2] at hblk_addr
            have hown : Ix.Cert.ownerOf a c = p.block := by simp [Ix.Cert.ownerOf, hc_i]
            have hlt : cs282.length < fuel := by
              have : cs282.length < cs410.length := by rw [hc317]; simp
              omega
            obtain ⟨entered₁, hcl, hmem⟩ := scanAt hlt (hbase.trans ext1) hblk_addr ev284
            refine ⟨ev284.heap_extends, (fun _ hms => by cases hms),
              entered₁, hcl.mono (fun cl hcl' => by rw [hc317]; simp [hcl']), ?_⟩
            rw [hown]
            rcases hmem with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
        · rw [hv324] at hinfo
          cases hc_i : c.info <;> rw [hc_i] at hinfo
          case dPrj p =>
            obtain ⟨pv, hpv_eq, blkPtr, hpv, hblk_addr⟩ := hinfo
            rw [hpv] at hpv_eq
            injection hpv_eq with _ _ h1; simp only [List.cons.injEq, and_true] at h1
            injection h1 with _ _ hpargs; simp only [List.cons.injEq, and_true] at hpargs
            rw [← hpargs.2] at hblk_addr
            have hown : Ix.Cert.ownerOf a c = p.block := by simp [Ix.Cert.ownerOf, hc_i]
            have hlt : cs361.length < fuel := by
              have : cs361.length < cs410.length := by rw [hc396]; simp
              omega
            obtain ⟨entered₁, hcl, hmem⟩ := scanAt hlt (hbase.trans ext1) hblk_addr ev363
            refine ⟨ev363.heap_extends, (fun _ hms => by cases hms),
              entered₁, hcl.mono (fun cl hcl' => by rw [hc396]; simp [hcl']), ?_⟩
            rw [hown]
            rcases hmem with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          all_goals (obtain ⟨_, hv', _⟩ := hinfo; simp at hv')
        · have hnp : ¬ IsProj c := by
            intro hp
            rcases hp with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ <;>
              (rw [hi] at hinfo; obtain ⟨pv, hv', _⟩ := hinfo;
                first | exact hne155 [_] rfl hv' | exact hne240 [_] rfl hv'
                      | exact hne319 [_] rfl hv' | exact hne398 [_] rfl hv')
          have hown : Ix.Cert.ownerOf a c = a := by
            unfold Ix.Cert.ownerOf
            cases hc_i : c.info <;> try rfl
            all_goals
              exfalso; apply hnp
              first | exact Or.inl ⟨_, hc_i⟩ | exact Or.inr (Or.inl ⟨_, hc_i⟩)
                    | exact Or.inr (Or.inr (Or.inl ⟨_, hc_i⟩))
                    | exact Or.inr (Or.inr (Or.inr ⟨_, hc_i⟩))
          have hnm : ∀ ms, c.info = .muts ms → BlockUnmodeledObsOg cs410 a := by
            intro ms _
            obtain ⟨ab, hab, hix⟩ := BaseSeams.addr_mono ext1 ha
            rw [heqM] at evM
            exact ⟨x_a, m2, mM, csM, ab, evM, fun cl hm => by rw [hcM]; simp [hm], hab, hix⟩
          refine ⟨by subst hhM; exact evM.heap_extends, hnm, [], scanClosedExtOg_nil cs410 t Ok,
            Or.inr (Or.inr ⟨hnp, hown⟩)⟩
        · have hnp : ¬ IsProj c := by
            intro hp
            rcases hp with ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, hi⟩ <;>
              (rw [hi] at hinfo; obtain ⟨pv, hv', _⟩ := hinfo;
                first | exact hne155 [_] rfl hv' | exact hne240 [_] rfl hv'
                      | exact hne319 [_] rfl hv' | exact hne398 [_] rfl hv')
          have hown : Ix.Cert.ownerOf a c = a := by
            unfold Ix.Cert.ownerOf
            cases hc_i : c.info <;> try rfl
            all_goals
              exfalso; apply hnp
              first | exact Or.inl ⟨_, hc_i⟩ | exact Or.inr (Or.inl ⟨_, hc_i⟩)
                    | exact Or.inr (Or.inr (Or.inl ⟨_, hc_i⟩))
                    | exact Or.inr (Or.inr (Or.inr ⟨_, hc_i⟩))
          have hnm : ∀ ms, c.info = .muts ms → BlockUnmodeledObsOg cs410 a := by
            intro ms hms
            rw [hms] at hinfo
            obtain ⟨pv, hv', _⟩ := hinfo
            exact (hneM [pv] rfl hv').elim
          refine ⟨by subst he405; exact Heap.Extends.refl _, hnm, [],
            scanClosedExtOg_nil cs410 t Ok, Or.inr (Or.inr ⟨hnp, hown⟩)⟩
      obtain ⟨ext_seg, hnm_seg, entered₁, hcl₁, hown⟩ := hseg
      obtain ⟨ext_idx, hidxs⟩ := Claim.const_idxs_of_spec (hrep.mono ext_seg) ev467
      have hrefs_rep :
          RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem m457 c.refs.toList x_refs := by
        obtain ⟨_, _, refsPtr, _, _, hv_c, _, _, hr_list, _, _⟩ := hrep
        injection hv_c with _ _ hargs_c; simp only [List.cons.injEq] at hargs_c
        rw [← hargs_c.2.2.1] at hr_list
        exact repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ (ext_seg.trans ext_idx) hr_list
      have hrefs_bound : 0 + c.refs.toList.length < 8589934592 := by
        rw [Nat.zero_add, Array.length_toList]
        exact refs_size_lt_bound_ext_ogc hsz hdeExact
      have ev421' : ObsFn Obs.W "KernelRoles::op_order_scan_list"
          [x_tbl, x_lim, x_needs, x_refs, v426, .field ((0 : Nat) : F)] m457 r h' cs419 := by
        rw [Nat.cast_zero]; exact ev421
      have hlen419 : cs419.length < calls.length := by
        rw [hc482]; simp only [List.length_cons, List.length_append]; omega
      obtain ⟨entered₂, hcl₂, hlist⟩ :=
        (ih cs419.length (by omega)).2 (i := 0) (Nat.le_refl _)
          (hbase.trans (ext1.trans (ext_seg.trans ext_idx))) hrefs_bound hrefs_rep hidxs ev421'
      have hsub1 : ∀ cl ∈ cs410, cl ∈ calls := fun cl hcl => by rw [hc482]; simp [hcl]
      have hsub2 : ∀ cl ∈ cs419, cl ∈ calls := fun cl hcl => by rw [hc482]; simp [hcl]
      have hsub0 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => by rw [hc482]; simp [hcl]
      refine ⟨a :: (entered₁ ++ entered₂), List.mem_cons_self .., ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · refine ⟨rawBytes, c, hsz, Claim.hashed_mono hsub0 hh_load, hblk, hde, hdeExact,
          fun ms hms => blockUnmodeledObs_mono_ogc hsub1 (hnm_seg ms hms), ?_, ?_⟩
        · rcases hown with h | ⟨hm, hno⟩ | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hm), hno⟩)
          · exact Or.inr (Or.inr h)
        · intro j hj hu
          rcases hlist j hj (by rw [Nat.zero_add]; exact hu) with h | ⟨hm, hno⟩
          · exact Or.inl h
          · exact Or.inr ⟨List.mem_cons_of_mem _ (List.mem_append_right _ hm), hno⟩
      · rcases List.mem_append.mp hx' with h | h
        · exact (hcl₁ x h).mono hsub1 (fun _ hy => List.mem_cons_of_mem _ (List.mem_append_left _ hy))
        · exact (hcl₂ x h).mono hsub2 (fun _ hy => List.mem_cons_of_mem _ (List.mem_append_right _ hy))
    · intro i refs idxs x_refs x_used r h h' calls hfuel hbase hbound hrefs hidxs ev
      cases Obs.«KernelRoles::op_order_scan_list».obs ev with
      | Nil ld12 _ _ _ =>
        obtain rfl := Lib.rep_nil_of_load hrefs ld12
        exact ⟨[], scanClosedExtOg_nil calls t Ok, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      | Cons x_b x_rest m_pop cs_pop x_hit x_next_used v125 m126 cs128 cs137 v145
          ld12 ev_pop sg133 op194 ev139 hc196 =>
        obtain ⟨b, rest, rfl, hb_rep, hrest_rep⟩ := Lib.rep_cons_of_load hrefs ld12
        have hi : i < 72057594037927936 := by simp at hbound; omega
        obtain ⟨rfl, hiff, hidxs_next⟩ := Claim.sorted_pop_spec idxs hi hidxs ev_pop
        have hlen128 : cs128.length ≤ calls.length := by
          rw [hc196]; simp only [List.length_cons, List.length_append]; omega
        have hseg : Heap.Extends h m126 ∧ ∃ entered₁ : List _root_.Address,
            ScanClosedExtOg cs128 t Ok entered₁ ∧
              (i ∈ idxs → Ok b ∨ (b ∈ entered₁ ∧ NotOpOg t b)) := by
          cases sg133 with
          | n1 cs80 _ ev82 hc115 =>
            have hlt : cs80.length < fuel := by
              have : cs80.length < cs128.length := by rw [hc115]; simp only [List.length_cons]; omega
              omega
            obtain ⟨entered₁, hcl, hmem⟩ := scanAt hlt hbase hb_rep ev82
            exact ⟨ev82.heap_extends, entered₁,
              hcl.mono (fun cl hcl' => by rw [hc115]; simp [hcl']), fun _ => hmem⟩
          | other hne116 he122 he123 hc124 =>
            refine ⟨?_, [], scanClosedExtOg_nil cs128 t Ok, fun hin => absurd (hiff.mpr hin) hne116⟩
            subst he123; exact Heap.Extends.refl _
        obtain ⟨ext1, entered₁, hcl₁, hhead⟩ := hseg
        obtain rfl := Decl.evalBinOp_add_one i op194
        have hbound' : (i + 1) + rest.length < 8589934592 := by simp at hbound; omega
        have hlen137 : cs137.length < calls.length := by
          rw [hc196]; simp only [List.length_cons, List.length_append]; omega
        obtain ⟨entered₂, hcl₂, htail⟩ :=
          (ih cs137.length (by omega)).2 (Nat.le_refl _) (hbase.trans ext1) hbound'
            (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext1 hrest_rep)
            (hidxs_next.mono ext1) ev139
        have hsub1 : ∀ cl ∈ cs128, cl ∈ calls := fun cl hcl => by rw [hc196]; simp [hcl]
        have hsub2 : ∀ cl ∈ cs137, cl ∈ calls := fun cl hcl => by rw [hc196]; simp [hcl]
        refine ⟨entered₁ ++ entered₂, (hcl₁.mono hsub1).append (hcl₂.mono hsub2),
          fun j hj hij => ?_⟩
        cases j with
        | zero =>
          rcases hhead (by simpa using hij) with h0 | ⟨hm, hno⟩
          · exact Or.inl (by simpa using h0)
          · exact Or.inr ⟨List.mem_append_left _ (by simpa using hm), by simpa using hno⟩
        | succ j' =>
          have hj' : j' < rest.length := by simpa using hj
          have hij' : i + 1 + j' ∈ idxs := by
            rw [show i + 1 + j' = i + (j' + 1) by omega]; exact hij
          rcases htail j' hj' hij' with h1 | ⟨hm, hno⟩
          · exact Or.inl (by simpa using h1)
          · exact Or.inr ⟨List.mem_append_right _ (by simpa using hm), by simpa using hno⟩

private theorem op_order_scan_refs_ext_spec_ogc {x_tbl x_lim x_needs : SV} {h₀ : Heap F}
    {t : RoleTable} {Ok : _root_.Address → Prop}
    (seam : ScanSeamExtOg x_tbl x_lim x_needs h₀ t Ok)
    {a : _root_.Address} {x_a r : SV} {h h' : Heap F} {calls : List (Call F)}
    (hbase : Heap.Extends h₀ h) (ha : BaseSeams.addr h x_a a)
    (ev : ObsFn Obs.W "KernelRoles::op_order_scan_refs" [x_tbl, x_lim, x_needs, x_a] h r h' calls) :
    ∃ entered : List _root_.Address, a ∈ entered ∧ ScanClosedExtOg calls t Ok entered :=
  (scan_ext_fuel_aux_ogc seam calls.length).1 (Nat.le_refl _) hbase ha ev

private theorem except_guard_scan_ogc {x y y' v : SV} {p : Prop} [Decidable p]
    (hy : y = .field (if p then 1 else 0))
    (op1 : evalBinOp .sub (.field 1) y = .ok y')
    (op2 : evalBinOp .mul x y' = .ok v)
    (hx : x = .field 1) (hp : ¬ p) : v = .field 1 := by
  subst hy hx
  simp only [hp, ↓reduceIte] at op1
  simp only [evalBinOp, Except.ok.injEq] at op1
  subst op1
  simp only [evalBinOp, Except.ok.injEq] at op2
  rw [← op2]; simp

private theorem op_order_scan_except_ext_spec_ogc {x_tbl x_lim x_needs : SV} {h₀ : Heap F}
    {t : RoleTable} {Ok : _root_.Address → Prop}
    (seam : ScanSeamExtOg x_tbl x_lim x_needs h₀ t Ok) {a : _root_.Address} {idxs : List Nat} :
    ∀ (refs : List _root_.Address) {i : Nat} {x_refs x_used x_a r : SV}
      {h h' : Heap F} {calls : List (Call F)},
      Heap.Extends h₀ h → i + refs.length < 8589934592 →
      RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs x_refs →
      Claim.RepSortedIdxFrom h idxs i x_used →
      BaseSeams.addr h x_a a →
      ObsFn Obs.W "KernelRoles::op_order_scan_except"
        [x_tbl, x_lim, x_needs, x_refs, x_used, .field (i : F), x_a] h r h' calls →
      ∃ entered : List _root_.Address, ScanClosedExtOg calls t Ok entered ∧
        ∀ j : Nat, (hj : j < refs.length) → i + j ∈ idxs → refs[j] ≠ a →
          Ok refs[j] ∨ (refs[j] ∈ entered ∧ NotOpOg t refs[j])
  | [], _, _, _, _, _, _, _, _, _, _, hrefs, _, _, ev => by
    cases Obs.«KernelRoles::op_order_scan_except».obs ev with
    | Nil _ _ _ _ =>
      exact ⟨[], scanClosedExtOg_nil _ t Ok, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | Cons _ _ _ _ _ _ _ _ _ _ _ ld12 _ _ _ _ _ =>
      obtain ⟨_, _, hbad, -⟩ := Lib.rep_cons_of_load hrefs ld12; cases hbad
  | b :: rest, i, x_refs, x_used, x_a, r, h, h', calls, hbase, hbound, hrefs, hidxs, ha, ev => by
    cases Obs.«KernelRoles::op_order_scan_except».obs ev with
    | Nil ld12 _ _ _ => cases Lib.rep_nil_of_load hrefs ld12
    | Cons x_b x_rest m_pop cs_pop x_hit x_next_used v163 m164 cs166 cs175 v183
        ld12 ev_pop sg171 op233 ev177 hc242 =>
      obtain ⟨b', rest', heq, hb_rep, hrest_rep⟩ := Lib.rep_cons_of_load hrefs ld12
      injection heq with hb hrs; subst hb hrs
      have hi : i < 72057594037927936 := by simp at hbound; omega
      obtain ⟨rfl, hiff, hidxs_next⟩ := Claim.sorted_pop_spec idxs hi hidxs ev_pop
      obtain ⟨b₀, hb₀, hbix⟩ := id hb_rep
      obtain ⟨a₀, ha₀, haix⟩ := id ha
      have hseg : Heap.Extends h m164 ∧ ∃ entered₁ : List _root_.Address,
          ScanClosedExtOg cs166 t Ok entered₁ ∧
            (i ∈ idxs → b ≠ a → Ok b ∨ (b ∈ entered₁ ∧ NotOpOg t b)) := by
        cases sg171 with
        | n1 m43 y52 y82 cs92 cs118 ev94 _ _ ev120 hc153 =>
          obtain ⟨_, hh43⟩ := Lib.address_eq_spec ev94 hb₀ ha₀
          have hh43' : h = m43 := hh43.symm; subst hh43'
          rcases seam b x_b v163 h m164 cs118 hbase hb_rep ev120 with
            hok | ⟨hno, r', h₁, h₂, cs', hext, evr, hsub, _⟩
          · exact ⟨ev120.heap_extends, [], scanClosedExtOg_nil cs166 t Ok, fun _ _ => Or.inl hok⟩
          · obtain ⟨entered₁, hmem, hcl⟩ :=
              op_order_scan_refs_ext_spec_ogc seam (hbase.trans hext)
                (BaseSeams.addr_mono hext hb_rep) evr
            have hsub' : ∀ cl ∈ cs', cl ∈ cs166 :=
              fun cl hm => by rw [hc153]; simp [hsub cl hm]
            exact ⟨ev120.heap_extends, entered₁, hcl.mono hsub', fun _ _ => Or.inr ⟨hmem, hno⟩⟩
        | other v42 m43 y52 y82 cs92 ev94 op88 op58 hne154 _ he161 _ =>
          obtain ⟨hy, hh43⟩ := Lib.address_eq_spec ev94 hb₀ ha₀
          have hh43' : h = m43 := hh43.symm; subst hh43'
          refine ⟨by rw [he161], [], scanClosedExtOg_nil cs166 t Ok, fun hin hne => ?_⟩
          exfalso
          have hba : ¬ b₀ = a₀ := fun e => hne (by rw [← hbix, ← haix, e])
          exact hne154 (except_guard_scan_ogc hy op88 op58 (hiff.mpr hin) hba)
      obtain ⟨ext1, entered₁, hcl₁, hhead⟩ := hseg
      obtain rfl := Decl.evalBinOp_add_one i op233
      have hbound' : (i + 1) + rest.length < 8589934592 := by simp at hbound; omega
      obtain ⟨entered₂, hcl₂, htail⟩ :=
        op_order_scan_except_ext_spec_ogc seam rest (hbase.trans ext1) hbound'
          (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext1 hrest_rep)
          (hidxs_next.mono ext1) (BaseSeams.addr_mono ext1 ha) ev177
      have hsub1 : ∀ cl ∈ cs166, cl ∈ calls := fun cl hcl => by rw [hc242]; simp [hcl]
      have hsub2 : ∀ cl ∈ cs175, cl ∈ calls := fun cl hcl => by rw [hc242]; simp [hcl]
      refine ⟨entered₁ ++ entered₂, (hcl₁.mono hsub1).append (hcl₂.mono hsub2),
        fun j hj hij hne => ?_⟩
      cases j with
      | zero =>
        rcases hhead (by simpa using hij) (by simpa using hne) with h0 | ⟨hm, hno⟩
        · exact Or.inl (by simpa using h0)
        · exact Or.inr ⟨List.mem_append_left _ (by simpa using hm), by simpa using hno⟩
      | succ j' =>
        have hj' : j' < rest.length := by simpa using hj
        have hij' : i + 1 + j' ∈ idxs := by
          rw [show i + 1 + j' = i + (j' + 1) by omega]; exact hij
        rcases htail j' hj' hij' (by simpa using hne) with h1 | ⟨hm, hno⟩
        · exact Or.inl (by simpa using h1)
        · exact Or.inr ⟨List.mem_append_right _ (by simpa using hm), by simpa using hno⟩

private def repIdxOg (_ : Heap F) (n : Nat) (v : SV) : Prop := v = .field (n : F)

private theorem repIdxOg_heapMono₂ : Aiur.HeapMono₂ repIdxOg :=
  fun _ _ _ _ _ h => h

private def isFldListCtorOg (ctorWant : String) :
    Aiur.Generic.Expr F → Option (List (Aiur.Generic.Expr F))
  | .construct name args ctor es =>
    if ctor == ctorWant && instanceName [] name args == Obs.Names.«Lists::Node<Field>» then
      some es
    else none
  | .constructAs _ t ctor es =>
    if ctor == ctorWant && constructorName [] t == Obs.Names.«Lists::Node<Field>» then
      some es
    else none
  | _ => none

private theorem isFldListCtorOg_sound {ctorWant : String} {inner : Aiur.Generic.Expr F}
    {es : List (Aiur.Generic.Expr F)} (hc : isFldListCtorOg ctorWant inner = some es)
    {locals : Aiur.Environment F Nat} {h : Heap F} {v : SV} {h' : Heap F} {calls : List (Call F)}
    (d : ObsExpr Obs.W [] locals inner h v h' calls) :
    ∃ vs, ObsArgs Obs.W [] locals es h vs h' calls ∧
      v = .construct Obs.Names.«Lists::Node<Field>» ctorWant vs := by
  cases inner with
  | construct name args ctor es' =>
    simp only [isFldListCtorOg] at hc
    split at hc
    case isTrue hcond =>
      obtain ⟨rfl, hinst⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hcond
      injection hc with hes; subst hes
      obtain ⟨vs, a, hres⟩ := d.construct_inv
      rw [hinst] at hres; exact ⟨vs, a, hres⟩
    case isFalse => cases hc
  | constructAs ps t ctor es' =>
    simp only [isFldListCtorOg] at hc
    split at hc
    case isTrue hcond =>
      obtain ⟨rfl, hctor⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hcond
      injection hc with hes; subst hes
      obtain ⟨vs, a, hres⟩ := d.constructAs_inv
      rw [hctor] at hres; exact ⟨vs, a, hres⟩
    case isFalse => cases hc
  | _ => simp [isFldListCtorOg] at hc

private def decodeNatListOg : Nat → Aiur.Generic.Expr F → Option (List Nat)
  | 0, _ => none
  | fuel + 1, .builtin (.ascribe _) [e] => decodeNatListOg fuel e
  | fuel + 1, .store inner =>
    match isFldListCtorOg "Nil" inner with
    | some [] => some []
    | _ =>
      match isFldListCtorOg "Cons" inner with
      | some [.literal x, tail] => (decodeNatListOg fuel tail).map (ZMod.val x :: ·)
      | _ => none
  | _, _ => none

private theorem natCast_val_eq_scan_ogc (x : F) : ((ZMod.val x : Nat) : F) = x := by
  apply ZMod.val_injective
  exact Core.RolesAux.val_natCast (ZMod.val_lt x)

private theorem decodeNatListOg_sound :
    ∀ (fuel : Nat) {e : Aiur.Generic.Expr F} {ns : List Nat},
      decodeNatListOg fuel e = some ns →
      ∀ {locals : Aiur.Environment F Nat} {h : Heap F} {r : SV} {h' : Heap F} {calls : List (Call F)},
      ObsExpr Obs.W [] locals e h r h' calls →
      Heap.Extends h h' ∧ RepList Obs.Names.«Lists::Node<Field>» repIdxOg h' ns r
  | 0, _, _, hd, _, _, _, _, _, _ => by simp [decodeNatListOg] at hd
  | fuel + 1, e, ns, hd, locals, h, r, h', calls, d => by
    cases e with
    | builtin op es =>
      cases op with
      | ascribe t =>
        cases es with
        | nil => simp [decodeNatListOg] at hd
        | cons e0 es1 =>
          cases es1 with
          | nil =>
            simp only [decodeNatListOg] at hd
            obtain ⟨vs, a, ap⟩ := d.builtin_inv
            obtain ⟨v0, vs1, m1, _, _, rfl, d0, a1, _⟩ := a.cons_inv
            obtain ⟨rfl, rfl, _⟩ := a1.nil_inv
            obtain rfl := Builtin.ascribe_inv ap
            exact decodeNatListOg_sound fuel hd d0
          | cons _ _ => simp [decodeNatListOg] at hd
      | _ => simp [decodeNatListOg] at hd
    | store inner =>
      simp only [decodeNatListOg] at hd
      obtain ⟨vin, min, din, rfl, rfl⟩ := d.store_inv
      cases hnil : isFldListCtorOg "Nil" inner with
      | some es_nil =>
        rw [hnil] at hd
        cases es_nil with
        | nil =>
          simp only [Option.some.injEq] at hd; subst hd
          obtain ⟨vs, a, hvin⟩ := isFldListCtorOg_sound hnil din
          obtain ⟨rfl, rfl, _⟩ := a.nil_inv; subst hvin
          rw [Aiur.Value.type]
          exact ⟨Heap.Extends.snoc _ _,
            Lib.rep_store_nil (en := Obs.Names.«Lists::Node<Field>») (R := repIdxOg) min⟩
        | cons _ _ =>
          cases hcons : isFldListCtorOg "Cons" inner with
          | none => rw [hcons] at hd; cases hd
          | some es_cons =>
            obtain ⟨_, _, h1⟩ := isFldListCtorOg_sound hnil din
            obtain ⟨_, _, h2⟩ := isFldListCtorOg_sound hcons din
            exact (Core.RolesAux.construct_ctor_ne (by decide) (h1.symm.trans h2)).elim
      | none =>
        rw [hnil] at hd
        cases hcons : isFldListCtorOg "Cons" inner with
        | none => rw [hcons] at hd; cases hd
        | some es_cons =>
          rw [hcons] at hd
          cases es_cons with
          | nil => simp at hd
          | cons e_head es_tail1 =>
            cases e_head with
            | literal x =>
              cases es_tail1 with
              | nil => simp at hd
              | cons tail es_tail2 =>
                cases es_tail2 with
                | nil =>
                  simp only [Option.map_eq_some_iff] at hd
                  obtain ⟨ns', htail, rfl⟩ := hd
                  obtain ⟨vs, a, hvin⟩ := isFldListCtorOg_sound hcons din
                  obtain ⟨vx, vs1, m1, _, _, rfl, dx, a1, _⟩ := a.cons_inv
                  obtain ⟨rfl, rfl, _⟩ := dx.literal_inv
                  obtain ⟨vt, vs2, m2, _, _, rfl, dt, a2, _⟩ := a1.cons_inv
                  obtain ⟨rfl, rfl, _⟩ := a2.nil_inv; subst hvin
                  rw [Aiur.Value.type]
                  obtain ⟨ext_t, hrep_t⟩ := decodeNatListOg_sound fuel htail dt
                  have hhead : repIdxOg min (ZMod.val x) (.field x) :=
                    congrArg Aiur.Value.field (natCast_val_eq_scan_ogc x).symm
                  exact ⟨ext_t.trans (Heap.Extends.snoc _ _),
                    Lib.rep_store_cons repIdxOg_heapMono₂ hhead hrep_t⟩
                | cons _ _ => simp at hd
            | _ =>
              cases es_tail1 with
              | nil => simp at hd
              | cons _ es_tail2 => cases es_tail2 <;> simp at hd
    | _ => simp [decodeNatListOg] at hd

private def evalNatListArmsOg (k : Nat) :
    List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F) → Option (List Nat)
  | (.literal c, body) :: rest =>
    if k == ZMod.val c then decodeNatListOg 32 body else evalNatListArmsOg k rest
  | (.wildcard, body) :: _ => decodeNatListOg 32 body
  | _ => none

private theorem selectArm_natListArms_ogc {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
    {x : F} {ns : List Nat}
    (ht : evalNatListArmsOg (ZMod.val x) arms = some ns)
    {h : Heap F} {bs : Aiur.Environment F Nat} {body : Aiur.Generic.Expr F}
    (hsel : selectArm Obs.W [] h (.field x) arms = Except.ok (some (bs, body))) :
    decodeNatListOg 32 body = some ns := by
  induction arms with
  | nil => simp [evalNatListArmsOg] at ht
  | cons arm rest ih =>
    rcases arm with ⟨pat, armBody⟩
    cases pat with
    | literal c =>
      simp only [evalNatListArmsOg] at ht
      by_cases hxc_b : (ZMod.val x == ZMod.val c) = true
      · rw [ite_eq_left hxc_b] at ht
        have hxc : x = c := ZMod.val_injective _ (beq_iff_eq.mp hxc_b)
        subst hxc
        rcases selectArm_cons_inv hsel with ⟨_, rfl⟩ | ⟨nm, _⟩
        · exact ht
        · exact absurd rfl (MatchesConst.none_inv (MatchesConst.literal x) nm)
      · rw [ite_eq_right hxc_b] at ht
        have hxc_ne : x ≠ c := fun e => hxc_b (beq_iff_eq.mpr (congrArg ZMod.val e))
        rcases selectArm_cons_inv hsel with ⟨mt, _⟩ | ⟨_, hsel'⟩
        · obtain ⟨hv, _⟩ := MatchesConst.some_inv (MatchesConst.literal c) mt
          exact absurd (Aiur.Value.field.inj hv) hxc_ne
        · exact ih ht hsel'
    | wildcard =>
      simp only [evalNatListArmsOg] at ht
      rcases selectArm_cons_inv hsel with ⟨_, rfl⟩ | ⟨nm, _⟩
      · exact ht
      · exact (matchPattern_wildcard_none nm).elim
    | _ => simp [evalNatListArmsOg] at ht

private theorem group_needs_arms_fin_ogc :
    ∀ i : Fin 80,
      evalNatListArmsOg i.val (Core.RolesAux.matchArms IxVM_A.KernelRoleSpec.group_needs.body) =
        some ((RoleVal.groupNeededRoles i.val).map Ix.Kernel.Role.idx) := by
  decide +kernel

private theorem repList_idx_to_bounded_ogc :
    ∀ {ns : List Nat} {h : Heap F} {p : SV},
      (∀ n ∈ ns, n < 72057594037927936) →
      RepList Obs.Names.«Lists::Node<Field>» repIdxOg h ns p →
      RepList Obs.Names.«Lists::Node<Field>» Claim.RepBoundedIdx h ns p
  | [], _, _, _, .nil cell => .nil cell
  | n :: _rest, _, _, hlt, .cons cell rh rt =>
    .cons cell ⟨hlt n (List.mem_cons_self ..), rh⟩
      (repList_idx_to_bounded_ogc (fun m hm => hlt m (List.mem_cons_of_mem _ hm)) rt)

private theorem op_group_needs_bounded_spec_ogc {ro : Ix.Kernel.Role} {r : SV}
    {h h' : Heap F} {calls : List (Call F)}
    (ev : ObsFn Obs.W "KernelRoles::op_group_needs" [.field (Core.roleNum ro)] h r h' calls) :
    Heap.Extends h h' ∧
    RepList Obs.Names.«Lists::Node<Field>» Claim.RepBoundedIdx h'
      ((RoleVal.groupNeededRoles (Ix.SpecDigest.groupOf ro)).map (·.idx)) r := by
  match Obs.«KernelRoles::op_group_needs».obs ev with
  | .run (ev19 := ev19) (ev6 := ev6) .. =>
    obtain ⟨rfl, rfl⟩ := Core.RolesAux.role_group_spec ev19
    have hg77 : Ix.SpecDigest.groupOf ro < 80 := groupOf_lt_80_ogc ro
    have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelRoleSpec.group_needs.lookup
      (by simp [IxVM_A.KernelRoleSpec.group_needs, ControlLower.hasControl]) ev6
    have hp : (IxVM_A.KernelRoleSpec.group_needs.params.map fun (n, t) =>
        (n, (t.subst []).toCore)).map Prod.fst = ["g"] := rfl
    have hb : IxVM_A.KernelRoleSpec.group_needs.body =
        .matchValue (.var "g") (Core.RolesAux.matchArms IxVM_A.KernelRoleSpec.group_needs.body) := rfl
    rw [hp, hb] at d0
    obtain ⟨_, m2, bs3, body4, _, _, d7, sel8, d9, -⟩ := d0.matchValue_inv
    obtain ⟨l10, rfl, -⟩ := d7.var_inv
    simp at l10; subst l10
    have hval : ZMod.val ((Ix.SpecDigest.groupOf ro : Nat) : F) = Ix.SpecDigest.groupOf ro :=
      Core.RolesAux.val_groupOf ro
    have ht : evalNatListArmsOg (ZMod.val ((Ix.SpecDigest.groupOf ro : Nat) : F))
        (Core.RolesAux.matchArms IxVM_A.KernelRoleSpec.group_needs.body) =
        some ((RoleVal.groupNeededRoles (Ix.SpecDigest.groupOf ro)).map Ix.Kernel.Role.idx) := by
      rw [hval]; exact group_needs_arms_fin_ogc ⟨_, hg77⟩
    have hdec := selectArm_natListArms_ogc ht sel8
    obtain ⟨ext, hrep⟩ := decodeNatListOg_sound 32 hdec d9
    refine ⟨ext, repList_idx_to_bounded_ogc (fun n hn => ?_) hrep⟩
    obtain ⟨ro', -, rfl⟩ := List.mem_map.mp hn
    exact role_idx_lt_bound_ogc ro'

private theorem evList_length_scan_ogc {es : List (Ix.Kernel.Evidence _root_.Address)}
    {l r : SV} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W Obs.Names.«Lists::length<KernelRoles::RoleEvidence>» [l] h r h' cs)
    (hl : RepList Core.evListEnum Core.EvRep h es l) :
    r = .field (es.length : F) ∧ h' = h := by
  have ev' : ObsFn Obs.W (Instance.mk "Lists::length" [.named "KernelRoles::RoleEvidence" []]).symbol
      [l] h r h' cs := by
    rw [Obs.Names.«Lists::length<KernelRoles::RoleEvidence>».symbol]; exact ev
  have hl' : RepList (Instance.mk "Lists::Node" [.named "KernelRoles::RoleEvidence" []]).symbol
      Core.EvRep h es l := by
    rw [Obs.Names.«Lists::Node<KernelRoles::RoleEvidence>».symbol]; exact hl
  exact Lib.Lists.length_spec ev' hl'

private theorem evRep_proof_inv_scan_ogc {h : Heap F} {thm : _root_.Address}
    {x_e x_thm : SV} (hev : Core.EvRep h (.proof thm) x_e)
    (hx : x_e = .construct "KernelRoles::RoleEvidence" "Proof" [x_thm]) :
    BaseSeams.addr h x_thm thm := by
  rcases hev with ⟨hdef, _⟩ | ⟨a, p, hprf, hv, ha⟩
  · cases hdef
  · injection hprf with hix
    rw [hx] at hv
    injection hv with _ _ hargs; injection hargs with hp _; subst hp
    exact ⟨a, ha, hix.symm⟩

private theorem evRep_proof_not_defeq_scan_ogc {h : Heap F} {thm : _root_.Address}
    {x_e : SV} (hev : Core.EvRep h (.proof thm) x_e)
    (hx : x_e = .construct "KernelRoles::RoleEvidence" "Defeq" []) : False := by
  rcases hev with ⟨hdef, _⟩ | ⟨_, p, _, hv, _⟩
  · cases hdef
  · rw [hx] at hv; exact Core.RolesAux.construct_ctor_ne (by decide) hv

private theorem nonempty_evidence_scan_ogc {ro : Ix.Kernel.Role} {t : RoleTable}
    {es : List (Ix.Kernel.Evidence _root_.Address)} {k : Nat}
    (hk0 : 0 < k) (hk10 : k < 10)
    (hes : es = [] ∨ ∃ arr, (ro, arr) ∈ t.evidence.toList ∧ arr.toList = es)
    (heq : (Aiur.Value.field (es.length : F) : SV) = .field (k : F)) :
    ∃ arr : Array (Ix.Kernel.Evidence _root_.Address),
      (ro, arr) ∈ t.evidence.toList ∧ arr.toList = es := by
  rcases hes with rfl | ⟨arr, hmem, harr⟩
  · exfalso
    have hz := congrArg ZMod.val (Aiur.Value.field.inj heq)
    rw [List.length_nil, Nat.cast_zero, ZMod.val_zero,
      Core.RolesAux.val_natCast (Nat.lt_trans hk10 (by decide))] at hz
    omega
  · exact ⟨arr, hmem, harr⟩

private theorem validate_op_equations_scan_ogc {t : RoleTable} {bAddr : _root_.Address}
    {n : Nat} {ro : Ix.Kernel.Role} {a : _root_.Address}
    {es : List (Ix.Kernel.Evidence _root_.Address)} :
    ∀ {x_rc x_tbl x_a x_val x_ev x_k r : SV} {h h' : Heap F} {calls : List (Call F)},
      n < 4294967296 →
      Claim.RCFullRep t bAddr n h x_rc →
      Claim.TableFullRep t bAddr h x_tbl →
      BaseSeams.addr h x_a a →
      RepList Core.evListEnum Core.EvRep h es x_ev →
      ObsFn Obs.W "KernelRoles::validate_op_equations"
        [x_rc, x_tbl, .field (Core.roleNum ro), x_a, x_val, x_ev, x_k] h r h' calls →
      Heap.Extends h h' ∧
      ∀ thm : _root_.Address, .proof thm ∈ es →
        ∃ (rawBytes : ByteArray) (c : Ixon.Constant) (entered : List _root_.Address),
          rawBytes.size < 4294967296 ∧ Hashed calls rawBytes ∧ Address.blake3Pure rawBytes = thm ∧
          Ixon.deConstantExact rawBytes = .ok c ∧
          ScanClosedExtOg calls t
            (RoleVal.ScanStopsAt t n (RoleVal.groupNeededRoles (Ix.SpecDigest.groupOf ro)))
            entered ∧
          ∀ j : Nat, (hj : j < c.refs.toList.length) → j ∈ BaseSeams.usedRefIdxs c →
            c.refs.toList[j] ≠ a →
            RoleVal.ScanStopsAt t n (RoleVal.groupNeededRoles (Ix.SpecDigest.groupOf ro))
              c.refs.toList[j] ∨
            (c.refs.toList[j] ∈ entered ∧ NotOpOg t c.refs.toList[j])
  | x_rc, x_tbl, x_a, x_val, x_ev, x_k, r, h, h', calls, hn, hrc, htbl, ha, hlist, ev => by
    cases Obs.«KernelRoles::validate_op_equations».obs ev with
    | Nil ld12 _ he23 _ =>
      rw [← Core.evListEnum] at ld12
      obtain rfl := Lib.rep_nil_of_load hlist ld12
      subst he23
      exact ⟨Heap.Extends.refl _, fun _ hm => (nomatch hm)⟩
    | Cons x_e x_rest v1048 m1049 cs1051 cs1060 v1069 ld12 sg1056 _ ev1062 hc1127 =>
      rw [← Core.evListEnum] at ld12
      obtain ⟨e, rest, rfl, he_rep, hrest_rep⟩ := Lib.rep_cons_of_load hlist ld12
      have tailMember : (⟨"KernelRoles::validate_op_equations",
          [x_rc, x_tbl, .field (Core.roleNum ro), x_a, x_val, x_rest, v1069], m1049⟩ : Call F) ∈ calls := by
        rw [hc1127]; simp
      have ext_seg_all : Heap.Extends h m1049 := (ev.call_heap_bounds tailMember).1
      have hseg : Heap.Extends h m1049 ∧
          ∀ thm : _root_.Address, e = .proof thm →
            ∃ (rawBytes : ByteArray) (c : Ixon.Constant) (entered : List _root_.Address),
              rawBytes.size < 4294967296 ∧ Hashed cs1051 rawBytes ∧
              Address.blake3Pure rawBytes = thm ∧ Ixon.deConstantExact rawBytes = .ok c ∧
              ScanClosedExtOg cs1051 t
                (RoleVal.ScanStopsAt t n (RoleVal.groupNeededRoles (Ix.SpecDigest.groupOf ro)))
                entered ∧
              ∀ j : Nat, (hj : j < c.refs.toList.length) → j ∈ BaseSeams.usedRefIdxs c →
                c.refs.toList[j] ≠ a →
                RoleVal.ScanStopsAt t n (RoleVal.groupNeededRoles (Ix.SpecDigest.groupOf ro))
                  c.refs.toList[j] ∨
                (c.refs.toList[j] ∈ entered ∧ NotOpOg t c.refs.toList[j]) := by
        match sg1056 with
        | .n0_Defeq (hv83 := hv83) .. =>
          refine ⟨ext_seg_all, fun thm he => ?_⟩
          exact (evRep_proof_not_defeq_scan_ogc (he ▸ he_rep) hv83).elim
        | .n0_Proof (heq379 := heq) .. => exact (zero_ne_one (Aiur.Value.field.inj heq)).elim
        | .other_Defeq (heq431 := heq) .. => exact (zero_ne_one (Aiur.Value.field.inj heq)).elim
        | .other_Proof_Defn_other (heq1257 := heq) .. =>
          exact (zero_ne_one (Aiur.Value.field.inj heq)).elim
        | .other_Proof_other (heq1904 := heq) .. =>
          exact (zero_ne_one (Aiur.Value.field.inj heq)).elim
        | .other_Proof_Defn_Theorem
            (m43 := roleHeap) (x_thm := thmPtr) (m450 := rawHeap) (cs460 := rawCalls)
            (w496 := refsPtr) (m728 := scopeHeap) (m809 := idxHeap) (m831 := walkHeap)
            (m877 := mWalkOut) (cs932 := scanCalls) (v936 := limVal) (v937 := needsVal)
            (m950 := limHeap) (m970 := needsHeap)
            (ev56 := roleRun) (hv442 := proofShape) (ev462 := rawRun)
            (ev631 := ciRun) (ev702 := substRun) (ev740 := scopeRun)
            (ev821 := idxRun) (ev843 := guardRun) (ev889 := walkRun)
            (ev960 := limRun) (ev980 := needsRun) (ev934 := scanRun)
            (hc1225 := segCalls) .. =>
          cases e with
          | defeq => exact ⟨ext_seg_all, fun _ he => by cases he⟩
          | proof thm₀ =>
            have extRole := roleRun.heap_extends
            have extRaw := rawRun.heap_extends
            have extToScope := ciRun.heap_extends.trans (substRun.heap_extends.trans scopeRun.heap_extends)
            have ha_raw : BaseSeams.addr roleHeap thmPtr thm₀ :=
              BaseSeams.addr_mono extRole (evRep_proof_inv_scan_ogc he_rep proofShape)
            obtain ⟨_, rawBytes, c, hsz, hh_raw, hblk, _, hdeExact, hrep, _⟩ :=
              Claim.load_verified_constant_de ha_raw rawRun
            obtain ⟨extIdx, hidxs⟩ := Claim.const_idxs_of_spec (hrep.mono extToScope) idxRun
            have extWalkOut : Heap.Extends h mWalkOut :=
              extRole.trans (extRaw.trans (extToScope.trans (extIdx.trans
                (guardRun.heap_extends.trans walkRun.heap_extends))))
            obtain ⟨rfl, rfl⟩ := Claim.role_ctx_limit_spec (hrc.mono extWalkOut) limRun
            obtain ⟨extNeeds, hneeds⟩ := op_group_needs_bounded_spec_ogc needsRun
            have extToNeeds : Heap.Extends h needsHeap := extWalkOut.trans extNeeds
            have extRawToNeeds : Heap.Extends rawHeap needsHeap :=
              extToScope.trans (extIdx.trans (guardRun.heap_extends.trans
                (walkRun.heap_extends.trans extNeeds)))
            have hrefs_needs : RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem
                needsHeap c.refs.toList refsPtr := by
              obtain ⟨_, _, refsVal, _, _, hv_c, _, _, hr_list, _, _⟩ := hrep
              injection hv_c with _ _ hargs_c; simp only [List.cons.injEq] at hargs_c
              rw [← hargs_c.2.2.1] at hr_list
              exact repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ extRawToNeeds hr_list
            have hidxs_needs := hidxs.mono
              (guardRun.heap_extends.trans (walkRun.heap_extends.trans extNeeds))
            have hbound : 0 + c.refs.toList.length < 8589934592 := by
              rw [Nat.zero_add, Array.length_toList]
              exact refs_size_lt_bound_ext_ogc hsz hdeExact
            have seam := op_order_scan_step_ext_ogc t bAddr n
              (RoleVal.groupNeededRoles (Ix.SpecDigest.groupOf ro)) x_tbl needsVal needsHeap
              hn (htbl.mono extToNeeds) hneeds
            rw [← Nat.cast_zero (R := F)] at scanRun
            obtain ⟨entered, hcl, hscan⟩ :=
              op_order_scan_except_ext_spec_ogc seam c.refs.toList (Heap.Extends.refl _) hbound
                hrefs_needs hidxs_needs (BaseSeams.addr_mono extToNeeds ha) scanRun
            have hsub_raw : ∀ cl ∈ rawCalls, cl ∈ cs1051 := fun cl hm => by rw [segCalls]; simp [hm]
            have hsub_sc : ∀ cl ∈ scanCalls, cl ∈ cs1051 := fun cl hm => by rw [segCalls]; simp [hm]
            refine ⟨ext_seg_all, fun thm he => ?_⟩
            injection he with hthm; subst hthm
            exact ⟨rawBytes, c, entered, hsz, Claim.hashed_mono hsub_raw hh_raw, hblk, hdeExact,
              hcl.mono hsub_sc, fun j hj hu hne => hscan j hj (by rw [Nat.zero_add]; exact hu) hne⟩
      obtain ⟨ext1, hhead⟩ := hseg
      obtain ⟨ext2, htail⟩ :=
        validate_op_equations_scan_ogc hn (hrc.mono ext1) (htbl.mono ext1) (BaseSeams.addr_mono ext1 ha)
          (repList_heapMono₂ Core.evListEnum Core.evRep_heapMono₂ ext1 hrest_rep) ev1062
      have hsub1 : ∀ cl ∈ cs1051, cl ∈ calls := fun cl hm => by rw [hc1127]; simp [hm]
      have hsub2 : ∀ cl ∈ cs1060, cl ∈ calls := fun cl hm => by rw [hc1127]; simp [hm]
      refine ⟨ext1.trans ext2, fun thm hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hrest
      · obtain ⟨raw, c, ent, hsz, hh, hbl, hde, hcl, hsc⟩ := hhead thm rfl
        exact ⟨raw, c, ent, hsz, Claim.hashed_mono hsub1 hh, hbl, hde, hcl.mono hsub1, hsc⟩
      · obtain ⟨raw, c, ent, hsz, hh, hbl, hde, hcl, hsc⟩ := htail thm hrest
        exact ⟨raw, c, ent, hsz, Claim.hashed_mono hsub2 hh, hbl, hde, hcl.mono hsub2, hsc⟩

private theorem validate_role_wf_op_scans_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {g : Nat} {ro : Ix.Kernel.Role}
    (hg33 : 33 ≤ g) (hg40 : g ≤ 40) (hr : ro ∈ roleGroup g)
    (hv : RoleVal.ValidateRoleIn calls bAddr t g ro) :
    (∃ (a : _root_.Address) (entered : List _root_.Address),
      t.addressOf? ro = some a ∧ a ∈ entered ∧
      ScanClosedExtOg calls t (RoleVal.ScanStopsAt t 33 (RoleVal.groupNeededRoles g)) entered) ∧
    (∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm a : _root_.Address),
      t.addressOf? ro = some a → (ro, arr) ∈ t.evidence.toList →
      Ix.Kernel.Evidence.proof thm ∈ arr.toList →
      ∃ (rawBytes : ByteArray) (c : Ixon.Constant) (entered : List _root_.Address),
        rawBytes.size < 4294967296 ∧ Hashed calls rawBytes ∧ Address.blake3Pure rawBytes = thm ∧
        Ixon.deConstantExact rawBytes = .ok c ∧
        ScanClosedExtOg calls t (RoleVal.ScanStopsAt t 33 (RoleVal.groupNeededRoles g)) entered ∧
        ∀ j : Nat, (hj : j < c.refs.toList.length) → j ∈ BaseSeams.usedRefIdxs c →
          c.refs.toList[j] ≠ a →
          RoleVal.ScanStopsAt t 33 (RoleVal.groupNeededRoles g) c.refs.toList[j] ∨
          (c.refs.toList[j] ∈ entered ∧ NotOpOg t c.refs.toList[j])) := by
  have hgro : Ix.SpecDigest.groupOf ro = g := groupOf_of_mem_roleGroup_ogc g (by omega) ro hr
  obtain ⟨h2, hp1⟩ := wf_group_role_op_ogc ro (hgro ▸ hg33) (hgro ▸ hg40)
  have hlim33 : RoleVal.groupValLimit g = 33 := by
    unfold RoleVal.groupValLimit
    have h1 : ¬ g < 33 := by omega
    have h2' : g < 41 := by omega
    simp [h1, h2']
  obtain ⟨h, h', x_rc, x_tbl, res, cs, hrc, htbl, ev, hsub⟩ := hv
  rw [hlim33] at hrc
  have hwf : t.wf = true := htbl.1
  let c₀ : Core.Ctx := { E := default, env := default, t := t, lim := none }
  cases Obs.«KernelRoles::validate_role».obs ev with
  | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    rw [h2] at hsk_f
    exact absurd (Aiur.Value.field.inj hsk_f) (by decide)
  | n2 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs236
      ev14 ev47 _ ev80 ev100 _ ev124 ev238 hc279 =>
    obtain ⟨ext_ba, a, ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htbl.toTableRep ev14
    have ext_m111 : Heap.Extends m2 m111 :=
      ev47.heap_extends.trans (ev80.heap_extends.trans
        (ev100.heap_extends.trans ev124.heap_extends))
    match Obs.«KernelRoles::validate_op».obs ev238 with
    | .other (heq575 := hbad) .. => exact (zero_ne_one (Aiur.Value.field.inj hbad)).elim
    | .Defn (m2 := rawHeap) (m200 := m102_op) (m209 := m111_op) (m260 := m162)
        (m391 := m_sg2) (cs393 := cs_sg2) (v399 := v191) (m400 := m192)
        (m463 := m255) (cs486 := cs278)
        (ev14 := rawLoad) (sg207 := sg109) (ev242 := ev144) (ev221 := ev123)
        (ev272 := ev174) (sg398 := sg2) (ev412 := ev204) (ev453 := ev245)
        (ev473 := ev265) (heq482 := heq274) (ev488 := ev280) (hc544 := hc320) .. =>
      have ext_safe : Heap.Extends rawHeap m102_op := by
        cases sg109 with
        | Safe _ _ he64 _ => rw [he64]
        | other _ heq95 _ _ _ => exact absurd (Aiur.Value.field.inj heq95) zero_ne_one
      have ext_w : Heap.Extends m111 m111_op :=
        rawLoad.heap_extends.trans (ext_safe.trans (ev144.heap_extends.trans ev123.heap_extends))
      have ext_162 : Heap.Extends h m162 :=
        ext_ba.trans (ext_m111.trans (ext_w.trans ev174.heap_extends))
      have ha_162 : BaseSeams.addr m162 v1 a :=
        BaseSeams.addr_mono (ext_m111.trans (ext_w.trans ev174.heap_extends)) ha_m2
      have hrc_162 := hrc.mono ext_162
      have htbl_162 := htbl.mono ext_162
      have hscan_bound : Heap.Extends m162 m_sg2 ∧
          ∃ entered : List _root_.Address, a ∈ entered ∧
            ScanClosedExtOg calls t (RoleVal.ScanStopsAt t 33 (RoleVal.groupNeededRoles g)) entered := by
        cases sg2 with
        | other _ _ _ ev_p hne_p _ _ _ =>
          exact absurd (BindingAux.op_evidence_is_proof_val hp1 ev_p).1 hne_p
        | n1 m290 _ cs319 v323 v324 m334 _ m354 _ ev_p ev_lim ev_needs ev_scan hc_sg2 =>
          obtain ⟨-, hm290⟩ := BindingAux.op_evidence_is_proof_val hp1 ev_p
          subst hm290
          obtain ⟨rfl, rfl⟩ := Claim.role_ctx_limit_spec hrc_162 ev_lim
          obtain ⟨ext_gn, hneeds⟩ := op_group_needs_bounded_spec_ogc ev_needs
          rw [hgro] at hneeds
          have seam := op_order_scan_step_ext_ogc t bAddr 33 (RoleVal.groupNeededRoles g)
            x_tbl v324 m354 (by decide) (htbl_162.mono ext_gn) hneeds
          obtain ⟨entered, hmem, hcl⟩ :=
            op_order_scan_refs_ext_spec_ogc seam (Heap.Extends.refl _)
              (BaseSeams.addr_mono ext_gn ha_162) ev_scan
          have hsub_sc : ∀ cl ∈ cs319, cl ∈ calls := fun cl hm =>
            hsub cl (by rw [hc279]; simp [show cl ∈ cs236 by
              rw [hc320]; simp [show cl ∈ cs_sg2 by rw [hc_sg2]; simp [hm]]])
          exact ⟨ext_gn.trans ev_scan.heap_extends, entered, hmem, hcl.mono hsub_sc⟩
      obtain ⟨ext_sg2, entered₀, hmem₀, hcl₀⟩ := hscan_bound
      refine ⟨⟨a, entered₀, had, hmem₀, hcl₀⟩, ?_⟩
      have htbl_sg2 : Core.TableRep c₀.t m_sg2 x_tbl := (htbl_162.mono ext_sg2).toTableRep
      obtain ⟨es, hlist_m192, hes⟩ :=
        Core.role_evidence_step (ScopedCtx.unrestricted c₀) ev204 x_tbl ro rfl htbl_sg2
      obtain ⟨rfl, rfl⟩ := evList_length_scan_ogc ev245 hlist_m192
      obtain ⟨rfl, k, hk0, hk10, rfl⟩ := RoleVal.op_equation_count_pos h2 ev265
      obtain ⟨arr₀, hmem_ev₀, harr_eq⟩ := nonempty_evidence_scan_ogc hk0 hk10 hes heq274
      have e_255 : Heap.Extends m162 m255 := ext_sg2.trans ev204.heap_extends
      obtain ⟨_, hprfs⟩ :=
        validate_op_equations_scan_ogc (by decide) (hrc_162.mono e_255) (htbl_162.mono e_255)
          (BaseSeams.addr_mono e_255 ha_162) hlist_m192 ev280
      have hsub_ev : ∀ cl ∈ cs278, cl ∈ calls := fun cl hm =>
        hsub cl (by rw [hc279]; simp [show cl ∈ cs236 by rw [hc320]; simp [hm]])
      intro arr thm a' had' hm hthm
      have ha_eq : a' = a := Option.some.inj (had'.symm.trans had)
      subst ha_eq
      have harr : arr = arr₀ := RoleVal.evidence_eq_of_wf hwf hm hmem_ev₀
      subst harr
      rw [harr_eq] at hthm
      obtain ⟨raw, c, ent, hsz, hh, hbl, hde, hcl, hsc⟩ := hprfs thm hthm
      rw [hgro] at hcl hsc
      exact ⟨raw, c, ent, hsz, Claim.hashed_mono hsub_ev hh, hbl, hde, hcl.mono hsub_ev, hsc⟩

private theorem roleBound_notBlock_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} (hS : LoadedReads.RunStore calls E₀)
    {ro : Ix.Kernel.Role} (hv : RoleVal.ValidateRoleIn calls bAddr t (Ix.SpecDigest.groupOf ro) ro)
    {a : _root_.Address} (had : t.addressOf? ro = some a)
    {c : Ixon.Constant} (hc : recordOf E₀ a = some c) : ¬ IsBlock c := by
  obtain ⟨h, h', x_rc, x_tbl, res, cs, -, htbl, ev, hsub⟩ := hv
  have hgo : ∀ {v1 p39 : SV} {m2 m32 : Heap F} {cs12 cs45 : List (Call F)},
      ObsFn Obs.W "KernelRoles::role_bound_addr" [x_tbl, .field (Core.roleNum ro)] h v1 m2 cs12 →
      ObsFn Obs.W "Ingress::get_ci" [v1] m2 p39 m32 cs45 →
      (∀ cl ∈ cs45, cl ∈ calls) → ¬ IsBlock c := by
    intro v1 p39 m2 m32 cs12 cs45 ev14 ev47 hsub45
    obtain ⟨-, a', ⟨ab, hab, rfl⟩, had'⟩ := RoleVal.role_bound_addr_uncond htbl.toTableRep ev14
    have ea : ixAddr ab = a := Option.some.inj (had'.symm.trans had)
    rw [← ea] at hc
    obtain ⟨raw, c', -, hh, hba, hde, -, hhead⟩ := Claim.get_ci_head hab ev47
    have hcc : c' = c := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hc)
      (Core.hashed_mono hsub45 hh) hba hde
    subst c'
    intro ⟨ms, hms⟩
    exact hhead.notMuts ms hms
  match Obs.«KernelRoles::validate_role».obs ev with
  | .n0 (cs45 := cs45) (ev14 := ev14) (ev47 := ev47) (hc183 := hcs) ..
  | .n1 (cs45 := cs45) (ev14 := ev14) (ev47 := ev47) (hc227 := hcs) ..
  | .n2 (cs45 := cs45) (ev14 := ev14) (ev47 := ev47) (hc279 := hcs) ..
  | .n3 (cs45 := cs45) (ev14 := ev14) (ev47 := ev47) (hc323 := hcs) ..
  | .n6 (cs45 := cs45) (ev14 := ev14) (ev47 := ev47) (hc_bckspavr := hcs) ..
  | .n4 (cs45 := cs45) (ev14 := ev14) (ev47 := ev47) (hc367 := hcs) ..
  | .n5 (cs45 := cs45) (ev14 := ev14) (ev47 := ev47) (hc419 := hcs) .. =>
    exact hgo ev14 ev47 (fun cl hm => hsub cl (by rw [hcs]; simp [hm]))

private theorem notOp_opEarlier_ogc {t : RoleTable} {g : Nat} {y : _root_.Address}
    (h : NotOpOg t y) : OpEarlierOg t g y :=
  fun ro had hop => (h ro had ((specKind_two_iff_op_ogc ro).mpr hop)).elim

private theorem scanStopsAt_opEarlier_ogc {t : RoleTable} (hwf : t.wf = true)
    {g : Nat} (hg33 : 33 ≤ g) {y : _root_.Address}
    (h : RoleVal.ScanStopsAt t 33 (RoleVal.groupNeededRoles g) y) : OpEarlierOg t g y := by
  intro ro had hop
  rcases h.operation hwf had ((specKind_two_iff_op_ogc ro).mpr hop) (fun _ _ => addressOf_role_inj_ogc hwf) with hlt | hmem
  · omega
  · exact RoleVal.groupNeeds_groupOf_lt hmem

private theorem scanStopsAt_alreadyStored_or_inert_ogc {t : RoleTable}
    {g : Nat} (hg33 : 33 ≤ g) (hg40 : g ≤ 40) {y : _root_.Address}
    (h : RoleVal.ScanStopsAt t 33 (RoleVal.groupNeededRoles g) y)
    (hns : ¬ OrdinaryAlreadyStoredRole t g y) :
    ∃ ro : Ix.Kernel.Role, t.addressOf? ro = some y ∧ ro.inert = true := by
  have hlim : RoleVal.groupValLimit g = 33 := by
    unfold RoleVal.groupValLimit
    have h1 : ¬ g < 33 := by omega
    have h2 : g < 41 := by omega
    simp [h1, h2]
  obtain ⟨ro, had, hcase⟩ := h
  rcases hcase with ⟨hk2, hlt | hmem⟩ | ⟨hnk2, hlt, hnUnw⟩
  · exfalso; exact hns (Or.inr (Or.inr ⟨ro, had, hk2, by omega⟩))
  · exfalso; exact hns (Or.inr (Or.inr ⟨ro, had, hk2, RoleVal.groupNeeds_groupOf_lt hmem⟩))
  · rcases RoleVal.inForce_block_cases ro hlt with hwb | haw | hq | hk3 | hk4 | hunw
    · exfalso
      apply hns; left
      refine ⟨ro, had, Or.inl ⟨by rw [Claim.walkedRole_eq_roleWalksBound]; exact hwb, fun n hn => ?_⟩⟩
      cases Option.some.inj hn; rw [hlim]; exact hlt
    · exfalso; exact hns (Or.inr (Or.inl ⟨ro, had, by rw [hlim]; exact hlt, Or.inl haw⟩))
    · exfalso; exact hns (Or.inr (Or.inl ⟨ro, had, by rw [hlim]; exact hlt, Or.inr (Or.inr hq)⟩))
    · exfalso
      exact hns (Or.inr (Or.inl ⟨ro, had, by rw [hlim]; exact hlt,
        Or.inr (Or.inl ((RoleVal.specKind_three_iff ro).mp hk3))⟩))
    · exact ⟨ro, had, specKind_four_inert_ogc ro hk4⟩
    · exfalso
      obtain ⟨_, hk1, hawf⟩ := (RoleVal.unwalkedAnchorsInForce_iff ro).mp hunw
      exact hnUnw ⟨hk1, hawf⟩

private theorem specKind_five_ge46_ogc (r : Ix.Kernel.Role) :
    RoleVal.roleSpecKindNat r = 5 → 46 ≤ Ix.SpecDigest.groupOf r := by
  cases r <;> decide

private theorem constAddrOf_walkBlock_rec_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    {g : Nat} {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    (hw : OrdinaryGroupWalked calls bAddr t E₀ g recs)
    {B a : _root_.Address} {cb c : Ixon.Constant}
    (hB : OrdinaryGroupReach t E₀ g B) (hcb : recordOf E₀ B = some cb) (hblk : IsBlock cb)
    (hca : ConstAddrOf B cb a) (hc : recordOf E₀ a = some c) :
    IsProj c ∧ Ix.Cert.ownerOf a c = B ∧ (∀ (i : Nat) x, c.refs[i]? = some x → False) := by
  obtain ⟨rY, -, hrYa⟩ := hB.listed hH hw
  have hrecY := topRec_recordOf_og hH rY; rw [hrYa] at hrecY
  have ecY : cb = rY.c := Option.some.inj (hcb.symm.trans hrecY)
  rcases hca with ⟨_, hsb⟩ | ⟨ms, i, m, hms, hm, hEq | ⟨ind, j, rfl, hj, hEq⟩⟩
  · obtain ⟨ms0, hms0⟩ := hblk
    rcases hsb with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hms0] at h; cases h)
  · have hrecM := (topRec_block_members_og hS hH rY (ecY ▸ hms) hm).1
    rw [hrYa, ← hEq] at hrecM
    have ec : c = memberProjection B i m := Option.some.inj (hc.symm.trans hrecM)
    subst ec
    cases m <;> simp [memberProjection, IsProj, Ix.Cert.ownerOf]
  · have hrecM := (topRec_block_members_og hS hH rY (ecY ▸ hms) hm).2 ind j rfl hj
    rw [hrYa, ← hEq] at hrecM
    have ec : c = constructorProjection B i j := Option.some.inj (hc.symm.trans hrecM)
    subst ec
    simp [constructorProjection, IsProj, Ix.Cert.ownerOf]

private theorem constAddrOf_payBlock_rec_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hP : OrdinaryPayloadFacts calls bAddr t E₀)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    {B a : _root_.Address} {cb c : Ixon.Constant}
    (hB : OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g B)
    (hcb : recordOf E₀ B = some cb) (hblk : IsBlock cb)
    (hca : ConstAddrOf B cb a) (hc : recordOf E₀ a = some c) :
    IsProj c ∧ Ix.Cert.ownerOf a c = B ∧ (∀ (i : Nat) x, c.refs[i]? = some x → False) := by
  rcases hca with ⟨_, hsb⟩ | ⟨ms, i, m, hms, hm, hEq | ⟨ind, j, rfl, hj, hEq⟩⟩
  · obtain ⟨ms0, hms0⟩ := hblk
    rcases hsb with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> (rw [hms0] at h; cases h)
  · have hrecM := (hP.blockMembers g hg6 hg B cb ms hB hcb hms i m hm).1
    rw [← hEq] at hrecM
    have ec : c = memberProjection B i m := Option.some.inj (hc.symm.trans hrecM)
    subst ec
    cases m <;> simp [memberProjection, IsProj, Ix.Cert.ownerOf]
  · have hrecM := (hP.blockMembers g hg6 hg B cb ms hB hcb hms i (.indc ind) hm).2 ind j rfl hj
    rw [← hEq] at hrecM
    have ec : c = constructorProjection B i j := Option.some.inj (hc.symm.trans hrecM)
    subst ec
    simp [constructorProjection, IsProj, Ix.Cert.ownerOf]

private theorem groupReach_in_scan_wf_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (htwf : t.wf = true)
    (hvalAll : ∀ k, k < 80 → ∀ r ∈ RoleVal.groupRoles k, RoleVal.ValidateRoleIn calls bAddr t k r)
    {g : Nat} (hg33 : 33 ≤ g) (hg40 : g ≤ 40)
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    (hw : OrdinaryGroupWalked calls bAddr t E₀ g recs)
    {x : _root_.Address} (hx : OrdinaryGroupReach t E₀ g x) :
    ∃ entered : List _root_.Address, x ∈ entered ∧
      ScanClosedExtOg calls t (RoleVal.ScanStopsAt t 33 (RoleVal.groupNeededRoles g)) entered := by
  have hvalG : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r := by
    rw [roleGroup_eq_groupRoles_ogc g (by omega)]; exact hvalAll g (by omega)
  induction hx with
  | @root r a hr hwk had =>
    obtain ⟨⟨a', ent, had', hmem, hcl⟩, -⟩ := validate_role_wf_op_scans_ogc hg33 hg40 hr (hvalG r hr)
    have ea : a' = a := Option.some.inj (had'.symm.trans had)
    subst ea
    exact ⟨ent, hmem, hcl⟩
  | @axiomRef r _ _ hr hs _ _ _ =>
    exfalso
    have hlt := stdAxiom_group_lt_33_ogc r hs
    rw [groupOf_of_mem_roleGroup_ogc g (by omega) r hr] at hlt
    omega
  | @ref a y ha hu hns ih =>
    obtain ⟨ent, hmem, hcl⟩ := ih
    obtain ⟨raw, c, hsz, hh, hbl, hde, hdeE, -, -, hrefs⟩ := hcl a hmem
    have hrec : recordOf E₀ a = some c := by
      rw [← hbl]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
    obtain ⟨c', i, hc', hi, hy⟩ := hu
    have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
    subst ec
    obtain ⟨hlt, hye⟩ := Array.getElem?_eq_some_iff.mp hy
    have hlt' : i < c'.refs.toList.length := by simpa using hlt
    have hyl : c'.refs.toList[i]'hlt' = y := by simpa using hye
    rcases hrefs i hlt' (by rw [Assembly.usedRefIdxs_eq]; exact hi) with hstop | ⟨hyent, -⟩
    · rw [hyl] at hstop
      obtain ⟨ro, had, hin⟩ := scanStopsAt_alreadyStored_or_inert_ogc hg33 hg40 hstop hns
      exact (ordinaryGroupReach_notInert hS hH hvalAll htwf (by omega) hw
        (OrdinaryGroupReach.ref ha ⟨c', i, hc', hi, hy⟩ hns) ⟨ro, hin, had⟩).elim
    · rw [hyl] at hyent; exact ⟨ent, hyent, hcl⟩
  | @owner a c ha hc hp ih =>
    obtain ⟨ent, hmem, hcl⟩ := ih
    obtain ⟨raw, c', hsz, hh, hbl, hde, hdeE, -, hown, -⟩ := hcl a hmem
    have hrec : recordOf E₀ a = some c' := by
      rw [← hbl]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
    have ec : c' = c := Option.some.inj (hrec.symm.trans hc)
    subst c'
    rcases hown with hstop | ⟨hent, -⟩ | ⟨hnp, -⟩
    · exfalso
      obtain ⟨ro, had, -⟩ := hstop
      obtain ⟨y, hy, hya⟩ := ha.listed hH hw
      have hyc : y.c = c := by
        have h1 := topRec_recordOf_og hH y; rw [hya, hc] at h1; exact (Option.some.inj h1).symm
      obtain ⟨cb, hcb, hca⟩ := topRec_proj_member_og hS hH y (hyc ▸ hp)
      rw [hya, hyc] at hcb hca
      have hblk : IsBlock cb := by
        rcases hca with ⟨hBa, hsb⟩ | ⟨ms, _, _, hms, -, -⟩
        · rw [← hBa, hc] at hcb; exact (standalone_not_proj (Option.some.inj hcb ▸ hsb) hp).elim
        · exact ⟨ms, hms⟩
      exact roleBound_notBlock_ogc hS
        (hvalAll _ (groupOf_lt_80_ogc ro) ro (role_mem_groupRoles_ogc ro)) had hcb hblk
    · exact ⟨ent, hent, hcl⟩
    · exact (hnp hp).elim
  | @evidenceRef r arr thm y hr hm hthm hu hne hns =>
    obtain ⟨-, hcert⟩ := validate_role_wf_op_scans_ogc hg33 hg40 hr (hvalG r hr)
    obtain ⟨a₀, had₀, -⟩ := validateRole_walks_ogc (hvalG r hr)
    obtain ⟨raw, c, ent, hsz, hh, hbl, hdeE, hcl, hsc⟩ := hcert arr thm a₀ had₀ hm hthm
    have hrec : recordOf E₀ thm = some c := by
      rw [← hbl]
      exact Claim.recordOf_hashed hS hH hh hsz (Ingress.deConstant_of_deConstantExact hdeE) hdeE
    obtain ⟨c', i, hc', hi, hy⟩ := hu
    have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
    subst ec
    obtain ⟨hlt, hye⟩ := Array.getElem?_eq_some_iff.mp hy
    have hlt' : i < c'.refs.toList.length := by simpa using hlt
    have hyl : c'.refs.toList[i]'hlt' = y := by simpa using hye
    have hne' : c'.refs.toList[i]'hlt' ≠ a₀ := by rw [hyl]; intro e; exact hne (by rw [e]; exact had₀)
    rcases hsc i hlt' (by rw [Assembly.usedRefIdxs_eq]; exact hi) hne' with hstop | ⟨hyent, -⟩
    · rw [hyl] at hstop
      obtain ⟨ro, had, hin⟩ := scanStopsAt_alreadyStored_or_inert_ogc hg33 hg40 hstop hns
      exact (ordinaryGroupReach_notInert hS hH hvalAll htwf (by omega) hw
        (OrdinaryGroupReach.evidenceRef hr hm hthm ⟨c', i, hc', hi, hy⟩ hne hns) ⟨ro, hin, had⟩).elim
    · rw [hyl] at hyent; exact ⟨ent, hyent, hcl⟩
  | @eqnsProof r _ _ hr h5 _ _ =>
    have hgr := groupOf_of_mem_roleGroup_ogc g (by omega) r hr
    have h46 := specKind_five_ge46_ogc r h5
    omega
  | @eqnsAnchor r _ _ hr h5 _ _ =>
    have hgr := groupOf_of_mem_roleGroup_ogc g (by omega) r hr
    have h46 := specKind_five_ge46_ogc r h5
    omega

private theorem walkStepsOrdered_wf_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (htwf : t.wf = true)
    (hvalAll : ∀ k, k < 80 → ∀ r ∈ RoleVal.groupRoles k, RoleVal.ValidateRoleIn calls bAddr t k r)
    {g : Nat} (hg33 : 33 ≤ g) (hg40 : g ≤ 40) : WalkStepsOrderedOg t E₀ g := by
  have hvalG : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r := by
    rw [roleGroup_eq_groupRoles_ogc g (by omega)]; exact hvalAll g (by omega)
  obtain ⟨recs, hw⟩ := ordinaryGroupWalked_exists hH (by omega) (hvalAll g (by omega))
  refine ⟨fun x y hx hu _ => ?_, fun r hr arr thm y hm hthm hu hne _ => ?_⟩
  · obtain ⟨ent, hmem, hcl⟩ := groupReach_in_scan_wf_ogc hS hH htwf hvalAll hg33 hg40 hw hx
    obtain ⟨raw, c, hsz, hh, hbl, hde, hdeE, -, -, hrefs⟩ := hcl x hmem
    have hrec : recordOf E₀ x = some c := by
      rw [← hbl]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
    obtain ⟨c', i, hc', hi, hy⟩ := hu
    have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
    subst ec
    obtain ⟨hlt, hye⟩ := Array.getElem?_eq_some_iff.mp hy
    have hlt' : i < c'.refs.toList.length := by simpa using hlt
    have hyl : c'.refs.toList[i]'hlt' = y := by simpa using hye
    rcases hrefs i hlt' (by rw [Assembly.usedRefIdxs_eq]; exact hi) with hstop | ⟨-, hno⟩
    · rw [hyl] at hstop; exact scanStopsAt_opEarlier_ogc htwf hg33 hstop
    · rw [hyl] at hno; exact notOp_opEarlier_ogc hno
  · obtain ⟨-, hcert⟩ := validate_role_wf_op_scans_ogc hg33 hg40 hr (hvalG r hr)
    obtain ⟨a₀, had₀, -⟩ := validateRole_walks_ogc (hvalG r hr)
    obtain ⟨raw, c, ent, hsz, hh, hbl, hdeE, -, hsc⟩ := hcert arr thm a₀ had₀ hm hthm
    have hrec : recordOf E₀ thm = some c := by
      rw [← hbl]
      exact Claim.recordOf_hashed hS hH hh hsz (Ingress.deConstant_of_deConstantExact hdeE) hdeE
    obtain ⟨c', i, hc', hi, hy⟩ := hu
    have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
    subst ec
    obtain ⟨hlt, hye⟩ := Array.getElem?_eq_some_iff.mp hy
    have hlt' : i < c'.refs.toList.length := by simpa using hlt
    have hyl : c'.refs.toList[i]'hlt' = y := by simpa using hye
    have hne' : c'.refs.toList[i]'hlt' ≠ a₀ := by rw [hyl]; intro e; exact hne (by rw [e]; exact had₀)
    rcases hsc i hlt' (by rw [Assembly.usedRefIdxs_eq]; exact hi) hne' with hstop | ⟨-, hno⟩
    · rw [hyl] at hstop; exact scanStopsAt_opEarlier_ogc htwf hg33 hstop
    · rw [hyl] at hno; exact notOp_opEarlier_ogc hno

private theorem ordinaryPayReach_empty_wf_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs) (htwf : t.wf = true)
    {g : Nat} (hg33 : 33 ≤ g) (hg40 : g ≤ 40) :
    ∀ x, ¬ OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g x := by
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  obtain ⟨recs, hw⟩ := ordinaryGroupWalked_exists hH (by omega) (hrun.validated g (by omega))
  have hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls := hrun.collisionFree.noCollision
  intro x hx
  induction hx with
  | @payload B a hB hpay =>
    have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hpay
    obtain ⟨cb, ms, _, _, _, _, _, _, hcbE, hmsB, -⟩ :=
      checkFamilyCallAt_ind0_motiveCarrier0 hS hH hrun.bounded hcf
    obtain ⟨rc, blk, recBlk, out, h0, h1, csFam, own, recA, _, _, hown, hBeq, _, _, hcfMem, _, _, _⟩ := hcf
    obtain ⟨rMod, mMod, mMod', csMod, evMod, hneMod, hbMod, hsubMod⟩ :=
      hrun.famModeled rc blk recBlk h0 own hcfMem hown
    have hrouteTrue : Route.blockRoute E₀ B = some true :=
      blockRoute_true_of_modeledObs_ogc hnoCol hrun.bounded hH evMod hneMod hsubMod hbMod hBeq
    obtain ⟨ent, hmem, hcl⟩ := groupReach_in_scan_wf_ogc hS hH htwf hrun.validated hg33 hg40 hw hB
    obtain ⟨raw, c, hsz, hh, hbl, hde, hdeE, hnm, -, -⟩ := hcl B hmem
    have hrec : recordOf E₀ B = some c := by
      rw [← hbl]; exact Claim.recordOf_hashed hS hH hh hsz hde hdeE
    have ec : c = cb := Option.some.inj (hrec.symm.trans hcbE)
    subst ec
    obtain ⟨bp, hm0, hm1, cs0, b0, ev0, hsub0, hb0, hix0⟩ := hnm ms hmsB
    exact hmodeled_of_blockRoute_true_ogc (b₀ := own) (hBeq.symm ▸ hrouteTrue)
      bp hm0 hm1 cs0 b0 ev0 (fun hc => hnoCol (Core.collision_mono hsub0 hc))
      (Core.bounded_sub hsub0 hrun.bounded) hb0 (hix0.trans hBeq.symm)
  | payloadOf _ _ ih => exact ih
  | ref _ _ _ ih => exact ih
  | owner _ _ _ ih => exact ih

private theorem walkStepsOrdered_all_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs) (htwf : t.wf = true)
    {g : Nat} (hg : g < 80) : WalkStepsOrderedOg t E₀ g := by
  by_cases hreg : g < 33 ∨ 41 ≤ g
  · exact walkStepsOrdered_nonWf_ogc hrun.collisionFree.runStore hrun.collisionFree.hashedStored hg
      (by rw [roleGroup_eq_groupRoles_ogc g hg]; exact hrun.validated g hg) hreg
  · exact walkStepsOrdered_wf_ogc hrun.collisionFree.runStore hrun.collisionFree.hashedStored htwf
      hrun.validated (by omega) (by omega)

private theorem ordinaryPayReach_opEarlier_all_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs) (htwf : t.wf = true)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    {x : _root_.Address} (hpr : OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g x) :
    OpEarlierOg t g x := by
  by_cases h33 : g < 33
  · exact ordinaryPayReach_opEarlier_lt33_ogc hrun hg6 h33 hpr
  · by_cases h40 : g ≤ 40
    · exact (ordinaryPayReach_empty_wf_ogc hrun htwf (by omega) h40 x hpr).elim
    · exact opEarlier_of_late_ogc (by omega)

private theorem stdAxiom_not_inert_ogc (r : Ix.Kernel.Role) (h : r ∈ standardAxioms) :
    r.inert = false := by
  cases r <;> first | rfl | exact absurd h (by decide)

private theorem stdAxiom_not_basisRole_ogc (r : Ix.Kernel.Role) (h : r ∈ standardAxioms) :
    r ∉ TableInhabit.basisRoleOrder := by
  cases r <;> first | exact absurd h (by decide) | decide

private theorem basisRows_axiom_bound_ogc :
    basisRows.all (fun p =>
      match p.2.info with
      | .axio _ => TableInhabit.basisRoleOrder.any
          (fun r => RoleVal.committedDefaultRoleTable.addressOf? r == some p.1)
      | _ => true) = true := by
  decide +kernel

private theorem stdAxiom_unreached_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hax : OrdinaryAxiomRolesDeclared t E₀) (htwf : t.wf = true)
    {g : Nat} {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    (hw : OrdinaryGroupWalked calls bAddr t E₀ g recs)
    {r : Ix.Kernel.Role} (hg : g ≤ Ix.SpecDigest.groupOf r)
    (hs : r ∈ standardAxioms) {a : _root_.Address}
    (had : t.addressOf? r = some a) (h : OrdinaryGroupReach t E₀ g a) : False := by
  obtain ⟨y, hy, hya⟩ := h.listed hH hw
  obtain ⟨c, ax, hc, hi, hsafe⟩ := hax r hs a had
  have hyc : y.c = c := by
    have h1 := topRec_recordOf_og hH y; rw [hya, hc] at h1; exact (Option.some.inj h1).symm
  have hchk : Claim.CheckedLimAt calls bAddr t a (some (RoleVal.groupValLimit g)) := by
    rcases y.hchecked with ⟨ms, hms, -⟩ | hck
    · rw [hyc, hi] at hms; cases hms
    · rw [hya] at hck; exact hck
  have hl : InLogic c := by simpa only [InLogic, hi] using hsafe
  obtain ⟨ro, hb', hcase⟩ :=
    Claim.checkedLimAt_standing_role hS hc hl (Or.inl ⟨ax, hi⟩) hchk
  have e : ro = r := addressOf_role_inj_ogc htwf hb' had
  subst e
  rcases hcase with ⟨_, hlt, _⟩ | ⟨⟨q, hq⟩, _⟩
  · have h1 := hlt (RoleVal.groupValLimit g) rfl
    have h2 := roleVal_groupValLimit_le_ogc g
    omega
  · rw [hi] at hq; cases hq

private theorem stdAxiom_not_storedBelow_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs) (htwf : t.wf = true)
    {r : Ix.Kernel.Role} (hs : r ∈ standardAxioms) {a : _root_.Address}
    (had : t.addressOf? r = some a) {g : Nat} (hg : g ≤ Ix.SpecDigest.groupOf r) :
    ¬ OrdinaryStoredBelow calls bAddr t E₀ g a := by
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hax := ordinaryAxiomRolesDeclared_of_validated hH hrun.validated
  have hP := ordinaryPayloadFacts_of_run hrun
  obtain ⟨c, ax, hc, hi, -⟩ := hax r hs a had
  have hbasis : ¬ (basisStore.consts.get? a).isSome = true := by
    intro hbas
    obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp hbas
    obtain ⟨c₀, hmem, -⟩ := StoreInhabit.store_get?_inv hlc
    have hE₀ : recordOf E₀ a = some c₀ := by
      have hbm := StoreInhabit.store_record_of_mem hmem
      unfold recordOf at hbm ⊢
      rw [hlc] at hbm
      rw [hrun.basisLoaded a lc hlc]
      exact hbm
    have e : c₀ = c := Option.some.inj (hE₀.symm.trans hc)
    have hall := List.all_eq_true.mp basisRows_axiom_bound_ogc (a, c₀) hmem
    rw [e] at hall
    simp only [hi, List.any_eq_true, beq_iff_eq] at hall
    obtain ⟨r', hr', hb'⟩ := hall
    have had' : t.addressOf? r' = some a := by
      obtain ⟨b₀, t₀, hdef, hadm, heq⟩ := hrun.preludePinned
      have hroPre : r' ∈ IxVM.Consistency.preludeRoles := by
        cases r' <;> first | decide | exact absurd hr' (by decide)
      rw [heq r' hroPre, RoleVal.admitBinding_committedDefault hdef hadm]
      exact hb'
    have e' : r = r' := addressOf_role_inj_ogc htwf had had'
    rw [← e'] at hr'
    exact stdAxiom_not_basisRole_ogc r hs hr'
  have key : ∀ k, 6 ≤ k → k < Ix.SpecDigest.groupOf r →
      ¬ OrdinaryGroupAdds calls bAddr t E₀ k a := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk6 hkr hadd
      have hk80 : k < 80 := Nat.lt_trans hkr (groupOf_lt_80_ogc r)
      obtain ⟨recs, hw⟩ := ordinaryGroupWalked_exists hH hk80 (hrun.validated k hk80)
      rcases hadd with (hra | ⟨B, cb, hB, hcb, hblk, hca⟩ | ⟨ro, hro, -, hadx⟩) | hpay
      · exact stdAxiom_unreached_ogc hS hH hax htwf hw (Nat.le_of_lt hkr) hs had hra
      · have hp := (constAddrOf_walkBlock_rec_ogc hS hH hw hB hcb hblk hca hc).1
        exact standalone_not_proj (Or.inr (Or.inr (Or.inl ⟨ax, hi⟩))) hp
      · have e : ro = r := addressOf_role_inj_ogc htwf hadx had
        rw [e] at hro
        rw [groupOf_of_mem_roleGroup_ogc k hk80 r hro] at hkr
        exact Nat.lt_irrefl k hkr
      · rcases hpay with hpr | ⟨B, cb, hB, hcb, hblk, hca⟩
        · have hnot : ¬ OrdinaryStoredBelow calls bAddr t E₀ k a := by
            rintro (hbas | ⟨j, hj6, hjk, hj⟩)
            · exact hbasis hbas
            · exact ih j hjk hj6 (by omega) hj
          have hnew : GroupNew (ordinaryGroupStore' calls bAddr t E₀ k)
              (ordinaryGroupStore' calls bAddr t E₀ (k + 1)) a := by
            refine ⟨?_, ?_⟩
            · rw [(ordinaryGroupStore'_recordOf hrun.basisLoaded (Nat.le_succ_of_le hk6)).mpr
                ⟨Or.inr ⟨k, hk6, Nat.lt_succ_self k, Or.inr (Or.inl hpr)⟩, hc⟩]; rfl
            · cases h : recordOf (ordinaryGroupStore' calls bAddr t E₀ k) a with
              | none => rfl
              | some c' => exact absurd ((ordinaryGroupStore'_recordOf hrun.basisLoaded hk6).mp h).1 hnot
          exact hP.notAxiomLike k hk6 hk80 a c hpr hnew hc (Or.inl ⟨ax, hi⟩)
        · have hp := (constAddrOf_payBlock_rec_ogc hP hk6 hk80 hB hcb hblk hca hc).1
          exact standalone_not_proj (Or.inr (Or.inr (Or.inl ⟨ax, hi⟩))) hp
  rintro (hbas | ⟨k, hk6, hkg, hadd⟩)
  · exact hbasis hbas
  · exact key k hk6 (by omega) hadd

private theorem new_ordinaryGroupStore'_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg6 : 6 ≤ g) {a : _root_.Address}
    (hnew : GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
      (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a) :
    ∃ c, recordOf E₀ a = some c ∧
      OrdinaryGroupAdds calls bAddr t E₀ g a ∧
      ¬ OrdinaryStoredBelow calls bAddr t E₀ g a := by
  obtain ⟨c, hc1⟩ := Option.isSome_iff_exists.mp hnew.1
  obtain ⟨hs1, hE⟩ := (ordinaryGroupStore'_recordOf hb (Nat.le_succ_of_le hg6)).mp hc1
  have hnot : ¬ OrdinaryStoredBelow calls bAddr t E₀ g a := by
    intro hs0
    have h0 := (ordinaryGroupStore'_recordOf hb hg6).mpr ⟨hs0, hE⟩
    rw [hnew.2] at h0; cases h0
  rcases hs1 with hbas | ⟨k, hk6, hkg, hadd⟩
  · exact (hnot (Or.inl hbas)).elim
  · by_cases hkg' : k < g
    · exact (hnot (Or.inr ⟨k, hk6, hkg', hadd⟩)).elim
    · have ek : k = g := by omega
      subst ek
      exact ⟨c, hE, hadd, hnot⟩

/-- **Unconditional `opsOwn`**: every new record in group `g` bound to an operation role belongs
to `roleGroup g`. -/
theorem ordinaryGroupStore'_opsOwn_uncond {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs) (htwf : t.wf = true)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80) :
    ∀ a r, GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
        (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a →
      t.addressOf? r = some a → r ∈ RoleOps.opRoles → r ∈ roleGroup g := by
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hax := ordinaryAxiomRolesDeclared_of_validated hH hrun.validated
  have hP := ordinaryPayloadFacts_of_run hrun
  have hvalG : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r := by
    rw [roleGroup_eq_groupRoles_ogc g hg]; exact hrun.validated g hg
  obtain ⟨recs, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
  have hsteps := walkStepsOrdered_all_ogc hrun htwf hg
  intro a r hnew had hop
  obtain ⟨c, hE, hadd, hnot⟩ := new_ordinaryGroupStore'_ogc hrun.basisLoaded hg6 hnew
  obtain ⟨a₁, c₁, d, had₁, hc₁, hd⟩ :=
    validate_role_op_is_defn_ogc hS hH
      (hrun.validated _ (groupOf_lt_80_ogc r) r (role_mem_groupRoles_ogc r)) hop
  have ea : a₁ = a := Option.some.inj (had₁.symm.trans had)
  rw [ea, hE] at hc₁
  have hcd : c.info = .defn d := by rw [Option.some.inj hc₁]; exact hd
  have hearly : Ix.SpecDigest.groupOf r < g → False :=
    fun hlt => hnot (ordinaryStoredBelow_of_op_ogc hop had hlt)
  rcases hadd with (hra | ⟨B, cb, hB, hcb, hblk, hca⟩ | ⟨ro, _, hs, hadx⟩) | hpay
  · rcases ordinaryGroupReach_root_or_earlier_ogc hsteps (axiomSteps_ordered_ogc hS hH hg hvalG) hra with
      ⟨r', hr', had'⟩ | hE' | ⟨x, cx, hx, hcx, hpx, hown⟩ |
      ⟨r', hr', h5, arr, hm, hthm⟩ | ⟨r', hr', h5, ar, har, hadAr⟩
    · rw [addressOf_role_inj_ogc htwf had had']; exact hr'
    · exact (hearly (hE' r had hop)).elim
    · exfalso
      obtain ⟨y, hy, hya⟩ := hx.listed hH hw
      have hyc : y.c = cx := by
        have h1 := topRec_recordOf_og hH y; rw [hya, hcx] at h1; exact (Option.some.inj h1).symm
      obtain ⟨cb, hcb, hca⟩ := topRec_proj_member_og hS hH y (hyc ▸ hpx)
      rw [hya, hyc, hown] at hcb
      have ecb : cb = c := Option.some.inj (hcb.symm.trans hE)
      rcases hca with ⟨hBa, hsb⟩ | ⟨ms, _, _, hms, -, -⟩
      · rw [hya, hyc, hown] at hBa
        have hcx' : cx = c := Option.some.inj (hcx.symm.trans (hBa ▸ hE))
        exact standalone_not_proj (hcx' ▸ ecb ▸ hsb) hpx
      · rw [ecb, hcd] at hms; cases hms
    · exfalso
      have hgr := groupOf_of_mem_roleGroup_ogc g hg r' hr'
      have h46 := specKind_five_ge46_ogc r' h5
      have h40 := (op_group_bounds_ogc hop).2
      exact hearly (by omega)
    · exfalso
      have e : ar = r := addressOf_role_inj_ogc htwf hadAr had
      subst e
      have h1 := eqnsAnchor_specKind_one_ogc r' ar har
      have h2 := (specKind_two_iff_op_ogc ar).mpr hop
      omega
  · exact (standalone_not_proj (Or.inl ⟨d, hcd⟩)
      (constAddrOf_walkBlock_rec_ogc hS hH hw hB hcb hblk hca hE).1).elim
  · exfalso
    obtain ⟨c₂, ax, hc₂, hi, -⟩ := hax ro hs a hadx
    have e : c₂ = c := Option.some.inj (hc₂.symm.trans hE)
    rw [e, hcd] at hi; cases hi
  · rcases hpay with hpr | ⟨B, cb, hB, hcb, hblk, hca⟩
    · exact (hearly (ordinaryPayReach_opEarlier_all_ogc hrun htwf hg6 hg hpr r had hop)).elim
    · exact (standalone_not_proj (Or.inl ⟨d, hcd⟩)
        (constAddrOf_payBlock_rec_ogc hP hg6 hg hB hcb hblk hca hE).1).elim

/-- **Unconditional `unitsLast`**: no record new in group `g`'s admission uses the address of a
role unit of group `g`. -/
theorem ordinaryGroupStore'_unitsLast_uncond {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs) (htwf : t.wf = true)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80) :
    ∀ x a, GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
        (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) x →
      UsedRef (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) x a → ¬ RoleUnitAt t g a := by
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hax := ordinaryAxiomRolesDeclared_of_validated hH hrun.validated
  have hP := ordinaryPayloadFacts_of_run hrun
  have hvalG : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r := by
    rw [roleGroup_eq_groupRoles_ogc g hg]; exact hrun.validated g hg
  obtain ⟨recs, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
  have hsteps := walkStepsOrdered_all_ogc hrun htwf hg
  rintro x a hnew hused ⟨r, hr, had, hkind⟩
  have h6 : 6 ≤ g + 1 := Nat.le_succ_of_le hg6
  obtain ⟨c, hE, hadd, -⟩ := new_ordinaryGroupStore'_ogc hrun.basisLoaded hg6 hnew
  have huE : UsedRef E₀ x a := by
    obtain ⟨c', i, hc', hi, hx⟩ := hused
    exact ⟨c', i, ((ordinaryGroupStore'_recordOf hrun.basisLoaded h6).mp hc').2, hi, hx⟩
  have hgr : Ix.SpecDigest.groupOf r = g := groupOf_of_mem_roleGroup_ogc g hg r hr
  have hns : ¬ OrdinaryAlreadyStoredRole t g a := by
    rintro (⟨r', had', ⟨-, hlt⟩ | ⟨hnone, -⟩⟩ | ⟨r', had', hlt, -⟩ | ⟨r', had', -, hlt⟩)
    · have e : r' = r := addressOf_role_inj_ogc htwf had' had
      subst e
      have h1 := hlt (RoleVal.groupValLimit g) rfl
      have h2 := roleVal_groupValLimit_le_ogc g
      omega
    · cases hnone
    · have e : r' = r := addressOf_role_inj_ogc htwf had' had
      subst e
      have h2 := roleVal_groupValLimit_le_ogc g
      omega
    · have e : r' = r := addressOf_role_inj_ogc htwf had' had
      subst e; omega
  have hnc : ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) a :=
    OrdinaryAlreadyStoredRole.not_covered hns
  have hnotE : OpEarlierOg t g a → r ∈ RoleOps.opRoles → False := fun h hop => by
    have h1 := h r had hop; omega
  have hnotP : r ∈ standardAxioms → OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g a → False :=
    fun hs hpr => by
      obtain ⟨c', ax, hc', hi, -⟩ := hax r hs a had
      have hnot := stdAxiom_not_storedBelow_ogc hrun htwf hs had (Nat.le_of_eq hgr.symm)
      have hnewA : GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
          (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a := by
        refine ⟨?_, ?_⟩
        · rw [(ordinaryGroupStore'_recordOf hrun.basisLoaded h6).mpr
            ⟨Or.inr ⟨g, hg6, Nat.lt_succ_self g, Or.inl (Or.inr (Or.inr ⟨r, hr, hs, had⟩))⟩, hc'⟩]; rfl
        · cases h : recordOf (ordinaryGroupStore' calls bAddr t E₀ g) a with
          | none => rfl
          | some c₀ => exact absurd ((ordinaryGroupStore'_recordOf hrun.basisLoaded hg6).mp h).1 hnot
      exact hP.notAxiomLike g hg6 hg a c' hpr hnewA hc' (Or.inl ⟨ax, hi⟩)
  rcases hadd with (hra | ⟨B, cb, hB, hcb, hblk, hca⟩ | ⟨ro, hro, hs, hadx⟩) | hpay
  · rcases hkind with hop | hs
    · exact hnotE (hsteps.refs x a hra huE hnc) hop
    · exact stdAxiom_unreached_ogc hS hH hax htwf hw (Nat.le_of_eq hgr.symm) hs had
        (OrdinaryGroupReach.ref hra huE hns)
  · obtain ⟨c', idx, hc', _, hx⟩ := huE
    have hnoRef := (constAddrOf_walkBlock_rec_ogc hS hH hw hB hcb hblk hca hc').2.2
    exact hnoRef idx a hx
  · rcases hkind with hop | hs'
    · exact hnotE (axiomSteps_ordered_ogc hS hH hg hvalG ro hro hs x hadx a huE hnc) hop
    · exact stdAxiom_unreached_ogc hS hH hax htwf hw (Nat.le_of_eq hgr.symm) hs' had
        (OrdinaryGroupReach.axiomRef hro hs hadx huE hns)
  · rcases hpay with hpr | ⟨B, cb, hB, hcb, hblk, hca⟩
    · have hpa : OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g a :=
        OrdinaryPayReach.ref hpr huE hns
      rcases hkind with hop | hs
      · exact hnotE (ordinaryPayReach_opEarlier_all_ogc hrun htwf hg6 hg hpa) hop
      · exact hnotP hs hpa
    · obtain ⟨c', idx, hc', _, hx⟩ := huE
      have hnoRef := (constAddrOf_payBlock_rec_ogc hP hg6 hg hB hcb hblk hca hc').2.2
      exact hnoRef idx a hx

/-- **Unconditional `UsedClosed (closureStoreOf t g (Rs g) (Rs (g + 1)))`**: follows immediately
from `UsedClosed (Rs g)`, `UsedClosed (Rs (g + 1))`, and `ordinaryGroupStore'_unitsLast_uncond`. -/
theorem closureStoreOf_usedClosed_uncond {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs) (htwf : t.wf = true)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    (hclR : UsedClosed (Rs g)) (hclR' : UsedClosed (Rs (g + 1))) :
    UsedClosed (closureStoreOf t g (Rs g) (Rs (g + 1))) := by
  have hR : Rs g = ordinaryGroupStore' calls bAddr t E₀ g := hrun.rsDef g
  have hR' : Rs (g + 1) = ordinaryGroupStore' calls bAddr t E₀ (g + 1) := hrun.rsDef (g + 1)
  have hunits := ordinaryGroupStore'_unitsLast_uncond hrun htwf hg6 hg
  have hle : ∀ a c, recordOf (Rs g) a = some c → recordOf (Rs (g + 1)) a = some c := by
    intro a c h
    rw [hR] at h; rw [hR']
    obtain ⟨hs, hE⟩ := (ordinaryGroupStore'_recordOf hrun.basisLoaded hg6).mp h
    exact (ordinaryGroupStore'_recordOf hrun.basisLoaded (Nat.le_succ_of_le hg6)).mpr
      ⟨ordinaryStoredBelow_succ hs, hE⟩
  have hax := ordinaryAxiomRolesDeclared_of_validated hrun.collisionFree.hashedStored hrun.validated
  have hgroupToRoleUnit : ∀ y, GroupRoleUnitAt t g y → RoleUnitAt t g y := by
    rintro y ⟨r, hr, had, hop | hs⟩
    · exact ⟨r, hr, had, Or.inl hop⟩
    · exact ⟨r, hr, had, Or.inr hs⟩
  have hnoBlockOrProjUnit : ∀ y c, GroupRoleUnitAt t g y → recordOf (Rs (g + 1)) y = some c →
      ¬ IsBlock c ∧ ¬ IsProj c := by
    rintro y c ⟨r, hr, had, hop | hs⟩ hc
    · have hE : recordOf E₀ y = some c := by
        rw [hR'] at hc; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hc).2
      obtain ⟨a₁, c₁, d, had₁, hc₁, hd⟩ :=
        validate_role_op_is_defn_ogc hrun.collisionFree.runStore hrun.collisionFree.hashedStored
          (hrun.validated _ (groupOf_lt_80_ogc r) r (role_mem_groupRoles_ogc r)) hop
      have ea : a₁ = y := Option.some.inj (had₁.symm.trans had)
      rw [ea, hE] at hc₁
      have ec : c₁ = c := Option.some.inj hc₁.symm
      rw [ec] at hd
      refine ⟨?_, ?_⟩
      · rintro ⟨ms, hms⟩; rw [hd] at hms; cases hms
      · exact fun hp => standalone_not_proj (Or.inl ⟨d, hd⟩) hp
    · have hE : recordOf E₀ y = some c := by
        rw [hR'] at hc; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hc).2
      obtain ⟨c₁, ax, hc₁, hi, -⟩ := hax r hs y had
      have ec : c₁ = c := Option.some.inj (hc₁.symm.trans hE)
      rw [ec] at hi
      refine ⟨?_, ?_⟩
      · rintro ⟨ms, hms⟩; rw [hi] at hms; cases hms
      · exact fun hp => standalone_not_proj (Or.inr (Or.inr (Or.inl ⟨ax, hi⟩))) hp
  have hrec1_iff : ∀ y c, recordOf (closureStoreOf t g (Rs g) (Rs (g + 1))) y = some c ↔
      recordOf (Rs (g + 1)) y = some c ∧ ¬ (GroupRoleUnitAt t g y ∧ GroupNew (Rs g) (Rs (g + 1)) y) := by
    intro y c
    unfold closureStoreOf ordinaryRecordsAt recordOf
    rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_filter', ← Std.HashMap.get?_eq_getElem?]
    cases hget : (Rs (g + 1)).consts.get? y with
    | none => simp
    | some lc =>
      by_cases hru : GroupRoleUnitAt t g y ∧ GroupNew (Rs g) (Rs (g + 1)) y
      · simp [hru, Option.filter]
      · simp [hru, Option.filter]
  have hheld1 : ∀ y, (recordOf (Rs (g + 1)) y).isSome = true →
      ¬ (GroupRoleUnitAt t g y ∧ GroupNew (Rs g) (Rs (g + 1)) y) →
      (recordOf (closureStoreOf t g (Rs g) (Rs (g + 1))) y).isSome = true := by
    intro y hy hnot
    obtain ⟨cy, hcy⟩ := Option.isSome_iff_exists.mp hy
    rw [(hrec1_iff y cy).mpr ⟨hcy, hnot⟩]; rfl
  refine ⟨fun a c hc => ?_, fun B c ms hc hms i m hm => ?_⟩
  · obtain ⟨hc', hru⟩ := (hrec1_iff a c).mp hc
    obtain ⟨hown', hrefs'⟩ := hclR'.1 a c hc'
    refine ⟨hheld1 _ hown' ?_, fun i hi y hy => hheld1 y (hrefs' i hi y hy) ?_⟩
    · rintro ⟨hruOwn, hnewOwn⟩
      by_cases heq : Ix.Cert.ownerOf a c = a
      · rw [heq] at hruOwn hnewOwn; exact hru ⟨hruOwn, hnewOwn⟩
      · cases hinfo : c.info with
        | dPrj p | iPrj p | cPrj p | rPrj p =>
          obtain ⟨cb, hcb⟩ := Option.isSome_iff_exists.mp hown'
          cases h0 : recordOf (Rs g) a with
          | some c0 =>
            have hown0 := (hclR.1 a c0 h0).1
            have ec0 : c0 = c := Option.some.inj ((hle a c0 h0).symm.trans hc')
            rw [ec0, hnewOwn.2] at hown0; cases hown0
          | none =>
            have hnewA : GroupNew (Rs g) (Rs (g + 1)) a := ⟨by rw [hc']; rfl, h0⟩
            have hP := ordinaryPayloadFacts_of_run hrun
            have hpa : IsProj c := by
              first | exact Or.inl ⟨p, hinfo⟩ | exact Or.inr (Or.inl ⟨p, hinfo⟩)
                    | exact Or.inr (Or.inr (Or.inl ⟨p, hinfo⟩))
                    | exact Or.inr (Or.inr (Or.inr ⟨p, hinfo⟩))
            have hE_a : recordOf E₀ a = some c := by
              rw [hR'] at hc'; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hc').2
            have hE_cb : recordOf E₀ (Ix.Cert.ownerOf a c) = some cb := by
              rw [hR'] at hcb; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hcb).2
            have hblk : IsBlock cb := by
              obtain ⟨_, _, haddA, _⟩ := new_ordinaryGroupStore'_ogc hrun.basisLoaded hg6 (hR ▸ hR' ▸ hnewA)
              obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hrun.collisionFree.hashedStored hg (hrun.validated g hg)
              rcases haddA with (hra | ⟨B, cb', hB, hcb', hblk', hca'⟩ | ⟨ro, _, hs, hadx⟩) | hpay
              · obtain ⟨rA, hrA, hrAa⟩ := hra.listed hrun.collisionFree.hashedStored hw
                have hrAc : rA.c = c := by
                  have h1 := topRec_recordOf_og hrun.collisionFree.hashedStored rA
                  rw [hrAa, hE_a] at h1; exact (Option.some.inj h1).symm
                obtain ⟨cb', hcb', hca'⟩ :=
                  topRec_proj_member_og hrun.collisionFree.runStore hrun.collisionFree.hashedStored rA (hrAc ▸ hpa)
                rw [hrAa, hrAc] at hcb' hca'
                have ecb : cb' = cb := Option.some.inj (hcb'.symm.trans hE_cb)
                rw [← ecb]
                rcases hca' with ⟨hBa, hsb⟩ | ⟨ms', _, _, hms', -, -⟩
                · rw [← hBa, hE_a] at hcb'; exact (standalone_not_proj (Option.some.inj hcb' ▸ hsb) hpa).elim
                · exact ⟨ms', hms'⟩
              · have hownEq := (constAddrOf_walkBlock_rec_ogc hrun.collisionFree.runStore
                  hrun.collisionFree.hashedStored hw hB hcb' hblk' hca' hE_a).2.1
                rw [hownEq] at hE_cb
                have ecb : cb = cb' := Option.some.inj (hE_cb.symm.trans hcb')
                exact ecb ▸ hblk'
              · obtain ⟨c₂, ax, hc₂, hi, -⟩ := hax ro hs a hadx
                have ec : c₂ = c := Option.some.inj (hc₂.symm.trans hE_a)
                rw [← ec] at hpa; exact (standalone_not_proj (Or.inr (Or.inr (Or.inl ⟨ax, hi⟩))) hpa).elim
              · rcases hpay with hpr | ⟨B, cb', hB, hcb', hblk', hca'⟩
                · obtain ⟨cb', hcb', hca'⟩ := hP.projMember g hg6 hg a c hpr hE_a hpa
                  have ecb : cb' = cb := Option.some.inj (hcb'.symm.trans hE_cb)
                  rw [← ecb]
                  rcases hca' with ⟨hBa, hsb⟩ | ⟨ms', _, _, hms', -, -⟩
                  · rw [← hBa, hE_a] at hcb'; exact (standalone_not_proj (Option.some.inj hcb' ▸ hsb) hpa).elim
                  · exact ⟨ms', hms'⟩
                · have hownEq := (constAddrOf_payBlock_rec_ogc hP hg6 hg hB hcb' hblk' hca' hE_a).2.1
                  rw [hownEq] at hE_cb
                  have ecb : cb = cb' := Option.some.inj (hE_cb.symm.trans hcb')
                  exact ecb ▸ hblk'
            exact (hnoBlockOrProjUnit _ cb hruOwn hcb).1 hblk
        | _ => exact heq (by simp [Ix.Cert.ownerOf, hinfo])
    · rintro ⟨hruY, hnewY⟩
      cases h0 : recordOf (Rs g) a with
      | some c0 =>
        have hc0Eq : c0 = c := Option.some.inj ((hle a c0 h0).symm.trans hc')
        have hy0 := (hclR.1 a c0 h0).2 i (hc0Eq ▸ hi) y (hc0Eq ▸ hy)
        rw [hnewY.2] at hy0; cases hy0
      | none =>
        have hnewA : GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
            (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a := by
          rw [← hR, ← hR']; exact ⟨by rw [hc']; rfl, h0⟩
        have hu' : UsedRef (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a y :=
          ⟨c, i, hR' ▸ hc', hi, hy⟩
        exact hunits a y hnewA hu' (hgroupToRoleUnit y hruY)
  · obtain ⟨hc', -⟩ := (hrec1_iff B c).mp hc
    obtain ⟨hmem', hctors'⟩ := hclR'.2 B c ms hc' hms i m hm
    refine ⟨(hrec1_iff _ _).mpr ⟨hmem', fun ⟨hruM, _⟩ =>
      (hnoBlockOrProjUnit _ _ hruM hmem').2 (by cases m <;> simp [memberProjection, IsProj])⟩,
      fun ind hind j hj => (hrec1_iff _ _).mpr ⟨hctors' ind hind j hj, fun ⟨hruC, _⟩ =>
        (hnoBlockOrProjUnit _ _ hruC (hctors' ind hind j hj)).2 (by simp [constructorProjection, IsProj])⟩⟩

/-! #### 3.3 Level-parameter well-scopedness and inductive parameter coherence (`ordinaryGroupStore'_levelsParams_uncond`) -/

section LevelsSection33

private structure OrdinaryUnitLevelsAndParamsOk (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env)
    (a : _root_.Address) (c : Ixon.Constant) : Prop where
  defnVal : ∀ (d : Ixon.Definition), c.info = .defn d → d.kind = .defn →
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) c id (soloSelf t a)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true
  mutDefn : ∀ (ms : Array Ixon.MutConst) (i : Nat) (d : Ixon.Definition),
    c.info = .muts ms → ms[i]? = some (.defn d) → d.kind = .defn →
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t a ms)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true
  mutInd : ∀ (ms : Array Ixon.MutConst) (i : Nat) (ind : Ixon.Inductive),
    c.info = .muts ms → ms[i]? = some (.indc ind) →
    (ind.lvls.toNat < 4294967296 ∧
      ∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t a ms)).read ind.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true) ∧
    (∀ (j : Nat) (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
      ct.lvls.toNat < 4294967296 ∧
      (∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t a ms)).read ct.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
      ct.params = ind.params) ∧
    (∀ (i₂ : Nat) (ind₂ : Ixon.Inductive), ms[i₂]? = some (.indc ind₂) → ind.params = ind₂.params)
  mutRecr : ∀ (ms : Array Ixon.MutConst) (k : Nat) (r : Ixon.Recursor),
    c.info = .muts ms → ms[k]? = some (.recr r) →
    r.lvls.toNat < 4294967296 ∧
    (∀ E_rd, (exprReader t (fun x => E₀.blobs.get? x) c id (blockSelf t a ms)).read r.typ = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range r.lvls.toNat) = true)

private theorem mem_of_eq_lv {α : Type*} {x : α} {l₁ l₂ : List α} (heq : l₁ = l₂) (h : x ∈ l₂) :
    x ∈ l₁ :=
  heq ▸ h

local syntax "call_mem_lv" : tactic
local macro_rules
  | `(tactic| call_mem_lv) =>
    `(tactic| repeat first
      | assumption
      | exact List.mem_cons_self
      | exact List.mem_append_left _ (by assumption)
      | exact List.mem_append_left _ List.mem_cons_self
      | apply List.mem_cons_of_mem
      | apply List.mem_append_right)

private theorem record_eq_of_hashed_lv {calls cs : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hsub : ∀ cl ∈ cs, cl ∈ calls)
    {a : _root_.Address} {c c' : Ixon.Constant} {bytes : ByteArray}
    (hrec : recordOf E₀ a = some c) (hh : Hashed cs bytes)
    (ha : _root_.Address.blake3Pure bytes = a) (hde : Ixon.deConstantExact bytes = .ok c') :
    c' = c := by
  rw [hS.recordOf_eq_recordAt] at hrec
  exact hS.record_eq hrec (Core.hashed_mono hsub hh) ha hde

private theorem validate_reader_levels_lv {calls : List (Call F)} {t : RoleTable}
    {E_b : Ixon.Env} {src : Ixon.Constant}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM KKey)}
    {recurAddrs : List _root_.Address} {blobs : List (_root_.Address × ByteArray)}
    {nlvls : Nat} {e : Ixon.Expr} {kp r : SV} {h₀ h h' : Heap F}
    {cs : List (Call F)}
    (hbd : Bounded calls) (hnl : nlvls < 4294967296)
    (raw : Ingress.RawConvExpr src.refs.toList recurAddrs src.univs.toList src.sharing.toList blobs
      h₀ 4294967295 e kp)
    (hext : Heap.Extends h₀ h)
    (ev : ObsFn W "KernelCheck::validate_expr_well_scoped"
      [kp, .field 0, .field (nlvls : F)] h r h' cs)
    (hcall : (⟨"KernelCheck::validate_expr_well_scoped",
      [kp, .field 0, .field (nlvls : F)], h⟩ : Call F) ∈ calls) :
    ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) src id self).read e = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range nlvls) = true := by
  intro E_rd hread
  exact (Assembly.validate_expr_well_scoped_spec hbd hnl raw hext hread ev hcall).2.2

private theorem checkedLimAt_defnVal_levelsOk_lv {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ E_b : Ixon.Env} {a : _root_.Address} {lim : Option Nat}
    {c : Ixon.Constant} {d : Ixon.Definition}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hrec : recordOf E₀ a = some c) (hci : c.info = .defn d) (hdk : d.kind = .defn)
    (hchk : Claim.CheckedLimAt calls bAddr t a lim) :
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) c id (soloSelf t a)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true := by
  obtain ⟨h_pre, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk,
    -, -, ⟨ab, rab, hab⟩, -, ev_ld, -, hsub_ld, hld, ev_chk, -, hsub_chk⟩ := hchk
  subst hab
  obtain ⟨-, rawBytes, c', blobs, hh, ha, hde, -, -, -, hrawRes⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono hbd hsub_ld) rab ev_ld
  have hc_eq : c' = c := record_eq_of_hashed_lv hS hsub_ld hrec hh ha hde
  subst hc_eq
  simp only [Ingress.GetCIRawResult, hci] at hrawRes
  obtain ⟨v', hld', hnl, tyPtr, valPtr, hint, rfl, -, raw_val⟩ := hrawRes
  rw [hld'] at hld; injection hld with hv; subst hv
  simp only [Ingress.defnValShape, hdk] at ev_chk
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Defn (ev14 := ev14) (ev311 := ev311) (ev348 := ev348) (hv269 := hv) (hc520 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with _ hl; injection hl with h3 _
    subst h1 h3
    exact ⟨hnl, validate_reader_levels_lv hbd hnl raw_val
      (ev14.heap_extends.trans ev311.heap_extends) ev348 (hsub_chk _ (by rw [hc]; simp))⟩
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
    simp [Core.kciEnum] at hv
  | .Thm (hne521 := hne) .. | .Opaque (hne521 := hne) .. | .Quot (hne521 := hne) ..
  | .Induct_n0 (hne521 := hne) .. | .Induct_other_n0 (hne521 := hne) ..
  | .Induct_other_other (hne521 := hne) ..
  | .Ctor_n0_n0 (hne521 := hne) .. | .Ctor_n0_other (hne521 := hne) ..
  | .Ctor_other_n0 (hne521 := hne) .. | .Ctor_other_other (hne521 := hne) ..
  | .Rec_n0 (hne521 := hne) .. | .Rec_other (hne521 := hne) .. =>
    exact (hne _ rfl rfl).elim

private theorem memberChecked_unpack_lv {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {m : Ixon.MutConst} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some m)
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    k < 72057594037927936 ∧
    ∃ (m_chk h'_chk : Heap F) (rc ap ptr v r_chk : SV)
      (cs_load cs_chk : List (Call F)) (ba : Bytes.Address)
      (blobs : List (_root_.Address × ByteArray)),
      ixAddr ba = Core.projAddr (Core.Specs.Callees.memberProjInfo b k m) ∧
      Hashed calls (Ixon.serConstant
        ⟨Core.Specs.Callees.memberProjInfo b k m, #[], #[], #[], #[]⟩) ∧
      Bytes.RepAddressRef addrTy m_chk ba ap ∧
      loadValue m_chk ptr = .ok v ∧
      Ingress.GetCIRawResult cs_load blobs m_chk (ixAddr ba)
        ⟨Core.Specs.Callees.memberProjInfo b k m, #[], #[], #[], #[]⟩ ptr ∧
      (∀ cl ∈ cs_load, cl ∈ calls) ∧
      ObsFn W "KernelCheck::check_const" [rc, v, ap] m_chk r_chk h'_chk cs_chk ∧
      (∀ cl ∈ cs_chk, cl ∈ calls) := by
  obtain ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
    cs_pa, cs_load, cs_chk, hmem_rep, ⟨bb, rbb, hbb⟩, ev_pa, -, hsub_pa,
    -, -, ev_ld, -, hsub_ld, hld, ev_chk, -, hsub_chk⟩ := hmc
  subst hbb
  obtain ⟨-, -, -, mc', ba, hget', rba, hba_eq, hh_proj⟩ :=
    Ingress.projection_addr_hashed_spec hmem_rep rbb ev_pa
  obtain ⟨iv, hiv⟩ : ∃ iv, ((k : F)).val = iv := ⟨_, rfl⟩
  rw [hiv] at hget' hba_eq hh_proj
  obtain ⟨raw, cp, hsz, hh_h, hba_h, hx_h, -, hhead⟩ := Claim.get_ci_head rba ev_ld
  have hX : _root_.Address.blake3Pure (Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr bb) iv mc', #[], #[], #[], #[]⟩) =
      ixAddr ba := hba_eq.symm
  have hraw : raw = Ixon.serConstant
      ⟨Core.Specs.Callees.memberProjInfo (ixAddr bb) iv mc', #[], #[], #[], #[]⟩ :=
    hS.hashed_inj (Core.hashed_mono hsub_ld hh_h) (Core.hashed_mono hsub_pa hh_proj)
      (hba_h.trans hX.symm)
  have hwf : (⟨Core.Specs.Callees.memberProjInfo (ixAddr bb) iv mc', #[], #[], #[], #[]⟩ :
      Ixon.Constant).wireWF := by
    cases mc' with
    | defn _ => exact Ingress.projConstant_wireWF_dPrj iv.toUInt64 bb
    | indc _ => exact Ingress.projConstant_wireWF_iPrj iv.toUInt64 bb
    | recr _ => exact Ingress.projConstant_wireWF_rPrj iv.toUInt64 bb
  rw [hraw, Ixon.Verify.deConstantExact_serConstant _ hwf] at hx_h
  injection hx_h with hcp; subst hcp
  have hblock : ∃ cb' ms', Claim.BlockLoad cs_load (ixAddr bb) cb' ms' := by
    cases mc' with
    | defn _ => obtain ⟨cb', ms', _, hbl, _⟩ := hhead.dPrj _ _ rfl; exact ⟨cb', ms', hbl⟩
    | indc _ => obtain ⟨cb', ms', _, hbl, _⟩ := hhead.iPrj _ _ rfl; exact ⟨cb', ms', hbl⟩
    | recr _ => obtain ⟨cb', ms', _, hbl, _⟩ := hhead.rPrj _ _ rfl; exact ⟨cb', ms', hbl⟩
  obtain ⟨cb', ms', hbl⟩ := hblock
  have hres := ((hbl.mono hsub_ld).record hS hcb).2
  have hsize := Claim.muts_size_le hms
  have hk_lt : k < ms.size := (Array.getElem?_eq_some_iff.mp hk).1
  have hk56 : k < 72057594037927936 := by omega
  have hiv' : iv = k := hiv.symm.trans (Ingress.val_cast_u56_ing hk56)
  subst hiv'
  have hmc_eq : mc' = m := by
    rw [Array.getElem?_toList] at hget'
    exact Option.some.inj (hget'.symm.trans hk)
  subst hmc_eq
  obtain ⟨ext_ld, rawBytes, c_ld, blobs, hh_ld, ha_ld, hde_ld, -, -, -, hrawRes⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono hbd hsub_ld) rba ev_ld
  have hbytes_eq : rawBytes = raw :=
    hS.hashed_inj (Core.hashed_mono hsub_ld hh_ld) (Core.hashed_mono hsub_ld hh_h)
      (ha_ld.trans hba_h.symm)
  rw [hbytes_eq, hraw, Ixon.Verify.deConstantExact_serConstant _ hwf] at hde_ld
  injection hde_ld with hc_ld; subst hc_ld
  exact ⟨hk56, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk, ba, blobs,
    hba_eq, Core.hashed_mono hsub_pa hh_proj,
    Bytes.repAddressRef_heapMono₂ addrTy ext_ld rba, hld, hrawRes, hsub_ld, ev_chk, hsub_chk⟩

private theorem memberCheckedLimAt_defnVal_levelsOk_lv {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ E_b : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {d : Ixon.Definition} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.defn d)) (hdk : d.kind = .defn)
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    d.lvls.toNat < 4294967296 ∧
    ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id (blockSelf t b ms)).read d.value = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range d.lvls.toNat) = true := by
  obtain ⟨hk56, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk, ba, blobs,
    -, -, -, hld, hrawRes, hsub_ld, ev_chk, hsub_chk⟩ :=
    memberChecked_unpack_lv hS hbd hcb hms hk hmc
  simp only [Ingress.GetCIRawResult, Core.Specs.Callees.memberProjInfo] at hrawRes
  obtain ⟨-, blkBytes, cb', ms', d', v', hhB, haB, hdeB, -, hms', hd', hld', hnl, tyPtr, valPtr,
    hint, hv', -, raw_val⟩ := hrawRes
  have hcb_eq : cb' = cb := record_eq_of_hashed_lv hS hsub_ld hcb hhB haB hdeB
  subst hcb_eq
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
  subst hms_eq
  have hidx_eq : (k.toUInt64).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [hidx_eq, Array.getElem?_toList, hk] at hd'
  injection hd' with hd_mc; injection hd_mc with hd_eq; subst hd_eq
  rw [hld'] at hld; injection hld with hv_eq; subst hv_eq; subst hv'
  simp only [Ingress.defnValShape, hdk] at ev_chk
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Defn (ev14 := ev14) (ev311 := ev311) (ev348 := ev348) (hv269 := hv) (hc520 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with _ hl; injection hl with h3 _
    subst h1 h3
    exact ⟨hnl, validate_reader_levels_lv hbd hnl raw_val
      (ev14.heap_extends.trans ev311.heap_extends) ev348 (hsub_chk _ (by rw [hc]; simp))⟩
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
    simp [Core.kciEnum] at hv
  | .Thm (hne521 := hne) .. | .Opaque (hne521 := hne) .. | .Quot (hne521 := hne) ..
  | .Induct_n0 (hne521 := hne) .. | .Induct_other_n0 (hne521 := hne) ..
  | .Induct_other_other (hne521 := hne) ..
  | .Ctor_n0_n0 (hne521 := hne) .. | .Ctor_n0_other (hne521 := hne) ..
  | .Ctor_other_n0 (hne521 := hne) .. | .Ctor_other_other (hne521 := hne) ..
  | .Rec_n0 (hne521 := hne) .. | .Rec_other (hne521 := hne) .. =>
    exact (hne _ rfl rfl).elim

private theorem binop_add_one_nat_lv {n : Nat} {v : SV}
    (op : evalBinOp .add (.field (n : F)) (.field 1) = .ok v) :
    v = .field ((n + 1 : Nat) : F) := by
  simp only [evalBinOp, Except.ok.injEq] at op
  rw [← op, Nat.cast_add, Nat.cast_one]

private theorem check_inductive_shape_ctors_levelsOk_lv {calls : List (Call F)}
    {t : RoleTable} {E₀ E_b : Ixon.Env} {ba : Bytes.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive}
    {xrc xty xni xlv xuns xblk : SV}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ (ixAddr ba) = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.indc ind))
    (hk56 : k < 72057594037927936) (hnc56 : ind.ctors.size < 72057594037927936)
    (hnl32 : ind.lvls.toNat < 4294967296) (hnp56 : ind.params.toNat < 72057594037927936) :
    ∀ (rem c : Nat), c + rem = ind.ctors.size →
      ∀ {r : SV} {h h' : Heap F} {cs : List (Call F)},
        (∀ cl ∈ cs, cl ∈ calls) →
        Bytes.RepAddressRef addrTy h ba xblk →
        ObsFn W "KernelCheck::check_inductive_shape_ctors"
          [xrc, xty, .field (ind.params.toNat : F), xni, .field (ind.ctors.size : F),
            .field (ind.lvls.toNat : F), xblk, .field (k : F), xlv, xuns, .field (c : F)]
          h r h' cs →
        ∀ j ct, c ≤ j → ind.ctors[j]? = some ct →
          ct.lvls.toNat < 4294967296 ∧
          (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
              (blockSelf t (ixAddr ba) ms)).read ct.typ = .ok E_rd →
            E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
          ct.params = ind.params := by
  intro rem
  induction rem with
  | zero =>
    intro c hc _ _ _ _ _ _ _ j ct hcj hj
    have := (Array.getElem?_eq_some_iff.mp hj).1; omega
  | succ rem ih =>
    intro c hc r h h' cs hsub rba ev
    match Obs.«KernelCheck::check_inductive_shape_ctors».obs ev with
    | .n0 (op17 := op) .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (m34 := m1) (p41 := p1) (cs47 := cs1) (x_c_nlvls := xcnl) (x_cty := xcty)
        (x_c_np := xcnp) (m144 := m2) (cs152 := cs2) (m319 := m3) (cs329 := cs3)
        (m387 := m3a) (m356 := m4) (m400 := m4a) (m430 := m4b) (m476 := m5)
        (m546 := m5a) (m592 := m5b) (m716 := m6) (m725 := m7) (cs765 := cs_rec) (v778 := vc1)
        (ev49 := evc) (ld43 := ldc) (ev154 := evaeq) (heq261 := hnl_eq) (heq289 := hnp_eq)
        (ev331 := evval) (hm395 := hm3a) (ev368 := evs) (ev412 := evsaf) (ev442 := evpa)
        (ev488 := evret) (ev558 := evfu) (ev604 := evpf) (sg723 := sg1) (ev737 := evprj)
        (op862 := op1) (ev767 := evrec) (hc864 := hcs) .. =>
      have sub1 : ∀ cl ∈ cs1, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq_lv hcs (by call_mem_lv))
      obtain ⟨ext1, -, -, blkBytes, cb', ms', ind', ct', blobs, v', hhB, haB, hdeB, -, hms',
        hind', hct', -, hld', hraw_ct⟩ :=
        Ingress.get_ci_cprj_spec (RomBound.bounded_mono hbd sub1) rba evc
      have hcb_eq : cb' = cb := record_eq_of_hashed_lv hS sub1 hcb hhB haB hdeB
      subst cb'
      have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
      subst ms'
      rw [Ingress.val_cast_u56_ing hk56, Array.getElem?_toList, hk] at hind'
      injection hind' with hi_mc; injection hi_mc with hi_eq; subst hi_eq
      rw [Ingress.val_cast_u56_ing (by omega : c < 72057594037927936), Array.getElem?_toList] at hct'
      rw [hld'] at ldc; injection ldc with hv_eq
      obtain ⟨hcnl32, -, hcnp56, -, -, ctyPtr, _, _, -, -, hshape, raw_cty⟩ := hraw_ct
      rw [hshape] at hv_eq
      injection hv_eq with _ _ hl
      injection hl with h1 hl; injection hl with h2 hl; injection hl with _ hl
      injection hl with _ hl; injection hl with _ hl; injection hl with h6 _
      subst h1 h2 h6
      have hnl_nat : ct'.lvls.toNat = ind.lvls.toNat :=
        Ingress.natCast_inj_56 (by omega) (by omega) (Aiur.Value.field.inj hnl_eq)
      have hnp_nat : ct'.params.toNat = ind.params.toNat :=
        Ingress.natCast_inj_56 hcnp56 hnp56 (Aiur.Value.field.inj hnp_eq)
      have hnp_u64 : ct'.params = ind.params := by
        calc ct'.params = ct'.params.toNat.toUInt64 := UInt64.ofNat_toNat.symm
          _ = ind.params.toNat.toUInt64 := by rw [hnp_nat]
          _ = ind.params := UInt64.ofNat_toNat
      have hval_c : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
          (blockSelf t (ixAddr ba) ms)).read ct'.typ = .ok E_rd →
          E_rd.allLevelParamsDefined (List.range ct'.lvls.toNat) = true := by
        rw [hnl_nat]
        exact validate_reader_levels_lv hbd hnl32 raw_cty evaeq.heap_extends evval
          (hsub _ (mem_of_eq_lv hcs (by call_mem_lv)))
      obtain rfl := binop_add_one_nat_lv op1
      have ext_sg : Heap.Extends m5b m6 := by
        cases sg1 with
        | n0 _ _ evp _ => exact evp.heap_extends
        | other _ _ hh _ => rw [hh]
      have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
      have ext07 : Heap.Extends h m7 :=
        ext1.trans (evaeq.heap_extends.trans (evval.heap_extends.trans (ext3a.trans
          (evs.heap_extends.trans (evsaf.heap_extends.trans (evpa.heap_extends.trans
            (evret.heap_extends.trans (evfu.heap_extends.trans (evpf.heap_extends.trans
              (ext_sg.trans evprj.heap_extends))))))))))
      intro j ct hcj hj
      by_cases hjc : j = c
      · subst hjc
        have hct_eq : ct' = ct := Option.some.inj (hct'.symm.trans hj)
        subst hct_eq
        exact ⟨hcnl32, hval_c, hnp_u64⟩
      · exact ih (c + 1) (by omega) (fun cl hcl => hsub cl (mem_of_eq_lv hcs (by call_mem_lv)))
          (Bytes.repAddressRef_heapMono₂ addrTy ext07 rba) evrec j ct (by omega) hj

private theorem check_modeled_ctors_levelsOk_lv {calls : List (Call F)}
    {t : RoleTable} {E₀ E_b : Ixon.Env} {ba : Bytes.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive}
    {xrc xni xuns xblk : SV}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ (ixAddr ba) = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.indc ind))
    (hk56 : k < 72057594037927936) (hnc56 : ind.ctors.size < 72057594037927936)
    (hnl32 : ind.lvls.toNat < 4294967296) (hnp56 : ind.params.toNat < 72057594037927936) :
    ∀ (rem c : Nat), c + rem = ind.ctors.size →
      ∀ {r : SV} {h h' : Heap F} {cs : List (Call F)},
        (∀ cl ∈ cs, cl ∈ calls) →
        Bytes.RepAddressRef addrTy h ba xblk →
        ObsFn W "KernelCheck::check_modeled_ctors"
          [xrc, .field (ind.params.toNat : F), xni, .field (ind.ctors.size : F),
            .field (ind.lvls.toNat : F), xblk, .field (k : F), xuns, .field (c : F)]
          h r h' cs →
        ∀ j ct, c ≤ j → ind.ctors[j]? = some ct →
          ct.lvls.toNat < 4294967296 ∧
          (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
              (blockSelf t (ixAddr ba) ms)).read ct.typ = .ok E_rd →
            E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
          ct.params = ind.params := by
  intro rem
  induction rem with
  | zero =>
    intro c hc _ _ _ _ _ _ _ j ct hcj hj
    have := (Array.getElem?_eq_some_iff.mp hj).1; omega
  | succ rem ih =>
    intro c hc r h h' cs hsub rba ev
    match Obs.«KernelCheck::check_modeled_ctors».obs ev with
    | .n0 (op17 := op) .. =>
      have := binop_sub_eq_zero_nat (by omega) (by omega) op; omega
    | .other (m34 := m1) (p41 := p1) (cs47 := cs1) (x_c_nlvls := xcnl) (x_cty := xcty)
        (x_c_np := xcnp) (m144 := m2) (m319 := m3) (m387 := m3a) (m356 := m4) (m400 := m4a)
        (m430 := m4b) (m500 := m5) (m551 := m6) (v599 := vc1)
        (ev49 := evc) (ld43 := ldc) (ev154 := evaeq) (heq261 := hnl_eq) (heq289 := hnp_eq)
        (ev331 := evval) (hm395 := hm3a) (ev368 := evs) (ev412 := evsaf) (ev442 := evret)
        (ev512 := evprj) (ev561 := evri) (op669 := op1) (ev590 := evrec) (hc671 := hcs) .. =>
      have sub1 : ∀ cl ∈ cs1, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq_lv hcs (by call_mem_lv))
      obtain ⟨ext1, -, -, blkBytes, cb', ms', ind', ct', blobs, v', hhB, haB, hdeB, -, hms',
        hind', hct', -, hld', hraw_ct⟩ :=
        Ingress.get_ci_cprj_spec (RomBound.bounded_mono hbd sub1) rba evc
      have hcb_eq : cb' = cb := record_eq_of_hashed_lv hS sub1 hcb hhB haB hdeB
      subst cb'
      have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
      subst ms'
      rw [Ingress.val_cast_u56_ing hk56, Array.getElem?_toList, hk] at hind'
      injection hind' with hi_mc; injection hi_mc with hi_eq; subst hi_eq
      rw [Ingress.val_cast_u56_ing (by omega : c < 72057594037927936), Array.getElem?_toList] at hct'
      rw [hld'] at ldc; injection ldc with hv_eq
      obtain ⟨hcnl32, -, hcnp56, -, -, ctyPtr, _, _, -, -, hshape, raw_cty⟩ := hraw_ct
      rw [hshape] at hv_eq
      injection hv_eq with _ _ hl
      injection hl with h1 hl; injection hl with h2 hl; injection hl with _ hl
      injection hl with _ hl; injection hl with _ hl; injection hl with h6 _
      subst h1 h2 h6
      have hnl_nat : ct'.lvls.toNat = ind.lvls.toNat :=
        Ingress.natCast_inj_56 (by omega) (by omega) (Aiur.Value.field.inj hnl_eq)
      have hnp_nat : ct'.params.toNat = ind.params.toNat :=
        Ingress.natCast_inj_56 hcnp56 hnp56 (Aiur.Value.field.inj hnp_eq)
      have hnp_u64 : ct'.params = ind.params := by
        calc ct'.params = ct'.params.toNat.toUInt64 := UInt64.ofNat_toNat.symm
          _ = ind.params.toNat.toUInt64 := by rw [hnp_nat]
          _ = ind.params := UInt64.ofNat_toNat
      have hval_c : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
          (blockSelf t (ixAddr ba) ms)).read ct'.typ = .ok E_rd →
          E_rd.allLevelParamsDefined (List.range ct'.lvls.toNat) = true := by
        rw [hnl_nat]
        exact validate_reader_levels_lv hbd hnl32 raw_cty evaeq.heap_extends evval
          (hsub _ (mem_of_eq_lv hcs (by call_mem_lv)))
      obtain rfl := binop_add_one_nat_lv op1
      have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
      have ext06 : Heap.Extends h m6 :=
        ext1.trans (evaeq.heap_extends.trans (evval.heap_extends.trans (ext3a.trans
          (evs.heap_extends.trans (evsaf.heap_extends.trans (evret.heap_extends.trans
            (evprj.heap_extends.trans evri.heap_extends)))))))
      intro j ct hcj hj
      by_cases hjc : j = c
      · subst hjc
        have hct_eq : ct' = ct := Option.some.inj (hct'.symm.trans hj)
        subst hct_eq
        exact ⟨hcnl32, hval_c, hnp_u64⟩
      · exact ih (c + 1) (by omega) (fun cl hcl => hsub cl (mem_of_eq_lv hcs (by call_mem_lv)))
          (Bytes.repAddressRef_heapMono₂ addrTy ext06 rba) evrec j ct (by omega) hj

private theorem nparams_agree_spec_lv {np : Nat} (hnp56 : np < 72057594037927936) :
    ∀ (rest : List Ixon.MutConst) {xm : SV} {h h' : Heap F} {cs : List (Call F)},
      RepList Ingress.mutConstListEnum Ingress.RepMutConst h rest xm →
      ObsFn W "KernelModeled::nparams_agree" [xm, .field (np : F)] h (.field 1) h' cs →
      ∀ ind, .indc ind ∈ rest → ind.params.toNat = np := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ _ _ hm; cases hm
  | cons m rest ih =>
    intro xm h h' cs hrep ev
    match Obs.«KernelModeled::nparams_agree».obs ev with
    | .Nil (ld12 := ld) .. => cases Core.RepList.nil_of_load hrep ld
    | .Cons_Indc_other (he175 := hr) .. | .Cons_other (he183 := hr) .. =>
      exact absurd (Aiur.Value.field.inj hr) (by decide)
    | .Cons_Indc_n0 (x_rest := xrest) (x_params := xp) (x121 := xf) (m123 := m1)
        (ld12 := ld) (ev134 := evu) (op128 := opsub) (ev153 := evrec) .. =>
      obtain ⟨m', rest', hcons, hm', hrest⟩ := Core.RepList.cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      cases m with
      | indc ind0 =>
        obtain ⟨iv, hmv, typPtr, ctorsPtr, hiv, -, -⟩ := hm'
        injection hmv with _ _ hml; injection hml with hmv'; subst hmv'
        injection hiv with _ _ hil
        injection hil with _ hil; injection hil with _ hil; injection hil with hxp _
        subst hxp
        obtain ⟨hnp0_56, rfl, hm1⟩ := Ingress.u64ToField_refines ind0.params.toNat_lt evu.erase
        subst hm1
        have hEq0 : ind0.params.toNat = np := binop_sub_eq_zero_nat (by omega) (by omega) opsub
        have htail := ih hrest evrec
        intro ind hmem
        rcases List.mem_cons.mp hmem with hhead | hmem
        · injection hhead with hi; subst hi; exact hEq0
        · exact htail ind hmem
      | defn d => obtain ⟨_, hmv, -⟩ := hm'; simp at hmv
      | recr r => obtain ⟨_, hmv, -⟩ := hm'; simp at hmv

private theorem block_nparams_spec_lv {ms : List Ixon.MutConst} {xm r : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hrep : RepList Ingress.mutConstListEnum Ingress.RepMutConst h ms xm)
    (ev : ObsFn W "KernelModeled::block_nparams" [xm] h r h' cs) :
    ∃ np : Nat, np < 72057594037927936 ∧ r = .field (np : F) ∧
      ∀ ind, .indc ind ∈ ms → ind.params.toNat = np := by
  match Obs.«KernelModeled::block_nparams».obs ev with
  | .run (x_rest := xrest) (x_params := xp) (v102 := xf) (m103 := m1)
      (ld12 := ld) (ev115 := evu) (ev148 := evag) (heq171 := heq1) (he173 := hr) .. =>
    subst hr heq1
    obtain ⟨m0, rest, rfl, hm0, hrest⟩ := Core.RepList.cons_of_load hrep ld
    cases m0 with
    | indc ind0 =>
      obtain ⟨iv, hmv, typPtr, ctorsPtr, hiv, -, -⟩ := hm0
      injection hmv with _ _ hml; injection hml with hmv'; subst hmv'
      injection hiv with _ _ hil
      injection hil with _ hil; injection hil with _ hil; injection hil with hxp _
      subst hxp
      obtain ⟨hnp0_56, rfl, hm1⟩ := Ingress.u64ToField_refines ind0.params.toNat_lt evu.erase
      subst hm1
      have htail := nparams_agree_spec_lv hnp0_56 rest hrest evag
      refine ⟨ind0.params.toNat, hnp0_56, rfl, fun ind hmem => ?_⟩
      rcases List.mem_cons.mp hmem with hhead | hmem
      · injection hhead with hi; subst hi; rfl
      · exact htail ind hmem
    | defn d => obtain ⟨_, hmv, -⟩ := hm0; simp at hmv
    | recr r => obtain ⟨_, hmv, -⟩ := hm0; simp at hmv

private theorem peer_agree_walk_spec_lv {calls : List (Call F)} {E₀ : Ixon.Env}
    {ba : Bytes.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {selfIdx selfNp : Nat} {xrc xsty xsni xblk : SV}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ (ixAddr ba) = some cb) (hms : cb.info = .muts ms)
    (hselfIdx56 : selfIdx < 72057594037927936) (hselfNp56 : selfNp < 72057594037927936)
    (hselfAt : ∀ ind, ms[selfIdx]? = some (.indc ind) → ind.params.toNat = selfNp)
    (hms56 : ms.size < 72057594037927936) :
    ∀ (rest : List Ixon.MutConst) (pos : Nat),
      pos + rest.length = ms.size →
      (∀ i m, rest[i]? = some m → ms[pos + i]? = some m) →
      ∀ {xm r : SV} {h h' : Heap F} {cs : List (Call F)},
        (∀ cl ∈ cs, cl ∈ calls) →
        RepList Ingress.mutConstListEnum Ingress.RepMutConst h rest xm →
        Bytes.RepAddressRef addrTy h ba xblk →
        ObsFn W "KernelCheck::peer_agree_walk"
          [xrc, xm, xsty, .field (selfNp : F), xsni, .field (selfIdx : F), .field (pos : F), xblk]
          h r h' cs →
        ∀ (i : Nat) (ind : Ixon.Inductive), rest[i]? = some (.indc ind) → ind.params.toNat = selfNp := by
  intro rest
  induction rest with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ i ind hi; simp at hi
  | cons m rest ih =>
    intro pos hlen hidx xm r h h' cs hsub hrep rba ev
    have hpos_at : ms[pos]? = some m := by simpa using hidx 0 m rfl
    have hpos56 : pos < 72057594037927936 := by simp only [List.length_cons] at hlen; omega
    have hidx' : ∀ i m', rest[i]? = some m' → ms[(pos + 1) + i]? = some m' := fun i m' hi => by
      have h1 := hidx (i + 1) m' (by simpa using hi)
      rwa [show pos + (i + 1) = (pos + 1) + i by omega] at h1
    match Obs.«KernelCheck::peer_agree_walk».obs ev with
    | .Nil (ld12 := ld) .. => cases Core.RepList.nil_of_load hrep ld
    | .Cons_other (x_m := xm0) (x_rest := xrest) (v708 := vp1)
        (ld12 := ld) (hne692 := hne) (op765 := op1) (ev701 := evrec) (hc774 := hcs) .. =>
      obtain ⟨m', rest', hcons, hm', hrest⟩ := Core.RepList.cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      obtain rfl := binop_add_one_nat_lv op1
      have htail := ih (pos + 1) (by simp only [List.length_cons] at hlen; omega) hidx'
        (fun cl hcl => hsub cl (mem_of_eq_lv hcs (by call_mem_lv))) hrest rba evrec
      intro i ind hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        obtain ⟨iv, hmv, -⟩ := hm'
        exact (hne [iv] rfl hmv).elim
      | succ i' => exact htail i' ind (by simpa using hi)
    | .Cons_Indc_n1 (x_rest := xrest) (m65 := m1) (v78 := vdiff) (v121 := vp1)
        (ld12 := ld) (op92 := opsub) (ev77 := evz) (op178 := op1) (ev114 := evrec)
        (hc187 := hcs) .. =>
      obtain ⟨m', rest', hcons, hm', hrest⟩ := Core.RepList.cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      obtain rfl := binop_add_one_nat_lv op1
      have hv0 : vdiff = .field 0 := by
        obtain ⟨hz, -⟩ := Lib.is_zero_spec evz
        by_cases hfv : vdiff = .field 0
        · exact hfv
        · rw [ite_eq_right hfv] at hz
          exact absurd (Aiur.Value.field.inj hz) (by decide)
      subst hv0
      have hpos_eq : pos = selfIdx := binop_sub_eq_zero_nat (by omega) (by omega) opsub
      have htail := ih (pos + 1) (by simp only [List.length_cons] at hlen; omega) hidx'
        (fun cl hcl => hsub cl (mem_of_eq_lv hcs (by call_mem_lv)))
        (repList_heapMono₂ _ Ingress.repMutConst_heapMono₂ evz.heap_extends hrest)
        (Bytes.repAddressRef_heapMono₂ addrTy evz.heap_extends rba) evrec
      intro i ind hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        rw [hpos_eq] at hpos_at
        exact hselfAt ind hpos_at
      | succ i' => exact htail i' ind (by simpa using hi)
    | .Cons_Indc_other_Induct (x_rest := xrest) (m65 := m1) (m193 := m2) (p200 := p2)
        (cs206 := cs2) (x_peer_np := xpnp) (m315 := m3) (m409 := m3a) (m361 := m4) (m470 := m4a)
        (m422 := m5) (m496 := m6) (v542 := vp1)
        (ld12 := ld) (ev77 := evz) (ev208 := evip) (ld202 := ldip) (heq313 := hnp_eq)
        (ev327 := evpa) (hm417 := hm3a) (ev373 := evrs1) (hm478 := hm4a) (ev434 := evrs2)
        (ev506 := evle) (op599 := op1) (ev535 := evrec) (hc608 := hcs) .. =>
      obtain ⟨m', rest', hcons, hm', hrest⟩ := Core.RepList.cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      have sub2 : ∀ cl ∈ cs2, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
      obtain ⟨ext2, -, blkBytes, cb', ms', ind', blobs, v', hhB, haB, hdeB, -, hms', hind', -,
        hld', hraw_i⟩ :=
        Ingress.get_ci_iprj_spec (RomBound.bounded_mono hbd sub2)
          (Bytes.repAddressRef_heapMono₂ addrTy evz.heap_extends rba) evip
      have hcb_eq : cb' = cb := record_eq_of_hashed_lv hS sub2 hcb hhB haB hdeB
      subst hcb_eq
      have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
      subst hms_eq
      rw [Ingress.val_cast_u56_ing hpos56, Array.getElem?_toList, hpos_at] at hind'
      rw [hld'] at ldip; injection ldip with hv_eq
      obtain ⟨-, hnp'_56, -, -, -, _, _, _, -, -, hshape, -⟩ := hraw_i
      rw [hshape] at hv_eq
      injection hv_eq with _ _ hl
      injection hl with _ hl; injection hl with _ hl; injection hl with h3 _
      subst h3
      have hnp_nat : ind'.params.toNat = selfNp :=
        Ingress.natCast_inj_56 hnp'_56 hselfNp56 (Aiur.Value.field.inj hnp_eq)
      obtain rfl := binop_add_one_nat_lv op1
      have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
      have ext4a : Heap.Extends m4 m4a := by rw [hm4a]; exact Heap.Extends.snoc _ _
      have ext06 : Heap.Extends h m6 :=
        evz.heap_extends.trans (ext2.trans (evpa.heap_extends.trans (ext3a.trans
          (evrs1.heap_extends.trans (ext4a.trans (evrs2.heap_extends.trans evle.heap_extends))))))
      have htail := ih (pos + 1) (by simp only [List.length_cons] at hlen; omega) hidx'
        (fun cl hcl => hsub cl (mem_of_eq_lv hcs (by call_mem_lv)))
        (repList_heapMono₂ _ Ingress.repMutConst_heapMono₂ ext06 hrest)
        (Bytes.repAddressRef_heapMono₂ addrTy ext06 rba) evrec
      intro i ind hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        injection hind' with hi_mc; injection hi_mc with hi_eq; subst hi_eq
        exact hnp_nat
      | succ i' => exact htail i' ind (by simpa using hi)
    | .Cons_Indc_other_other (m65 := m1) (m193 := m2) (p200 := p2) (cs206 := cs2)
        (ld12 := ld) (ev77 := evz) (ev208 := evip) (ld202 := ldip) (hne609 := hneI)
        (hc691 := hcs) .. =>
      have sub2 : ∀ cl ∈ cs2, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq_lv hcs (by call_mem_lv))
      obtain ⟨-, -, _, _, _, _, _, v', -, -, -, -, -, -, -, hld', hraw_i⟩ :=
        Ingress.get_ci_iprj_spec (RomBound.bounded_mono hbd sub2)
          (Bytes.repAddressRef_heapMono₂ addrTy evz.heap_extends rba) evip
      rw [hld'] at ldip; injection ldip with hv_eq; subst hv_eq
      obtain ⟨-, -, -, -, -, _, _, _, -, -, hshape, -⟩ := hraw_i
      exact (hneI _ rfl hshape).elim

private theorem memberCheckedLimAt_ind_levelsOk_lv {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ E_b : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {ind : Ixon.Inductive} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hlogic : InLogic cb) (hk : ms[k]? = some (.indc ind))
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    (ind.lvls.toNat < 4294967296 ∧
      ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id (blockSelf t b ms)).read ind.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true) ∧
    (∀ (j : Nat) (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
      ct.lvls.toNat < 4294967296 ∧
      (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id (blockSelf t b ms)).read ct.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
      ct.params = ind.params) ∧
    (∀ (i₂ : Nat) (ind₂ : Ixon.Inductive), ms[i₂]? = some (.indc ind₂) → ind.params = ind₂.params) := by
  have hsafe : ind.isUnsafe = false := by
    unfold InLogic at hlogic
    rw [hms] at hlogic
    exact (hlogic (.indc ind) (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hk))).1
  obtain ⟨hk56, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk, ba_p, blobs,
    hba_p_eq, hh_proj, rba_p, hld, hrawRes, hsub_ld, ev_chk, hsub_chk⟩ :=
    memberChecked_unpack_lv hS hbd hcb hms hk hmc
  simp only [Ingress.GetCIRawResult, Core.Specs.Callees.memberProjInfo] at hrawRes
  obtain ⟨-, blkBytes, cb', ms', ind', v', hhB, haB, hdeB, -, hms', hind', hld',
    hnl32, hnp56, hni56, hnc56, hidx56, tyPtr, blkPtr, ba_b, hba_b_eq, rba_b, hv', raw_ty⟩ := hrawRes
  have hcb_eq : cb' = cb := record_eq_of_hashed_lv hS hsub_ld hcb hhB haB hdeB
  subst cb'
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
  subst ms'
  have hidx_eq : (k.toUInt64).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [hidx_eq, Array.getElem?_toList, hk] at hind'
  injection hind' with hi_mc; injection hi_mc with hi_eq; subst hi_eq
  rw [hidx_eq] at hv' hidx56
  rw [hld'] at hld; injection hld with hv_eq; subst hv_eq; subst hv'
  rw [hsafe] at ev_chk
  have hne_bp : ba_b ≠ ba_p := by
    intro heq
    have hha : _root_.Address.blake3Pure blkBytes =
        _root_.Address.blake3Pure (Ixon.serConstant
          ⟨Core.Specs.Callees.memberProjInfo b k (.indc ind), #[], #[], #[], #[]⟩) := by
      calc _root_.Address.blake3Pure blkBytes = b := haB
        _ = ixAddr ba_b := hba_b_eq.symm
        _ = ixAddr ba_p := congrArg ixAddr heq
        _ = Core.projAddr (Core.Specs.Callees.memberProjInfo b k (.indc ind)) := hba_p_eq
        _ = _ := rfl
    have hraw := hS.hashed_inj (Core.hashed_mono hsub_ld hhB) hh_proj hha
    have hwf : (⟨Core.Specs.Callees.memberProjInfo b k (.indc ind), #[], #[], #[], #[]⟩ :
        Ixon.Constant).wireWF := by
      rw [← hba_b_eq]
      exact Ingress.projConstant_wireWF_iPrj k.toUInt64 ba_b
    rw [hraw, Ixon.Verify.deConstantExact_serConstant _ hwf] at hdeB
    injection hdeB with hce; rw [← hce] at hms; cases hms
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
    simp [Core.kciEnum] at hv
  | .Defn (hv269 := hv) .. => simp [Core.kciEnum] at hv
  | .Thm (hv526 := hv) .. => simp [Core.kciEnum] at hv
  | .Opaque (hv825 := hv) .. => simp [Core.kciEnum] at hv
  | .Quot (hv1076 := hv) .. => simp [Core.kciEnum] at hv
  | .Ctor_n0_n0 (hne1984 := hne) .. | .Ctor_n0_other (hne1984 := hne) ..
  | .Ctor_other_n0 (hne1984 := hne) .. | .Ctor_other_other (hne1984 := hne) ..
  | .Rec_n0 (hne1984 := hne) .. | .Rec_other (hne1984 := hne) .. =>
    exact (hne _ rfl rfl).elim
  | .Induct_other_other (hv1240 := hv) (hne1975 := hne) .. =>
    injection hv with _ _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with h6 _
    exact (hne h6.symm).elim
  | .Induct_n0 (m2 := m1) (m1283 := m2) (m1354 := m2b) (m1376 := m2a) (m1333 := m3)
      (m1427 := m3a) (m1396 := m4) (m1440 := m5) (m1470 := m6) (m1492 := m7) (m1519 := m8)
      (cs1529 := cs_sh) (cs1607 := cs_pa)
      (ev14 := ev14) (hv1240 := hv) (ev1295 := evval) (hm1362 := hm2b) (hm1384 := hm2a)
      (ev1343 := evmb) (hm1435 := hm3a) (ev1408 := evs) (ev1452 := evsaf) (ev1482 := evmk)
      (ev1505 := evbm) (ev1531 := evsh) (ev1609 := evpa) (hc1634 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with h2 hl; injection hl with h3 hl
    injection hl with h4 hl; injection hl with h5 hl; injection hl with h6 hl
    injection hl with h7 hl; injection hl with h8 _
    subst h1 h2 h3 h4 h5 h6 h7 h8
    have hty_ok : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
        (blockSelf t b ms)).read ind.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true :=
      validate_reader_levels_lv hbd hnl32 raw_ty ev14.heap_extends evval
        (hsub_chk _ (mem_of_eq_lv hc (by call_mem_lv)))
    have ext2a : Heap.Extends m2 m2a := by rw [hm2a]; exact Heap.Extends.snoc _ _
    have ext2b : Heap.Extends m2a m2b := by rw [hm2b]; exact Heap.Extends.snoc _ _
    have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
    have ext07 : Heap.Extends m_chk m7 :=
      ev14.heap_extends.trans (evval.heap_extends.trans (ext2a.trans (ext2b.trans
        (evmb.heap_extends.trans (ext3a.trans (evs.heap_extends.trans (evsaf.heap_extends.trans
          (evmk.heap_extends.trans evbm.heap_extends))))))))
    have hctors_ok : ∀ (j : Nat) (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
        ct.lvls.toNat < 4294967296 ∧
        (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
            (blockSelf t b ms)).read ct.typ = .ok E_rd →
          E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
        ct.params = ind.params := by
      match Obs.«KernelCheck::check_inductive_shape».obs evsh with
      | .run (m50 := ms0) (m2 := ms1) (m63 := ms2) (m133 := ms3) (cs198 := cs_ct)
          (hm58 := hms0) (ev14 := evr) (ev75 := evf) (ev145 := evt) (ev200 := evct)
          (hc288 := hc_sh) .. =>
        have ext_s0 : Heap.Extends m7 ms0 := by rw [hms0]; exact Heap.Extends.snoc _ _
        have ext7_s3 := ext_s0.trans (evr.heap_extends.trans (evf.heap_extends.trans evt.heap_extends))
        have hres := check_inductive_shape_ctors_levelsOk_lv (t := t) (E_b := E_b) hS hbd
          (by rwa [hba_b_eq]) hms hk hk56 hnc56 hnl32 hnp56
          ind.ctors.size 0 (by omega)
          (fun cl (hcl : cl ∈ cs_ct) => by
            have h1 : cl ∈ cs_sh := mem_of_eq_lv hc_sh (by call_mem_lv)
            exact hsub_chk cl (mem_of_eq_lv hc (by call_mem_lv)))
          (Bytes.repAddressRef_heapMono₂ addrTy (ext07.trans ext7_s3) rba_b)
          (by simpa using evct)
        intro j ct hj
        simpa [hba_b_eq] using hres j ct (Nat.zero_le j) hj
    have hpeers_ok : ∀ (i₂ : Nat) (ind₂ : Ixon.Inductive),
        ms[i₂]? = some (.indc ind₂) → ind.params = ind₂.params := by
      have ext08 := ext07.trans evsh.heap_extends
      match Obs.«KernelCheck::check_block_peer_param_agreement».obs evpa with
      | .other (hne272 := hne) .. => exact (hne _ rfl rfl).elim
      | .Induct_n1 (hv15 := hv2) (ev74 := evaeq) .. =>
        injection hv2 with _ _ hl2
        injection hl2 with _ hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
        injection hl2 with _ hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
        injection hl2 with h7' _; subst h7'
        obtain ⟨hveq, -⟩ := Lib.address_eq_spec evaeq
          (Bytes.repAddressRef_heapMono₂ addrTy ext08 rba_b)
          (Bytes.repAddressRef_heapMono₂ addrTy ext08 rba_p)
        rw [ite_eq_right hne_bp] at hveq
        exact absurd (Aiur.Value.field.inj hveq) (by decide)
      | .Induct_other_other (hv15 := hv2) (cs115 := cs_lvc)
          (ev74 := evaeq) (ev117 := evlvc) (hne262 := hneM) (hc270 := hc_pa) .. =>
        injection hv2 with _ _ hl2
        injection hl2 with _ hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
        injection hl2 with _ hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
        injection hl2 with h7' _; subst h7'
        have sub_lvc : ∀ cl ∈ cs_lvc, cl ∈ calls :=
          fun cl hcl => by
            have h1 : cl ∈ cs_pa := mem_of_eq_lv hc_pa (by call_mem_lv)
            exact hsub_chk cl (mem_of_eq_lv hc (by call_mem_lv))
        obtain ⟨-, bytes', c'', -, hh', ha', hde', -, -, -, -, -, -, cRep⟩ :=
          Ingress.load_verified_constant_decode_bounded
            (Bytes.repAddressRef_heapMono₂ addrTy (ext08.trans evaeq.heap_extends) rba_b) evlvc
        have hc'' : c'' = cb := record_eq_of_hashed_lv hS sub_lvc
          (show recordOf E₀ (Ingress.ixAddr ba_b) = some cb from by
            change recordOf E₀ (ixAddr ba_b) = some cb; rwa [hba_b_eq])
          hh' ha' hde'
        subst hc''
        obtain ⟨infoVal, _, _, _, _, hceq, hinfoRep, -, -, -, -⟩ := cRep
        injection hceq with _ _ hcl; injection hcl with hinfo_eq _
        rw [hms] at hinfoRep
        obtain ⟨mp, hmp, -⟩ := hinfoRep
        exact (hneM [mp] rfl (hinfo_eq.trans hmp)).elim
      | .Induct_other_Muts (m61 := mp1) (m105 := mp2) (cs115 := cs_lvc) (x_members := xmems)
          (cs195 := cs_w) (hv15 := hv2) (ev74 := evaeq) (ev117 := evlvc) (ev197 := evw)
          (hc261 := hc_pa) .. =>
        injection hv2 with _ _ hl2
        injection hl2 with _ hl2; injection hl2 with h2' hl2; injection hl2 with h3' hl2
        injection hl2 with h4' hl2; injection hl2 with _ hl2; injection hl2 with _ hl2
        injection hl2 with h7' hl2; injection hl2 with h8' _
        subst h2' h3' h4' h7' h8'
        have sub_lvc : ∀ cl ∈ cs_lvc, cl ∈ calls :=
          fun cl hcl => by
            have h1 : cl ∈ cs_pa := mem_of_eq_lv hc_pa (by call_mem_lv)
            exact hsub_chk cl (mem_of_eq_lv hc (by call_mem_lv))
        obtain ⟨cb'', ms'', hbl, hrepM⟩ := Claim.load_block_head
          (Bytes.repAddressRef_heapMono₂ addrTy (ext08.trans evaeq.heap_extends) rba_b) evlvc
        have hrec_eq := (hbl.mono sub_lvc).record hS (by rw [hba_b_eq]; exact hcb)
        obtain ⟨rfl, hres_lt⟩ := hrec_eq
        obtain ⟨-, -, -, -, -, hbl_muts⟩ := hbl
        have hms_eq2 : ms'' = ms := Ixon.ConstantInfo.muts.inj (hbl_muts.symm.trans hms)
        subst ms''
        have hms_lt56 : ms.size < 72057594037927936 := by
          have := Claim.muts_size_le hms; omega
        have hwalk := peer_agree_walk_spec_lv hS hbd (by rw [hba_b_eq]; exact hcb) hms hk56 hnp56
          (fun ind' h' => by rw [hk] at h'; injection h' with hm; injection hm with hi; subst hi; rfl)
          hms_lt56 ms.toList 0 (by simp) (fun i m hi => by simpa [Array.getElem?_toList] using hi)
          (fun cl (hcl : cl ∈ cs_w) => by
            have h1 : cl ∈ cs_pa := mem_of_eq_lv hc_pa (by call_mem_lv)
            exact hsub_chk cl (mem_of_eq_lv hc (by call_mem_lv))) hrepM
          (Bytes.repAddressRef_heapMono₂ addrTy
            (ext08.trans (evaeq.heap_extends.trans evlvc.heap_extends)) rba_b)
          (by simpa using evw)
        intro i₂ ind₂ hi₂
        have hnat := hwalk i₂ ind₂ (by rwa [Array.getElem?_toList])
        calc ind.params = ind.params.toNat.toUInt64 := UInt64.ofNat_toNat.symm
          _ = ind₂.params.toNat.toUInt64 := by rw [hnat]
          _ = ind₂.params := UInt64.ofNat_toNat
    exact ⟨⟨hnl32, hty_ok⟩, hctors_ok, hpeers_ok⟩
  | .Induct_other_n0 (m2 := m1) (m1283 := m2) (m1354 := m2b) (m1376 := m2a) (m1333 := m3)
      (m1427 := m3a) (m1396 := m4) (m1440 := m5) (m1470 := m6) (m1492 := m7) (m1653 := m8)
      (m1701 := m9) (m1749 := m10) (m1841 := m10a) (m1793 := m11) (m1854 := m12)
      (cs1864 := cs_mc) (cs1955 := cs_mb)
      (ev14 := ev14) (hv1240 := hv) (ev1295 := evval) (hm1362 := hm2b) (hm1384 := hm2a)
      (ev1343 := evmb) (hm1435 := hm3a) (ev1408 := evs) (ev1452 := evsaf) (ev1482 := evmk)
      (ev1505 := evbm) (ev1663 := evri) (ev1711 := evhl) (ev1759 := evft)
      (hm1849 := hm10a) (ev1805 := evrs) (ev1866 := evct) (ev1957 := evcmb) (hc1974 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with h2 hl; injection hl with h3 hl
    injection hl with h4 hl; injection hl with h5 hl; injection hl with _ hl
    injection hl with h7 hl; injection hl with h8 _
    subst h1 h2 h3 h4 h5 h7 h8
    have hty_ok : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
        (blockSelf t b ms)).read ind.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range ind.lvls.toNat) = true :=
      validate_reader_levels_lv hbd hnl32 raw_ty ev14.heap_extends evval
        (hsub_chk _ (mem_of_eq_lv hc (by call_mem_lv)))
    have ext2a : Heap.Extends m2 m2a := by rw [hm2a]; exact Heap.Extends.snoc _ _
    have ext2b : Heap.Extends m2a m2b := by rw [hm2b]; exact Heap.Extends.snoc _ _
    have ext3a : Heap.Extends m3 m3a := by rw [hm3a]; exact Heap.Extends.snoc _ _
    have ext10a : Heap.Extends m10 m10a := by rw [hm10a]; exact Heap.Extends.snoc _ _
    have ext0_11 : Heap.Extends m_chk m11 :=
      ev14.heap_extends.trans (evval.heap_extends.trans (ext2a.trans (ext2b.trans
        (evmb.heap_extends.trans (ext3a.trans (evs.heap_extends.trans (evsaf.heap_extends.trans
          (evmk.heap_extends.trans (evbm.heap_extends.trans (evri.heap_extends.trans
            (evhl.heap_extends.trans (evft.heap_extends.trans
              (ext10a.trans evrs.heap_extends)))))))))))))
    have hctors_ok : ∀ (j : Nat) (ct : Ixon.Constructor), ind.ctors[j]? = some ct →
        ct.lvls.toNat < 4294967296 ∧
        (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id
            (blockSelf t b ms)).read ct.typ = .ok E_rd →
          E_rd.allLevelParamsDefined (List.range ct.lvls.toNat) = true) ∧
        ct.params = ind.params := by
      have hres := check_modeled_ctors_levelsOk_lv (t := t) (E_b := E_b) hS hbd
        (by rwa [hba_b_eq]) hms hk hk56 hnc56 hnl32 hnp56
        ind.ctors.size 0 (by omega)
        (fun cl (hcl : cl ∈ cs_mc) => hsub_chk cl (mem_of_eq_lv hc (by call_mem_lv)))
        (Bytes.repAddressRef_heapMono₂ addrTy ext0_11 rba_b) (by simpa using evct)
      intro j ct hj
      simpa [hba_b_eq] using hres j ct (Nat.zero_le j) hj
    have hpeers_ok : ∀ (i₂ : Nat) (ind₂ : Ixon.Inductive),
        ms[i₂]? = some (.indc ind₂) → ind.params = ind₂.params := by
      have ext0_12 := ext0_11.trans evct.heap_extends
      match Obs.«KernelModeled::check_modeled_block».obs evcmb with
      | .run (cs53 := cs_cf) (ev_wnggyske := evloc) (ev55 := evcf) (hc80 := hc_mb) .. =>
        match Obs.«KernelModeled::check_family».obs evcf with
        | .run (cs_bsxxrnzi := cs_lvc) (ev_spdgszmw := evClean) (ev_yqjbwijz := evOrder)
            (ev_tffdhkaf := evlvc) (ev601 := evlen) (ev634 := evmic) (ev664 := evbnp)
            (hc1474 := hc_cf) .. =>
          have ext_to_lvc : Heap.Extends m_chk _ :=
            ext0_12.trans (evloc.heap_extends.trans (evClean.heap_extends.trans evOrder.heap_extends))
          have sub_lvc : ∀ cl ∈ cs_lvc, cl ∈ calls :=
            fun cl hcl => by
              have h1 : cl ∈ cs_cf := mem_of_eq_lv hc_cf (by call_mem_lv)
              have h2 : cl ∈ cs_mb := mem_of_eq_lv hc_mb (by call_mem_lv)
              exact hsub_chk cl (mem_of_eq_lv hc (by call_mem_lv))
          obtain ⟨cb'', ms'', hbl, hrepM⟩ := Claim.load_block_head
            (Bytes.repAddressRef_heapMono₂ addrTy ext_to_lvc rba_b) evlvc
          obtain ⟨rfl, -⟩ := (hbl.mono sub_lvc).record hS (by rwa [hba_b_eq])
          obtain ⟨-, -, -, -, -, hbl_muts⟩ := hbl
          have hms_eq2 : ms'' = ms := Ixon.ConstantInfo.muts.inj (hbl_muts.symm.trans hms)
          subst ms''
          have ext_m := evlen.heap_extends.trans evmic.heap_extends
          obtain ⟨np, -, -, hall_np⟩ := block_nparams_spec_lv
            (repList_heapMono₂ _ Ingress.repMutConst_heapMono₂ ext_m hrepM) evbnp
          intro i₂ ind₂ hi₂
          have h1 := hall_np ind (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hk))
          have h2 := hall_np ind₂ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi₂))
          calc ind.params = ind.params.toNat.toUInt64 := UInt64.ofNat_toNat.symm
            _ = ind₂.params.toNat.toUInt64 := by rw [h1, h2]
            _ = ind₂.params := UInt64.ofNat_toNat
    exact ⟨⟨hnl32, hty_ok⟩, hctors_ok, hpeers_ok⟩

private theorem build_recur_addrs_walk_hashed_spec_lv {ms : List Ixon.MutConst} {b : Bytes.Address}
    {cur : List Ixon.MutConst} :
    ∀ {k : Nat} {x_all_members x_block_addr x_cur r : SV}
      {h h' : Heap F} {cs : List (Call F)},
      k ≤ 72057594037927936 →
      Core.Specs.Callees.MembersRep h ms x_all_members →
      Bytes.RepAddressRef addrTy h b x_block_addr →
      Core.Specs.Callees.MembersRep h cur x_cur →
      (∀ j m', cur[j]? = some m' → ms[k + j]? = some m') →
      ObsFn W "Ingress::build_recur_addrs_walk"
        [x_all_members, x_block_addr, x_cur, .field (k : F)] h r h' cs →
      Heap.Extends h h' ∧
        ∃ as : List Bytes.Address,
          RepList addrListEnum (Bytes.RepAddressRef addrTy) h' as r ∧
          as.length = cur.length ∧
          ∀ i a, as[i]? = some a →
            ∃ m, cur[i]? = some m ∧
              k + i < 72057594037927936 ∧
              ixAddr a = Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) (k + i) m) ∧
              Hashed cs (Ixon.serConstant
                ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) (k + i) m, #[], #[], #[], #[]⟩) := by
  induction cur with
  | nil =>
    intro k x_all_members x_block_addr x_cur r h h' cs _ _ _ hcur _ ev
    match Obs.«Ingress::build_recur_addrs_walk».obs ev with
    | .Nil (he24 := he24) (hm23 := hm23) .. =>
      rw [he24, hm23]
      exact ⟨Heap.Extends.snoc h _, [], Lib.rep_store_nil h, rfl, fun _ _ hi => by simp at hi⟩
    | .Cons (ld12 := ld12) .. =>
      obtain ⟨_, _, he, _, _⟩ := Lib.rep_cons_of_load hcur ld12; cases he
  | cons m rest ih =>
    intro k x_all_members x_block_addr x_cur r h h' cs hk hms hb hcur hsuf ev
    match Obs.«Ingress::build_recur_addrs_walk».obs ev with
    | .Nil (ld12 := ld12) .. => cases Lib.rep_nil_of_load hcur ld12
    | .Cons (x_rest := x_rest) (v55 := v55) (v56 := v56) (m58 := m58) (cs66 := cs66)
        (m94 := m94) (cs102 := cs102) (v108 := v108)
        (ld12 := ld12) (he51 := he51) (hm50 := hm50) (ev68 := ev68) (op143 := op143)
        (ev104 := ev104) (hc145 := hc145) .. =>
      obtain ⟨m', rest', he, _, hrest⟩ := Lib.rep_cons_of_load hcur ld12
      injection he with hm_eq hrest_eq; subst hm_eq hrest_eq
      obtain ⟨ext1, hk_lt, -, mc, a₀, hget_mc, ha₀, ha₀_eq, hh₀⟩ :=
        Ingress.projection_addr_hashed_spec hms hb ev68
      have hk_val : ((k : F)).val = k :=
        ZMod.val_natCast_of_lt (Nat.lt_of_le_of_lt hk (by decide))
      rw [hk_val] at hk_lt hget_mc ha₀_eq hh₀
      have hmc_eq : mc = m := by
        have h0 := hsuf 0 m rfl
        rw [Nat.add_zero, hget_mc] at h0
        exact Option.some.inj h0
      rcases hmc_eq with rfl
      obtain rfl := binop_add_one_nat_lv op143
      obtain ⟨ext2, as_tl, has_tl, hlen_tl, htl⟩ :=
        ih (by omega) (hms.mono (fun _ _ _ _ _ h => h) ext1)
          (Bytes.repAddressRef_heapMono₂ addrTy ext1 hb)
          (hrest.mono (fun _ _ _ _ _ h => h) ext1)
          (fun j m' hj => by
            have hstep := hsuf (j + 1) m' hj
            rwa [show k + 1 + j = k + (j + 1) by omega])
          ev104
      rw [he51, hm50]
      have ext_fin : Heap.Extends m94
          (m94 ++ [.construct Obs.Names.«Lists::Node<&[Field; 32]>» "Cons" [v55, v56]]) :=
        Heap.Extends.snoc m94 _
      have hcons : RepList addrListEnum (Bytes.RepAddressRef addrTy)
          (m94 ++ [.construct Obs.Names.«Lists::Node<&[Field; 32]>» "Cons" [v55, v56]])
          (a₀ :: as_tl) (.ptr (.enum Obs.Names.«Lists::Node<&[Field; 32]>») m94.length) :=
        Lib.rep_store_cons (Bytes.repAddressRef_heapMono₂ addrTy)
          (Bytes.repAddressRef_heapMono₂ addrTy ext2 ha₀) has_tl
      refine ⟨(ext1.trans ext2).trans ext_fin, a₀ :: as_tl, hcons, by simp [hlen_tl], ?_⟩
      intro i a hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        refine ⟨mc, rfl, by omega, by simpa using ha₀_eq, ?_⟩
        rw [hc145]
        exact Core.hashed_mono (fun cl hcl => by simp [hcl]) hh₀
      | succ i' =>
        obtain ⟨m', hm', hk', ha', hh'⟩ := htl i' a (by simpa using hi)
        rw [show k + 1 + i' = k + (i' + 1) by omega] at hk' ha' hh'
        exact ⟨m', by simpa using hm', hk', ha',
          Core.hashed_mono (fun cl hcl => mem_of_eq_lv hc145 (by call_mem_lv)) hh'⟩

private theorem build_recur_addrs_hashed_spec_lv {ms : List Ixon.MutConst} {b : Bytes.Address}
    {x_members x_block_addr r : SV} {h h' : Heap F} {cs : List (Call F)}
    (hms : Core.Specs.Callees.MembersRep h ms x_members)
    (hb : Bytes.RepAddressRef addrTy h b x_block_addr)
    (ev : ObsFn W "Ingress::build_recur_addrs" [x_members, x_block_addr] h r h' cs) :
    Heap.Extends h h' ∧
      ∃ as : List Bytes.Address,
        RepList addrListEnum (Bytes.RepAddressRef addrTy) h' as r ∧
        as.length = ms.length ∧
        ∀ i a, as[i]? = some a →
          ∃ m, ms[i]? = some m ∧
            i < 72057594037927936 ∧
            ixAddr a = Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m) ∧
            Hashed cs (Ixon.serConstant
              ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩) := by
  match Obs.«Ingress::build_recur_addrs».obs ev with
  | .run (cs4 := cs4) (ev6 := ev6) (hc38 := hc38) =>
    have ev6' : ObsFn W "Ingress::build_recur_addrs_walk"
        [x_members, x_block_addr, x_members, .field ((0 : Nat) : F)] h r h' cs4 := by
      simpa using ev6
    obtain ⟨ext, as, has, hlen, hmem⟩ :=
      build_recur_addrs_walk_hashed_spec_lv (Nat.zero_le _) hms hb hms
        (fun j m' hj => by simpa using hj) ev6'
    refine ⟨ext, as, has, hlen, fun i a hi => ?_⟩
    obtain ⟨m, hm, hi56, ha, hh⟩ := hmem i a hi
    simp only [Nat.zero_add] at hi56 ha hh
    exact ⟨m, hm, hi56, ha, Core.hashed_mono (fun cl hcl => mem_of_eq_lv hc38 (by call_mem_lv)) hh⟩

private theorem family_recs_muts_list_lv {calls : List (Call F)} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) {b : Bytes.Address} {x_rb v : SV}
    {h h' : Heap F} {cs : List (Call F)} (hb : Bytes.RepAddressRef addrTy h b x_rb)
    (ev : ObsFn W "KernelModeled::family_recs" [x_rb] h v h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (hrec : recordOf E₀ (ixAddr b) = some crb) (hrs : crb.info = .muts rs) :
    ∃ as : List Bytes.Address, RepList addrListEnum (Bytes.RepAddressRef addrTy) h' as v ∧
      as.length = rs.size ∧
      ∀ i a, as[i]? = some a →
        ∃ m, rs[i]? = some m ∧
          i < 72057594037927936 ∧
          ixAddr a = Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr b) i m) ∧
          Hashed calls (Ixon.serConstant
            ⟨Core.Specs.Callees.memberProjInfo (ixAddr b) i m, #[], #[], #[], #[]⟩) := by
  match Obs.«KernelModeled::family_recs».obs ev with
  | .Muts (m2 := m2) (m123 := m123) (cs12 := cs12) (cs146 := cs146) (ev14 := ev14)
      (ev113 := ev113) (ev133 := ev133) (ev148 := ev148) (hc165 := hc) .. =>
    have hsub12 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq_lv hc (by call_mem_lv))
    have hsub146 : ∀ cl ∈ cs146, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq_lv hc (by call_mem_lv))
    obtain ⟨cb, ms, hbl, hrep⟩ := Claim.load_block_head hb ev14
    obtain ⟨rfl, -⟩ := (hbl.mono hsub12).record hS hrec
    obtain ⟨-, -, -, -, -, hbl_muts⟩ := hbl
    have e2 : ms = rs := Ixon.ConstantInfo.muts.inj (hbl_muts.symm.trans hrs)
    subst ms
    have ext : Heap.Extends m2 m123 := ev113.heap_extends.trans ev133.heap_extends
    have hmems :=
      Route.membersRep_of_repMutConstList
        (repList_heapMono₂ _ Ingress.repMutConst_heapMono₂ ext hrep)
    have hb2 : Bytes.RepAddressRef addrTy m123 b x_rb :=
      Bytes.repAddressRef_heapMono₂ addrTy (ev14.heap_extends.trans ext) hb
    obtain ⟨-, as, has, hlen, hmem⟩ := build_recur_addrs_hashed_spec_lv hmems hb2 ev148
    refine ⟨as, has, by simpa using hlen, fun i a hi => ?_⟩
    obtain ⟨m, hm, hi56, ha, hh⟩ := hmem i a hi
    exact ⟨m, by rwa [Array.getElem?_toList] at hm, hi56, ha, Core.hashed_mono hsub146 hh⟩
  | .Recr (cs12 := cs12) (ev14 := ev14) (hc209 := hc) .. =>
    have hsub12 : ∀ cl ∈ cs12, cl ∈ calls := fun cl hcl => hsub cl (mem_of_eq_lv hc (by call_mem_lv))
    obtain ⟨-, bytes, c, -, hh, ha, hexact, -, -, -, -, -, -, cRep⟩ :=
      Ingress.load_verified_constant_decode_bounded hb ev14
    have hc_eq : c = crb := record_eq_of_hashed_lv hS hsub12 hrec hh ha hexact
    subst c
    obtain ⟨infoVal, _, _, _, _, hceq, hinfoRep, -, -, -, -⟩ := cRep
    injection hceq with _ _ hcl; injection hcl with hi _
    rw [hrs] at hinfoRep
    obtain ⟨mp, hmp, -⟩ := hinfoRep
    rw [← hi] at hmp; simp at hmp

private theorem check_generated_recs_levelsOk_lv {calls : List (Call F)} {t : RoleTable}
    {E₀ E_b : Ixon.Env} {rb_b : Bytes.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {xrc xblk xrb xorig xflat xown xfam xcnt xnp xbnl xoff : SV}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcrb : recordOf E₀ (ixAddr rb_b) = some crb) (hrs : crb.info = .muts rs) :
    ∀ (as : List Bytes.Address) (pos : Nat),
      pos + as.length = rs.size →
      (∀ i a, as[i]? = some a →
        ∃ m, rs[pos + i]? = some m ∧
          pos + i < 72057594037927936 ∧
          ixAddr a = Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr rb_b) (pos + i) m) ∧
          Hashed calls (Ixon.serConstant
            ⟨Core.Specs.Callees.memberProjInfo (ixAddr rb_b) (pos + i) m, #[], #[], #[], #[]⟩)) →
      ∀ {xrecs xk xmoff r : SV} {h h' : Heap F} {cs : List (Call F)},
        (∀ cl ∈ cs, cl ∈ calls) →
        RepList addrListEnum (Bytes.RepAddressRef addrTy) h as xrecs →
        ObsFn W "KernelModeled::check_generated_recs"
          [xrc, xblk, xrb, xorig, xflat, xown, xfam, xrecs, xcnt, xnp, xbnl, xoff, xk, xmoff]
          h r h' cs →
        ∀ (i : Nat) (rc : Ixon.Recursor), rs[pos + i]? = some (.recr rc) → i < as.length →
          rc.lvls.toNat < 4294967296 ∧
          (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) crb id
              (blockSelf t (ixAddr rb_b) rs)).read rc.typ = .ok E_rd →
            E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true) := by
  intro as
  induction as with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt; cases hlt
  | cons a rest ih =>
    intro pos hlen hat xrecs xk xmoff r h h' cs hsub hrep ev
    match Obs.«KernelModeled::check_generated_recs».obs ev with
    | .Nil (ld_bolbylmd := ld) .. => cases Core.RepList.nil_of_load hrep ld
    | .Cons (m_hhjkvmed := parentHeap) (m_sdolyudw := levelHeap)
        (cs_bgubmney := csCi) (ld_bolbylmd := ld) (ev_gvplgghb := evCi) (ld_wlteqzwl := ldCi)
        (ev_bkzerpmv := evHdr) (ev_nmmhlzok := evLookup) (ev_rzeezxjh := evMaj)
        (ev_fcjknpdw := evParent) (sg_oilrznoi := branch) (ev_ioyfqqok := evLvls) (ev_gkizwbda := evCan)
        (ev_edzjiadz := evRec) (hc_gtnunfxa := hcs) .. =>
      obtain ⟨a', rest', hcons, ra, hrest⟩ := Core.RepList.cons_of_load hrep ld
      injection hcons with h1 h2; subst h1 h2
      have subCi : ∀ cl ∈ csCi, cl ∈ calls :=
        fun cl hcl => hsub cl (by rw [hcs]; simp [hcl])
      obtain ⟨extCi, rawBytes, cp, blobs, hh_p, ha_p, hde_p, -, -, -, hrawRes⟩ :=
        Ingress.get_ci_spec (RomBound.bounded_mono hbd subCi) ra evCi
      obtain ⟨m0, hm0, hpos56, ha0, hh0⟩ := hat 0 a rfl
      simp only [Nat.add_zero] at hm0 hpos56 ha0 hh0
      have extBranch : Heap.Extends parentHeap levelHeap := by
        match branch with
        | .n1 (hm_nylvawtz := alloc) .. | .other (hm_gkuczwro := alloc) .. =>
          rw [alloc]; exact Heap.Extends.snoc _ _
      have extAll : Heap.Extends h _ :=
        extCi.trans (evHdr.heap_extends.trans (evLookup.heap_extends.trans
          (evMaj.heap_extends.trans (evParent.heap_extends.trans
            (extBranch.trans (evLvls.heap_extends.trans evCan.heap_extends))))))
      have hhat' : ∀ i a', rest[i]? = some a' →
          ∃ m, rs[(pos + 1) + i]? = some m ∧
            (pos + 1) + i < 72057594037927936 ∧
            ixAddr a' = Core.projAddr (Core.Specs.Callees.memberProjInfo (ixAddr rb_b) ((pos + 1) + i) m) ∧
            Hashed calls (Ixon.serConstant
              ⟨Core.Specs.Callees.memberProjInfo (ixAddr rb_b) ((pos + 1) + i) m, #[], #[], #[], #[]⟩) := by
        intro i a' hi
        have h1 := hat (i + 1) a' (by simpa using hi)
        rwa [show pos + (i + 1) = (pos + 1) + i by omega] at h1
      have htail := ih (pos + 1) (by simp only [List.length_cons] at hlen; omega) hhat'
        (fun cl hcl => hsub cl (by rw [hcs]; simp [hcl]))
        (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extAll hrest) evRec
      intro i rc hrc hi_lt
      cases i with
      | succ i' =>
        rw [show pos + (i' + 1) = (pos + 1) + i' by omega] at hrc
        exact htail i' rc hrc (by simp only [List.length_cons] at hi_lt; omega)
      | zero =>
        simp only [Nat.add_zero] at hrc
        have hm0_eq : m0 = .recr rc := Option.some.inj (hm0.symm.trans hrc)
        subst hm0_eq
        have hraw_eq : rawBytes = Ixon.serConstant
            ⟨.rPrj ⟨pos.toUInt64, ixAddr rb_b⟩, #[], #[], #[], #[]⟩ :=
          hS.hashed_inj (Core.hashed_mono subCi hh_p) hh0 (ha_p.trans ha0)
        rw [hraw_eq, Ixon.Verify.deConstantExact_serConstant _
          (Ingress.projConstant_wireWF_rPrj pos.toUInt64 rb_b)] at hde_p
        injection hde_p with hcp_eq; subst hcp_eq
        simp only [Ingress.GetCIRawResult] at hrawRes
        obtain ⟨-, blkBytes, crb', rs', rc', v', hhB, haB, hdeB, -, hrs', hrc', hld', hrawR⟩ := hrawRes
        have hcrb_eq : crb' = crb := record_eq_of_hashed_lv hS subCi hcrb hhB haB hdeB
        subst crb'
        have hrs_eq : rs' = rs := Ixon.ConstantInfo.muts.inj (hrs'.symm.trans hrs)
        subst rs'
        have hpos_eq : pos.toUInt64.toNat = pos := by
          rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        rw [hpos_eq, Array.getElem?_toList, hrc] at hrc'
        injection hrc' with hrm; injection hrm with hrc_eq; subst rc'
        rw [hld'] at ldCi; injection ldCi with hv_eq
        obtain ⟨hnl32, -, -, -, -, -, tyPtr, _, _, _, -, -, hv', raw_ty, _⟩ := hrawR
        have hty_ok : ∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) crb id
            (blockSelf t (ixAddr rb_b) rs)).read rc.typ = .ok E_rd →
            E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true := by
          match Obs.«KernelModeled::check_generated_header».obs evHdr with
          | .run (hv_zoyjsilb := shape') (ev_fwmeaddx := ownerEq) (ev_szazyqwh := fromAddr)
              (ev_tafvrboq := targetEq) (ev_iiwjbhsh := motiveCheck) (ev_fsttmrab := carriersCheck)
              (ev_wpzdvuuy := scopeCheck') (hc_sgljalbe := hcsH) .. =>
            have hsh' : v' = _ := hv_eq.trans shape'
            rw [hv'] at hsh'
            have hf' := (Aiur.Value.construct.inj hsh').2.2
            simp only [List.cons.injEq] at hf'
            obtain ⟨h1', h2', _⟩ := hf'
            rw [← h1', ← h2'] at scopeCheck'
            have extSc : Heap.Extends _ _ :=
              ownerEq.heap_extends.trans <| fromAddr.heap_extends.trans <|
                targetEq.heap_extends.trans <| motiveCheck.heap_extends.trans carriersCheck.heap_extends
            exact validate_reader_levels_lv hbd hnl32 raw_ty extSc scopeCheck'
              (hsub _ (by rw [hcs, hcsH, ← h1', ← h2']; simp))
        exact ⟨hnl32, hty_ok⟩

private theorem check_family_recr_levelsOk_lv {calls : List (Call F)} {t : RoleTable}
    {E₀ E_b : Ixon.Env} {rb_b : Bytes.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {xrc xb xrb r : SV} {h h' : Heap F} {cs : List (Call F)}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcrb : recordOf E₀ (ixAddr rb_b) = some crb) (hrs : crb.info = .muts rs)
    (hrb : Bytes.RepAddressRef addrTy h rb_b xrb)
    (ev : ObsFn W "KernelModeled::check_family" [xrc, xb, xrb] h r h' cs)
    (hsub : ∀ cl ∈ cs, cl ∈ calls) :
    ∀ (k : Nat) (rc : Ixon.Recursor), rs[k]? = some (.recr rc) →
      rc.lvls.toNat < 4294967296 ∧
      (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) crb id
          (blockSelf t (ixAddr rb_b) rs)).read rc.typ = .ok E_rd →
        E_rd.allLevelParamsDefined (List.range rc.lvls.toNat) = true) := by
  match Obs.«KernelModeled::check_family».obs ev with
  | .run (m_hwqtkrfy := m0a) (m_ifxogjfc := m0b) (m_yhdvxgor := m0)
      (m_huvwyube := m1) (m_iqndlvvs := m2) (m_datanwab := m3)
      (ev_spdgszmw := evClean) (ev_yqjbwijz := evOrder) (ev_tffdhkaf := evLoad)
      (ev601 := evLenM) (ev634 := evCntM) (ev664 := evParams)
      (ev_fhwfbkbu := evOrig) (ev_srfmazjk := evNoTR) (ev_khhwlndz := evElim)
      (ev_gewhgzoi := evChkOrig) (ev_yqufphbw := evRecs) (ev_sxtmabtd := evFlat)
      (ev_pwnldugi := evNest) (ev_wgrdxpxq := evLenF) (ev_dowjzuoi := evLt1)
      (ev_qpbvzkmv := evLenR) (ev_ursqbimm := evNoRole) (ev_dhyobyei := evFirst)
      (hm_vjnynkbf := hAllocLvl) (ev_hfldupyl := evBlkLvl) (hm_mpzffpar := hAllocP)
      (ev_jklmnquz := evPeelP) (sg_amvlpzzv := sgCls) (ev_vyyljjue := evLenC)
      (ev_fjigjolm := evAux) (ev_txlftlfq := evRefs) (ev_mijgdqjt := evOwn)
      (ev_eyycsyxm := evGen) (hc1474 := hc) .. =>
    have extToRecs : Heap.Extends h _ :=
      evClean.heap_extends.trans <| evOrder.heap_extends.trans <| evLoad.heap_extends.trans <|
        evLenM.heap_extends.trans <| evCntM.heap_extends.trans <| evParams.heap_extends.trans <|
        evOrig.heap_extends.trans <| evNoTR.heap_extends.trans <| evElim.heap_extends.trans
        evChkOrig.heap_extends
    have extLvl : Heap.Extends m0a m0b := by rw [hAllocLvl]; exact Heap.Extends.snoc _ _
    have extPar : Heap.Extends m0 m1 := by rw [hAllocP]; exact Heap.Extends.snoc _ _
    have extCls : Heap.Extends m2 m3 := by
      match sgCls with
      | .n0 (he_mbothnfu := eq) .. => rw [eq]
      | .other (ev_dnmtlibl := generated) .. => exact generated.heap_extends
    have extRecsToGen : Heap.Extends _ _ :=
      evFlat.heap_extends.trans <| evNest.heap_extends.trans <| evLenF.heap_extends.trans <|
        evLt1.heap_extends.trans <| evLenR.heap_extends.trans <| evNoRole.heap_extends.trans <|
        evFirst.heap_extends.trans <| extLvl.trans <| evBlkLvl.heap_extends.trans <|
        extPar.trans <| evPeelP.heap_extends.trans <| extCls.trans <|
        evLenC.heap_extends.trans <| evAux.heap_extends.trans <| evRefs.heap_extends.trans
        evOwn.heap_extends
    obtain ⟨as, has, hlen, hmem⟩ := family_recs_muts_list_lv hS
      (Bytes.repAddressRef_heapMono₂ addrTy extToRecs hrb) evRecs
      (fun cl hcl => hsub cl (by rw [hc]; simp [hcl])) hcrb hrs
    have hcr := check_generated_recs_levelsOk_lv (t := t) (E_b := E_b) hS hbd hcrb hrs as 0
      (by omega) (fun i a hi => by simpa using hmem i a hi)
      (fun cl hcl => hsub cl (by rw [hc]; simp [hcl]))
      (repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy) extRecsToGen has) evGen
    intro k rc hk
    have hk_lt : k < as.length := by
      have := (Array.getElem?_eq_some_iff.mp hk).1; omega
    exact hcr k rc (by simpa using hk) hk_lt

private theorem memberCheckedLimAt_recr_levelsOk_lv {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ E_b : Ixon.Env} {b : _root_.Address} {cb : Ixon.Constant}
    {ms : Array Ixon.MutConst} {k : Nat} {rc_m : Ixon.Recursor} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hbd : Bounded calls)
    (hcb : recordOf E₀ b = some cb) (hms : cb.info = .muts ms)
    (hk : ms[k]? = some (.recr rc_m))
    (hmc : Claim.MemberCheckedLimAt calls bAddr t b ms k lim) :
    rc_m.lvls.toNat < 4294967296 ∧
    (∀ E_rd, (exprReader t (fun x => E_b.blobs.get? x) cb id (blockSelf t b ms)).read rc_m.typ = .ok E_rd →
      E_rd.allLevelParamsDefined (List.range rc_m.lvls.toNat) = true) := by
  obtain ⟨hk56, m_chk, h'_chk, rc, ap, ptr, v, r_chk, cs_load, cs_chk, ba_p, blobs,
    -, -, -, hld, hrawRes, hsub_ld, ev_chk, hsub_chk⟩ :=
    memberChecked_unpack_lv hS hbd hcb hms hk hmc
  simp only [Ingress.GetCIRawResult, Core.Specs.Callees.memberProjInfo] at hrawRes
  obtain ⟨-, blkBytes, cb', ms', rc', v', hhB, haB, hdeB, -, hms', hrc', hld', hrawR⟩ := hrawRes
  have hcb_eq : cb' = cb := record_eq_of_hashed_lv hS hsub_ld hcb hhB haB hdeB
  subst cb'
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
  subst ms'
  have hidx_eq : (k.toUInt64).toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [hidx_eq, Array.getElem?_toList, hk] at hrc'
  injection hrc' with hr_mc; injection hr_mc with hr_eq; subst rc'
  rw [hld'] at hld; injection hld with hv_eq; subst hv_eq
  obtain ⟨hnl32, -, -, -, -, -, tyPtr, rulesPtr, blkPtr, ba_b, hba_b_eq, rba_b, hv',
    raw_ty, _⟩ := hrawR
  subst hv'
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
    simp [Core.kciEnum] at hv
  | .Defn (hv269 := hv) .. => simp [Core.kciEnum] at hv
  | .Thm (hv526 := hv) .. => simp [Core.kciEnum] at hv
  | .Opaque (hv825 := hv) .. => simp [Core.kciEnum] at hv
  | .Quot (hv1076 := hv) .. => simp [Core.kciEnum] at hv
  | .Induct_n0 (hv1240 := hv) .. | .Induct_other_n0 (hv1240 := hv) ..
  | .Induct_other_other (hv1240 := hv) .. => simp [Core.kciEnum] at hv
  | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
  | .Ctor_other_n0 (hv1989 := hv) .. | .Ctor_other_other (hv1989 := hv) .. => simp [Core.kciEnum] at hv
  | .Rec_n0 (ev14 := e1) (hv2727 := hv) (ev2801 := evval) (hc3093 := hc) .. =>
    injection hv with _ _ hl
    injection hl with h1 hl; injection hl with h2 _
    subst h1 h2
    exact ⟨hnl32, validate_reader_levels_lv hbd hnl32 raw_ty e1.heap_extends evval
      (hsub_chk _ (mem_of_eq_lv hc (by call_mem_lv)))⟩
  | .Rec_other (m2789 := m_val) (m2857 := m_nil) (m2974 := m_cf)
      (ev14 := e1) (hv2727 := hv) (ev2801 := evval) (hm2865 := hmnil)
      (ev2838 := e3) (ev2882 := e4) (ev2912 := e5) (ev2942 := e6)
      (ev2964 := e7) (ev2986 := e8) (ev3157 := evcf) (hc3182 := hc) .. =>
    injection hv with _ _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with h9 _
    subst h9
    have ext_nil : Heap.Extends m_val m_nil := by rw [hmnil]; exact Heap.Extends.snoc _ _
    have ext0_cf : Heap.Extends m_chk m_cf :=
      e1.heap_extends.trans (evval.heap_extends.trans (ext_nil.trans (e3.heap_extends.trans
        (e4.heap_extends.trans (e5.heap_extends.trans (e6.heap_extends.trans
          (e7.heap_extends.trans e8.heap_extends)))))))
    have hcf := check_family_recr_levelsOk_lv (t := t) (E_b := E_b) hS hbd (by rwa [hba_b_eq]) hms
      (Bytes.repAddressRef_heapMono₂ addrTy ext0_cf rba_b) evcf
      (fun cl hcl => hsub_chk cl (mem_of_eq_lv hc (by call_mem_lv))) k rc_m hk
    simpa [hba_b_eq] using hcf

private theorem unitLevelsAndParamsOk_of_topRec_lv {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ E_b : Ixon.Env} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls)
    (r : Claim.TopRec calls bAddr t lim)
    (hlogic : InLogic r.c) :
    OrdinaryUnitLevelsAndParamsOk t E_b r.addr r.c := by
  have hrec : recordOf E₀ r.addr = some r.c := topRec_recordOf_og hH r
  rcases r.hchecked with ⟨ms', hms', hmem⟩ | hchk
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro d hci _; rw [hms'] at hci; cases hci
    · intro ms i d hms hi hdk
      have heq : ms = ms' := Ixon.ConstantInfo.muts.inj (hms.symm.trans hms')
      subst heq
      have hi_lt := (Array.getElem?_eq_some_iff.mp hi).1
      exact memberCheckedLimAt_defnVal_levelsOk_lv hS hbd hrec hms hi hdk (hmem i hi_lt)
    · intro ms i ind hms hi
      have heq : ms = ms' := Ixon.ConstantInfo.muts.inj (hms.symm.trans hms')
      subst heq
      have hi_lt := (Array.getElem?_eq_some_iff.mp hi).1
      exact memberCheckedLimAt_ind_levelsOk_lv hS hbd hrec hms hlogic hi (hmem i hi_lt)
    · intro ms k rc hms hk
      have heq : ms = ms' := Ixon.ConstantInfo.muts.inj (hms.symm.trans hms')
      subst heq
      have hk_lt := (Array.getElem?_eq_some_iff.mp hk).1
      exact memberCheckedLimAt_recr_levelsOk_lv hS hbd hrec hms hk (hmem k hk_lt)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro d hci hdk
      exact checkedLimAt_defnVal_levelsOk_lv hS hbd hrec hci hdk hchk
    · intro ms i d hms _ _
      exact (Claim.checked_not_block hS hrec hms hchk).elim
    · intro ms i ind hms _
      exact (Claim.checked_not_block hS hrec hms hchk).elim
    · intro ms k rc hms _
      exact (Claim.checked_not_block hS hrec hms hchk).elim

private theorem unitLevelsAndParamsOk_of_nonUnit_lv {t : RoleTable} {E_b : Ixon.Env}
    {a : _root_.Address} {c : Ixon.Constant}
    (hnd : ∀ d, c.info ≠ .defn d) (hnm : ∀ ms, c.info ≠ .muts ms) :
    OrdinaryUnitLevelsAndParamsOk t E_b a c :=
  ⟨fun d h _ => (hnd d h).elim,
   fun ms _ _ h _ _ => (hnm ms h).elim,
   fun ms _ _ h _ => (hnm ms h).elim,
   fun ms _ _ h _ => (hnm ms h).elim⟩

private theorem unitLevelsAndParamsOk_of_ordinaryFam_lv {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ E_b : Ixon.Env} {g : Nat} {B rb : _root_.Address} {crb : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls) (hnoColl : ¬ HashConflict calls)
    (hfb : ordinaryFamOf calls bAddr t g B = some rb)
    (hcrb : recordOf E₀ rb = some crb) :
    OrdinaryUnitLevelsAndParamsOk t E_b rb crb := by
  obtain ⟨crb', rs, hR, -, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
  have ec : crb' = crb := Option.some.inj (hR.record.symm.trans hcrb)
  subst ec
  have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hfb
  obtain ⟨rc, blk, recBlk, out, h0, h1, csFam, own, recA, _, _, _, _, hrecA, hrbEq, _, ev, hsub, _⟩ := hcf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd _; rw [hR.muts] at hd; cases hd
  · intro ms i d hms hi _
    have ems : ms = rs := Ixon.ConstantInfo.muts.inj (hms.symm.trans hR.muts)
    subst ems
    obtain ⟨rc', hbad⟩ := hR.recs (.defn d) (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi))
    cases hbad
  · intro ms i ind hms hi
    have ems : ms = rs := Ixon.ConstantInfo.muts.inj (hms.symm.trans hR.muts)
    subst ems
    obtain ⟨rc', hbad⟩ := hR.recs (.indc ind) (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi))
    cases hbad
  · intro ms k rc' hms hk
    have ems : ms = rs := Ixon.ConstantInfo.muts.inj (hms.symm.trans hR.muts)
    subst ems
    have hres := check_family_recr_levelsOk_lv (t := t) (E_b := E_b) hS hbd
      (by rwa [hrbEq]) hR.muts hrecA ev hsub k rc' hk
    simpa [hrbEq] using hres

/-- **Unconditional `OrdinaryLevelsParams t (Rs (g + 1))`**: lifts `hb.facts.levelsParams`
from `Rs g` to `Rs (g + 1)` by discharging `OrdinaryUnitLevelsAndParamsOk` on every new unit of
group `g`. -/
theorem ordinaryGroupStore'_levelsParams_uncond {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env)
    (hclR' : UsedClosed (Rs (g + 1))) :
    OrdinaryLevelsParams t (Rs (g + 1)) := by
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have htwf : t.wf = true := hb.facts.envInv.tableWf
  have hax := ordinaryAxiomRolesDeclared_of_validated hH hrun.validated
  have hP := ordinaryPayloadFacts_of_run hrun
  have hnoColl : ¬ HashConflict calls := by
    rintro ⟨b₁, b₂, h1, h2, hne, hbl⟩
    exact hne (hS.hashed_inj h1 h2 hbl)
  have hR : Rs g = ordinaryGroupStore' calls bAddr t E₀ g := hrun.rsDef g
  have hR' : Rs (g + 1) = ordinaryGroupStore' calls bAddr t E₀ (g + 1) := hrun.rsDef (g + 1)
  have hle : ∀ a c, recordOf (Rs g) a = some c → recordOf (Rs (g + 1)) a = some c := by
    intro a c h
    rw [hR] at h; rw [hR']
    obtain ⟨hs, hE⟩ := (ordinaryGroupStore'_recordOf hrun.basisLoaded hg6).mp h
    exact (ordinaryGroupStore'_recordOf hrun.basisLoaded (Nat.le_succ_of_le hg6)).mpr
      ⟨ordinaryStoredBelow_succ hs, hE⟩
  obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
  have hnewUnit : ∀ (E : Ixon.Env) (a : _root_.Address) (c : Ixon.Constant),
      GroupNew (Rs g) (Rs (g + 1)) a → recordOf (Rs (g + 1)) a = some c →
      OrdinaryUnitLevelsAndParamsOk t E a c := by
    intro E a c hnew hc
    have hE : recordOf E₀ a = some c := by
      rw [hR'] at hc; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hc).2
    by_cases hdm : (∃ d, c.info = .defn d) ∨ (∃ ms, c.info = .muts ms)
    · have hnp : ¬ IsProj c := by
        rcases hdm with ⟨d, hd⟩ | ⟨ms, hms⟩
        · exact standalone_not_proj (Or.inl ⟨d, hd⟩)
        · exact fun hp => proj_not_block hp ⟨ms, hms⟩
      have hna : ∀ ax, c.info ≠ .axio ax := by
        intro ax hax'
        rcases hdm with ⟨d, hd⟩ | ⟨ms, hms⟩
        · rw [hd] at hax'; cases hax'
        · rw [hms] at hax'; cases hax'
      obtain ⟨_, _, hadd, _⟩ := new_ordinaryGroupStore'_ogc hrun.basisLoaded hg6 (hR ▸ hR' ▸ hnew)
      rcases hadd with (hra | ⟨B, cb, hB, hcb, hblk, hca⟩ | ⟨ro, _, hs, hadx⟩) | hpay
      · obtain ⟨rA, -, hrAa⟩ := hra.listed hH hw
        have hsafe := ordinaryGroupReach_safe hS hH hrun.validated hax hg hw hra
        have hrAc : rA.c = c := by
          have h1 := topRec_recordOf_og hH rA; rw [hrAa, hE] at h1; exact (Option.some.inj h1).symm
        have hlog : InLogic rA.c := by
          rw [hrAc]; exact (hsafe c hE).1
        have hu := unitLevelsAndParamsOk_of_topRec_lv (E_b := E) hS hH hrun.bounded rA hlog
        rwa [hrAa, hrAc] at hu
      · exact (hnp (constAddrOf_walkBlock_rec_ogc hS hH hw hB hcb hblk hca hE).1).elim
      · obtain ⟨c₂, ax, hc₂, hi, -⟩ := hax ro hs a hadx
        have ec : c₂ = c := Option.some.inj (hc₂.symm.trans hE)
        exact (hna ax (ec ▸ hi)).elim
      · rcases hpay with hpr | ⟨B, cb, hB, hcb, hblk, hca⟩
        · rcases ordinaryPayReach_cases hrun htwf hg6 hg hw hpr with
            ⟨B, hfb, -⟩ | ⟨recs, _, rA, -, hrAa, hsafeA, -⟩ | ⟨B, child, hch, hloc, -⟩
          · exact unitLevelsAndParamsOk_of_ordinaryFam_lv hS hH hrun.bounded hnoColl hfb hE
          · have hrAc : rA.c = c := by
              have h1 := topRec_recordOf_og hH rA; rw [hrAa, hE] at h1; exact (Option.some.inj h1).symm
            have hlog : InLogic rA.c := by
              rw [hrAc]; exact (hsafeA c hE).1
            have hu := unitLevelsAndParamsOk_of_topRec_lv (E_b := E) hS hH hrun.bounded rA hlog
            rwa [hrAa, hrAc] at hu
          · have ec : child = c := Option.some.inj (hch.symm.trans hE)
            obtain ⟨_, _, _, hproj, -⟩ := localMemberGetCI_canonical_ogc hS hH hch hloc
            exact (hnp (ec ▸ hproj)).elim
        · exact (hnp (constAddrOf_payBlock_rec_ogc hP hg6 hg hB hcb hblk hca hE).1).elim
    · exact unitLevelsAndParamsOk_of_nonUnit_lv
        (fun d hd => hdm (Or.inl ⟨d, hd⟩)) (fun ms hms => hdm (Or.inr ⟨ms, hms⟩))
  intro E hRE
  obtain ⟨hlvPrev, hparPrev⟩ := hb.facts.levelsParams E (fun y c hy => hRE y c (hle y c hy))
  have hrec' : ∀ a c, Binding.FamilyFlat.Held (Rs (g + 1)) a → recordOf E a = some c →
      recordOf (Rs (g + 1)) a = some c := by
    intro a c ha hcE
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp ha
    have ec : c' = c := Option.some.inj ((hRE a c' hc').symm.trans hcE)
    exact ec ▸ hc'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a c d ha hcE hci hdk
    have hc' := hrec' a c ha hcE
    cases h0 : recordOf (Rs g) a with
    | some c0 =>
      exact hlvPrev.defnVal a c d (by rw [Binding.FamilyFlat.Held, h0]; rfl) hcE hci hdk
    | none =>
      exact (hnewUnit E a c ⟨by rw [hc']; rfl, h0⟩ hc').defnVal d hci hdk
  · intro a c p cb ms d ha hcE hci hcbE hms hi hdk
    have hc' := hrec' a c ha hcE
    have hpbHeld : Binding.FamilyFlat.Held (Rs (g + 1)) p.block := by
      simpa [Ix.Cert.ownerOf, hci] using (hclR'.1 a c hc').1
    have hcb' := hrec' p.block cb hpbHeld hcbE
    cases h0 : recordOf (Rs g) p.block with
    | some cb0 =>
      have ecb0 : cb0 = cb := Option.some.inj ((hle p.block cb0 h0).symm.trans hcb')
      have hmem0 := (hb.shape.usedClosed.2 p.block cb0 ms h0 (ecb0 ▸ hms) p.idx.toNat (.defn d) hi).1
      have hmemE := hRE _ _ (hle _ _ hmem0)
      have hidxEq : p.idx.toNat.toUInt64.toNat = p.idx.toNat := by
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt p.idx.toNat_lt
      exact hlvPrev.dPrjVal (memberAddr p.block p.idx.toNat (.defn d))
        (memberProjection p.block p.idx.toNat (.defn d)) ⟨p.idx.toNat.toUInt64, p.block⟩ cb ms d
        (by rw [Binding.FamilyFlat.Held, hmem0]; rfl) hmemE rfl hcbE hms (by rwa [hidxEq]) hdk
    | none =>
      exact (hnewUnit E p.block cb ⟨by rw [hcb']; rfl, h0⟩ hcb').mutDefn ms p.idx.toNat d hms hi hdk
  · intro a c p cb ms ind ha hcE hci hcbE hms hi
    have hc' := hrec' a c ha hcE
    have hpbHeld : Binding.FamilyFlat.Held (Rs (g + 1)) p.block := by
      simpa [Ix.Cert.ownerOf, hci] using (hclR'.1 a c hc').1
    have hcb' := hrec' p.block cb hpbHeld hcbE
    cases h0 : recordOf (Rs g) p.block with
    | some cb0 =>
      have ecb0 : cb0 = cb := Option.some.inj ((hle p.block cb0 h0).symm.trans hcb')
      have hmem0 := (hb.shape.usedClosed.2 p.block cb0 ms h0 (ecb0 ▸ hms) p.idx.toNat (.indc ind) hi).1
      have hmemE := hRE _ _ (hle _ _ hmem0)
      have hidxEq : p.idx.toNat.toUInt64.toNat = p.idx.toNat := by
        rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt p.idx.toNat_lt
      exact hlvPrev.indTy (memberAddr p.block p.idx.toNat (.indc ind))
        (memberProjection p.block p.idx.toNat (.indc ind)) ⟨p.idx.toNat.toUInt64, p.block⟩ cb ms ind
        (by rw [Binding.FamilyFlat.Held, hmem0]; rfl) hmemE rfl hcbE hms (by rwa [hidxEq])
    | none =>
      exact ((hnewUnit E p.block cb ⟨by rw [hcb']; rfl, h0⟩ hcb').mutInd ms p.idx.toNat ind hms hi).1
  · intro b cb ms i ind j ct hbH hcbE hms hi hj
    have hcb' := hrec' b cb hbH hcbE
    cases h0 : recordOf (Rs g) b with
    | some cb0 =>
      exact hlvPrev.ctorTy b cb ms i ind j ct (by rw [Binding.FamilyFlat.Held, h0]; rfl) hcbE hms hi hj
    | none =>
      have hct := ((hnewUnit E b cb ⟨by rw [hcb']; rfl, h0⟩ hcb').mutInd ms i ind hms hi).2.1 j ct hj
      exact ⟨hct.1, hct.2.1⟩
  · intro rb crb rs k r hrb hcrbE hrs hk
    have hcrb' := hrec' rb crb hrb hcrbE
    cases h0 : recordOf (Rs g) rb with
    | some crb0 =>
      exact hlvPrev.recr rb crb rs k r (by rw [Binding.FamilyFlat.Held, h0]; rfl) hcrbE hrs hk
    | none =>
      exact (hnewUnit E rb crb ⟨by rw [hcrb']; rfl, h0⟩ hcrb').mutRecr rs k r hrs hk
  · intro b cb ms i ind j ct hbH hcbE hms hi hj
    have hcb' := hrec' b cb hbH hcbE
    cases h0 : recordOf (Rs g) b with
    | some cb0 =>
      exact hparPrev.ctorParams b cb ms i ind j ct (by rw [Binding.FamilyFlat.Held, h0]; rfl) hcbE hms hi hj
    | none =>
      exact (((hnewUnit E b cb ⟨by rw [hcb']; rfl, h0⟩ hcb').mutInd ms i ind hms hi).2.1 j ct hj).2.2
  · intro b cb ms i₁ i₂ ind₁ ind₂ hbH hcbE hms hi₁ hi₂
    have hcb' := hrec' b cb hbH hcbE
    cases h0 : recordOf (Rs g) b with
    | some cb0 =>
      exact hparPrev.blockParams b cb ms i₁ i₂ ind₁ ind₂
        (by rw [Binding.FamilyFlat.Held, h0]; rfl) hcbE hms hi₁ hi₂
    | none =>
      exact ((hnewUnit E b cb ⟨by rw [hcb']; rfl, h0⟩ hcb').mutInd ms i₁ ind₁ hms hi₁).2.2 i₂ ind₂ hi₂

end LevelsSection33

/-! #### 3.4 Unconditional `OrdinaryGroupBridgeFacts` and `ordinaryGroupGraph_uncond` -/

section BridgeSection34

set_option maxHeartbeats 2400000

private theorem keyOf_ne_projTable_ogc (t : RoleTable) (a : _root_.Address)
    (tbl : Ix.Kernel.ProjTable .anon) :
    keyOf t a ≠ (ConstantInfo.projInfo tbl).name := by
  unfold keyOf ConstantInfo.name ConstantInfo.toConstantVal Ix.Kernel.projTableName Ix.Kernel.auxKey
  cases t.bound.find? (fun p => p.2 == a) <;> simp

private theorem storedAs_name_ogc {ci ci₀ : ConstantInfo .anon} (h : StoredAs ci ci₀) :
    ci.name = ci₀.name := by
  cases ci <;> cases ci₀ <;> simp [StoredAs] at h ⊢ <;> first | exact h.1 | exact h.1.1

private theorem readsIn_name_ogc {t : RoleTable} {E : Ixon.Env} {a : _root_.Address}
    {ci₀ : ConstantInfo .anon} (h : Reads t E a ci₀) : ci₀.name = keyOf t a := by
  obtain ⟨c, -, hrec⟩ := h
  cases hi : c.info with
  | defn d =>
    rw [hi] at hrec
    obtain ⟨-, _, _, -, -, hshape⟩ := hrec
    cases hk : d.kind with
    | defn => rw [hk] at hshape; obtain ⟨_, rfl⟩ := hshape; rfl
    | thm => rw [hk] at hshape; subst hshape; rfl
    | opaq => rw [hk] at hshape; subst hshape; rfl
  | axio ax =>
    rw [hi] at hrec; obtain ⟨-, -, _, -, rfl⟩ := hrec; rfl
  | quot q =>
    rw [hi] at hrec
    obtain ⟨_, -, hhit, hslot⟩ := hrec
    cases hqk : q.kind <;>
      (rw [hqk] at hhit hslot;
       simp [quotSlot, Ix.Kernel.quotPinHit, Ix.Kernel.QuotKind.slot,
         Ix.Kernel.BasisKind.declsA, Ix.Kernel.ConstantVal.canonEq] at hhit hslot;
       subst hslot;
       have hnm := congrArg ConstantVal.name hhit;
       simp [ConstantVal.canon, ConstantInfo.name, ConstantInfo.toConstantVal,
         Ix.Kernel.BasisKind.decls] at hnm ⊢;
       exact hnm.symm)
  | recr rc =>
    rw [hi] at hrec
    obtain ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩ := hrec
    rfl
  | dPrj p =>
    rw [hi] at hrec
    obtain ⟨_, _, d, -, _, _, -, -, hshape⟩ := hrec
    cases hk : d.kind with
    | defn => rw [hk] at hshape; obtain ⟨_, rfl⟩ := hshape; rfl
    | thm => rw [hk] at hshape; subst hshape; rfl
    | opaq => rw [hk] at hshape; subst hshape; rfl
  | iPrj p =>
    rw [hi] at hrec; obtain ⟨_, _, _, -, _, _, -, rfl⟩ := hrec; rfl
  | cPrj p =>
    rw [hi] at hrec; obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, _, -, rfl⟩ := hrec; rfl
  | rPrj p =>
    rw [hi] at hrec
    obtain ⟨_, _, _, -, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩ := hrec
    rfl
  | muts _ => rw [hi] at hrec; exact hrec.elim

private theorem readsIn_record_ogc {t : RoleTable} {E : Ixon.Env} {a : _root_.Address}
    {ci₀ : ConstantInfo .anon} (h : Reads t E a ci₀) : (recordOf E a).isSome = true := by
  obtain ⟨c, hc, -⟩ := h
  rw [hc]; rfl

private theorem recordOf_of_storeLe_ogc {R₁ R₂ : Ixon.Env} (hle : GroupStoreLe R₁ R₂)
    {a : _root_.Address} {c : Ixon.Constant} (h : recordOf R₁ a = some c) :
    recordOf R₂ a = some c := by
  unfold recordOf at h ⊢
  cases hg : R₁.consts.get? a with
  | none => rw [hg] at h; cases h
  | some lc =>
    rw [hg] at h
    rw [hle.1 a lc hg]
    exact h

private theorem ordinaryRecordsAt_consts_ogc {R : Ixon.Env} {P : _root_.Address → Prop}
    [DecidablePred P] {a : _root_.Address} {lc : Ixon.LazyConstant} :
    (ordinaryRecordsAt R P).consts.get? a = some lc ↔ P a ∧ R.consts.get? a = some lc := by
  unfold ordinaryRecordsAt
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_filter', ← Std.HashMap.get?_eq_getElem?]
  cases h : R.consts.get? a with
  | none => simp
  | some v =>
    by_cases hp : P a
    · simp [hp, Option.filter]
    · simp [hp, Option.filter]

private theorem closureStoreOf_le_left_ogc {t : RoleTable} {g : Nat} {R R' : Ixon.Env}
    (hle : GroupStoreLe R R') : GroupStoreLe R (closureStoreOf t g R R') := by
  classical
  refine ⟨fun a lc h => ordinaryRecordsAt_consts_ogc.mpr ⟨?_, hle.1 a lc h⟩, fun a b h => hle.2 a b h⟩
  rintro ⟨-, hsome, hnone⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
  unfold recordOf at hc hnone
  rw [hle.1 a lc h] at hc
  rw [h] at hnone
  rw [hnone] at hc; cases hc

private theorem closureStoreOf_le_right_ogc {t : RoleTable} {g : Nat} {R R' : Ixon.Env} :
    GroupStoreLe (closureStoreOf t g R R') R' := by
  classical
  exact ⟨fun _ _ h => (ordinaryRecordsAt_consts_ogc.mp h).2, fun _ _ h => h⟩

private theorem ordinaryGroupStore'_consts_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀) {g : Nat} (hg : 6 ≤ g)
    {a : _root_.Address} {lc : Ixon.LazyConstant} :
    (ordinaryGroupStore' calls bAddr t E₀ g).consts.get? a = some lc ↔
      OrdinaryStoredBelow calls bAddr t E₀ g a ∧ E₀.consts.get? a = some lc := by
  classical
  unfold ordinaryGroupStore'
  by_cases h6 : g ≤ 6
  · simp only [h6, ↓reduceIte]
    have eg : g = 6 := by omega
    subst eg
    constructor
    · intro h; exact ⟨Or.inl (by rw [h]; rfl), hb a lc h⟩
    · rintro ⟨hs, hE⟩
      rcases hs with hs | ⟨k, hk6, hk, -⟩
      · obtain ⟨lc', hlc'⟩ := Option.isSome_iff_exists.mp hs
        have hE' := hb a lc' hlc'
        rw [hE] at hE'; rw [hlc']; exact hE'.symm
      · omega
  · simp only [h6, ↓reduceIte]
    exact ordinaryRecordsAt_consts_ogc

private theorem ordinaryGroupStore'_mono_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀) {g : Nat} (hg6 : 6 ≤ g) :
    GroupStoreLe (ordinaryGroupStore' calls bAddr t E₀ g)
      (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) := by
  constructor
  · intro a lc h
    obtain ⟨hs, hE⟩ := (ordinaryGroupStore'_consts_ogc hb hg6).mp h
    refine (ordinaryGroupStore'_consts_ogc hb (Nat.le_succ_of_le hg6)).mpr ⟨?_, hE⟩
    rcases hs with h1 | ⟨k, hk6, hk, hadd⟩
    · exact Or.inl h1
    · exact Or.inr ⟨k, hk6, by omega, hadd⟩
  · intro a b h
    unfold ordinaryGroupStore' at h ⊢
    by_cases h6 : g ≤ 6
    · simp only [h6, ↓reduceIte] at h
      have h' : basisStore.blobs.get? a = none := TableInhabit.emptyStore_blobs a
      rw [h'] at h; cases h
    · simp only [h6, ↓reduceIte] at h
      have h6' : ¬ g + 1 ≤ 6 := by omega
      simp only [h6', ↓reduceIte]
      exact h

private theorem inLogic_of_isProj_ogc {c : Ixon.Constant} (hp : IsProj c) : InLogic c := by
  rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [InLogic, h]

private theorem proj_not_axiom_ogc {c : Ixon.Constant} {ax : Ixon.Axiom}
    (hp : IsProj c) (hi : c.info = .axio ax) : False := by
  rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hi] at h <;> cases h

private theorem proj_not_quot_ogc {c : Ixon.Constant} {q : Ixon.Quotient}
    (hp : IsProj c) (hi : c.info = .quot q) : False := by
  rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [hi] at h <;> cases h

set_option maxRecDepth 100000 in
private theorem pinnedBasis_role_in_basisOrder_ogc :
    ∀ k : Ix.Kernel.BasisKind,
      (k.declsA (md := .anon)).all (fun (ci : Ix.Kernel.ConstantInfo .anon) =>
        match ci.name with
        | .role r => TableInhabit.basisRoleOrder.contains r
        | _ => false) = true := by
  intro k; cases k <;> decide

set_option maxRecDepth 100000 in
private theorem basisRoleOrder_mem_prelude_ogc :
    ∀ r ∈ TableInhabit.basisRoleOrder, r ∈ IxVM.Consistency.preludeRoles := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem walked_lt6_in_basisOrder_ogc :
    ∀ r : Ix.Kernel.Role, IxVM.Consistency.walkedRole r = true →
      Ix.SpecDigest.groupOf r < 6 → r ∈ TableInhabit.basisRoleOrder := by
  intro r; cases r <;> decide

private theorem basisRoleOrder_in_basisStore_ogc {t : RoleTable} (hpre : PreludePinned t)
    {r : Ix.Kernel.Role} {a : _root_.Address}
    (hr : r ∈ TableInhabit.basisRoleOrder) (ha : t.addressOf? r = some a) :
    (basisStore.consts.get? a).isSome = true := by
  have hdef := List.all_eq_true.mp basisRoles_in_basisRows_ogc r hr
  simp only [List.any_eq_true, beq_iff_eq] at hdef
  obtain ⟨e, he, hra⟩ := hdef
  have hta : t.addressOf? r = some e.1 := by
    obtain ⟨b₀, t₀, hdef, hadm, heq⟩ := hpre
    rw [heq r (basisRoleOrder_mem_prelude_ogc r hr), RoleVal.admitBinding_committedDefault hdef hadm]
    exact hra
  have hae : a = e.1 := Option.some.inj (ha.symm.trans hta)
  rw [hae]
  have hre := StoreInhabit.store_record_of_mem he
  unfold recordOf at hre
  cases hgt : basisStore.consts.get? e.1 with
  | none => rw [hgt] at hre; cases hre
  | some _ => rfl

private theorem not_storedAt_of_groupNew_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    {g : Nat} (hg6 : 6 ≤ g)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env)
    {a : _root_.Address}
    (hnew : GroupNew (Rs g) (Rs (g + 1)) a) :
    ¬ StoredAt t env a := by
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have htwf : t.wf = true := hb.facts.envInv.tableWf
  rintro ⟨ci, hci, hname⟩
  have hmemC : ci ∈ (claimedEnv env).consts := by
    rw [hb.facts.envInv.clean.claimed]; exact hci
  rcases hb.shape.reading.provenance ci hmemC with ⟨tbl, rfl⟩ | hpin | ⟨a', hk⟩
  · exact keyOf_ne_projTable_ogc t a tbl hname.symm
  · obtain ⟨kind, hkind⟩ := hpin
    have hall := List.all_eq_true.mp (pinnedBasis_role_in_basisOrder_ogc kind) ci hkind
    cases hn : ci.name with
    | role r =>
      rw [hn] at hall hname
      have hrOrd : r ∈ TableInhabit.basisRoleOrder := by simpa using hall
      have haddr : t.addressOf? r = some a := Core.addressOf_of_keyOf htwf hname.symm
      have hbas := basisRoleOrder_in_basisStore_ogc hrun.preludePinned hrOrd haddr
      obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp hbas
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hnew.1
      have hR' : Rs (g + 1) = ordinaryGroupStore' calls bAddr t E₀ (g + 1) := hrun.rsDef (g + 1)
      have hR : Rs g = ordinaryGroupStore' calls bAddr t E₀ g := hrun.rsDef g
      have hE : recordOf E₀ a = some c := by
        rw [hR'] at hc; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hc).2
      have hRg : recordOf (Rs g) a = some c := by
        rw [hR]
        exact (ordinaryGroupStore'_recordOf hrun.basisLoaded hg6).mpr
          ⟨Or.inl (by rw [hlc]; rfl), hE⟩
      rw [hnew.2] at hRg; cases hRg
    | id _ => rw [hn] at hall; cases hall
    | aux _ _ => rw [hn] at hall; cases hall
  · obtain ⟨-, ci₀, hreads, hstored⟩ := hk
    have hname' : ci.name = keyOf t a' :=
      (storedAs_name_ogc hstored).trans (readsIn_name_ogc hreads)
    have haEq : a' = a := Assembly.keyOf_injective ht (hname'.symm.trans hname)
    subst haEq
    have hsome : (recordOf (Rs g) a').isSome = true := readsIn_record_ogc hreads
    rw [hnew.2] at hsome; cases hsome

private theorem coveredAt_group_storedAt_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    {g : Nat} (hg6 : 6 ≤ g)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env)
    {x : _root_.Address}
    (hcov : Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x)
    (hok : NeedOk E₀ x) :
    StoredAt t env x := by
  obtain ⟨r, hrAddr, ⟨hwr, hlt⟩ | ⟨hnone, _⟩⟩ := hcov
  · have hltG : Ix.SpecDigest.groupOf r < g :=
      Nat.lt_of_lt_of_le (hlt _ rfl) (roleVal_groupValLimit_le_ogc g)
    obtain ⟨cx, hcxE, hnb, -, -⟩ := hok
    have hbel : OrdinaryStoredBelow calls bAddr t E₀ g x := by
      by_cases h6 : Ix.SpecDigest.groupOf r < 6
      · exact Or.inl (basisRoleOrder_in_basisStore_ogc hrun.preludePinned
          (walked_lt6_in_basisOrder_ogc r hwr h6) hrAddr)
      · exact Or.inr ⟨Ix.SpecDigest.groupOf r, by omega, hltG,
          Or.inl (Or.inl (OrdinaryGroupReach.root (role_mem_roleGroup_ogc r)
            (Or.inl (by rwa [← Claim.walkedRole_eq_roleWalksBound])) hrAddr))⟩
    have hRx : recordOf (Rs g) x = some cx := by
      rw [hrun.rsDef g]
      exact (ordinaryGroupStore'_recordOf hrun.basisLoaded hg6).mpr ⟨hbel, hcxE⟩
    exact hb.facts.allStored x cx hRx (fun ms hms => hnb ⟨ms, hms⟩)
  · cases hnone

private theorem storesAgree_ordinaryGroupStore'_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} (hbl : OrdinaryBasisRowsLoaded E₀) {k : Nat} (hk : 6 ≤ k) :
    StoresAgree (ordinaryGroupStore' calls bAddr t E₀ k) E₀ := by
  refine ⟨fun x c c' hE hR => ?_, fun x b b' hE hR => ?_⟩
  · have hE' := ((ordinaryGroupStore'_recordOf hbl hk).mp hR).2
    exact Option.some.inj (hE.symm.trans hE')
  · unfold ordinaryGroupStore' at hR
    by_cases h6 : k ≤ 6
    · simp only [h6, ↓reduceIte] at hR
      have h' : basisStore.blobs.get? x = none := TableInhabit.emptyStore_blobs x
      rw [h'] at hR; cases hR
    · simp only [h6, ↓reduceIte] at hR
      unfold ordinaryRecordsAt at hR
      exact Option.some.inj (hE.symm.trans hR)

private theorem groupNew_R1_imp_R'_ogc {t : RoleTable} {g : Nat} {R R' : Ixon.Env}
    {a : _root_.Address}
    (hnew : GroupNew R (closureStoreOf t g R R') a) :
    GroupNew R R' a ∧ ¬ GroupRoleUnitAt t g a := by
  classical
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hnew.1
  have hc' : recordOf R' a = some c :=
    recordOf_of_storeLe_ogc closureStoreOf_le_right_ogc hc
  have hnew' : GroupNew R R' a := ⟨by rw [hc']; rfl, hnew.2⟩
  refine ⟨hnew', fun hru => ?_⟩
  unfold closureStoreOf recordOf at hc
  cases hg : (ordinaryRecordsAt R' (fun x => ¬ (GroupRoleUnitAt t g x ∧ GroupNew R R' x))).consts.get? a with
  | none => rw [hg] at hc; cases hc
  | some lc =>
    have h1 := (ordinaryRecordsAt_consts_ogc.mp hg).1
    exact h1 ⟨hru, hnew'⟩

private theorem recordOf_R1_of_not_roleUnit_ogc {t : RoleTable} {g : Nat} {R R' : Ixon.Env}
    {a : _root_.Address} {c : Ixon.Constant}
    (hc : recordOf R' a = some c) (hnru : ¬ GroupRoleUnitAt t g a) :
    recordOf (closureStoreOf t g R R') a = some c := by
  classical
  unfold recordOf at hc
  unfold closureStoreOf recordOf
  cases hg : R'.consts.get? a with
  | none => rw [hg] at hc; cases hc
  | some lc =>
    rw [hg] at hc
    have h1 : (ordinaryRecordsAt R' (fun x => ¬ (GroupRoleUnitAt t g x ∧ GroupNew R R' x))).consts.get? a =
        some lc :=
      ordinaryRecordsAt_consts_ogc.mpr ⟨fun (h : GroupRoleUnitAt t g a ∧ GroupNew R R' a) => hnru h.1, hg⟩
    rw [h1]; exact hc

private theorem closureStoreOf_new_facts_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env) :
    let R := Rs g
    let R' := Rs (g + 1)
    let R₁ := closureStoreOf t g R R'
    (∀ A c, GroupNew R R₁ A → recordOf R₁ A = some c → InLogic c) ∧
    (∀ A c ax, GroupNew R R₁ A → recordOf R₁ A = some c → c.info = .axio ax → False) ∧
    (∀ A c q, GroupNew R R₁ A → recordOf R₁ A = some c → c.info = .quot q → False) ∧
    (∀ A c, GroupNew R R₁ A → recordOf R₁ A = some c → IsProj c →
      ∃ cb, recordOf R₁ (Ix.Cert.ownerOf A c) = some cb ∧ ConstAddrOf (Ix.Cert.ownerOf A c) cb A) := by
  intro R R' R₁
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have htwf : t.wf = true := hb.facts.envInv.tableWf
  have hax := ordinaryAxiomRolesDeclared_of_validated hH hrun.validated
  have hP := ordinaryPayloadFacts_of_run hrun
  have hnoColl : ¬ HashConflict calls := by
    rintro ⟨b₁, b₂, h1, h2, hne, hbl⟩
    exact hne (hS.hashed_inj h1 h2 hbl)
  have hR : R = ordinaryGroupStore' calls bAddr t E₀ g := hrun.rsDef g
  have hR' : R' = ordinaryGroupStore' calls bAddr t E₀ (g + 1) := hrun.rsDef (g + 1)
  obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
  have hInLogicAndNotAxLike : ∀ A c, GroupNew R R₁ A → recordOf R₁ A = some c →
      InLogic c ∧ ¬ IsAxiomLikeOg c := by
    intro A c hnew1 hc1
    obtain ⟨hnew', hnru⟩ := groupNew_R1_imp_R'_ogc hnew1
    have hc' : recordOf R' A = some c := recordOf_of_storeLe_ogc closureStoreOf_le_right_ogc hc1
    have hE : recordOf E₀ A = some c := by
      rw [hR'] at hc'; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hc').2
    have hnewG : GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
        (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) A := hR ▸ hR' ▸ hnew'
    obtain ⟨_, _, hadd, _⟩ := new_ordinaryGroupStore'_ogc hrun.basisLoaded hg6 hnewG
    rcases hadd with (hra | ⟨B, cb, hB, hcb, hblk, hca⟩ | ⟨ro, hro, hs, hadx⟩) | hpay
    · obtain ⟨rA, -, hrAa⟩ := hra.listed hH hw
      have hsafe := ordinaryGroupReach_safe hS hH hrun.validated hax hg hw hra
      have hrAc : rA.c = c := by
        have h1 := topRec_recordOf_og hH rA; rw [hrAa, hE] at h1; exact (Option.some.inj h1).symm
      have hlog : InLogic c := (hsafe c hE).1
      have hnin : ¬ InertAt t A := ordinaryGroupReach_notInert hS hH hrun.validated htwf hg hw hra
      have hnal := topRec_not_axiomLike_new_ogc hS hH hrun.basisLoaded hrun.preludePinned hax hg6
        rA (hrAc ▸ hlog) (hrAa ▸ hnin) (hrAa ▸ hnewG)
      exact ⟨hlog, hrAc ▸ hnal⟩
    · obtain ⟨hpr, -, -⟩ := constAddrOf_walkBlock_rec_ogc hS hH hw hB hcb hblk hca hE
      exact ⟨inLogic_of_isProj_ogc hpr, fun hal => by
        rcases hal with ⟨ax, hi⟩ | ⟨q, hi⟩
        · exact proj_not_axiom_ogc hpr hi
        · exact proj_not_quot_ogc hpr hi⟩
    · exact absurd ⟨ro, hro, hadx, Or.inr hs⟩ hnru
    · rcases hpay with hpr | ⟨B, cb, hB, hcb, hblk, hca⟩
      · rcases ordinaryPayReach_cases hrun htwf hg6 hg hw hpr with
          ⟨B, hfb, -⟩ | ⟨recs, _, rA, -, hrAa, hsafeA, hninA⟩ | ⟨B, child, hch, hloc, -⟩
        · obtain ⟨crb, rs, hRrec, -, hlogR⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
          have ec : crb = c := Option.some.inj (hRrec.record.symm.trans hE)
          subst ec
          refine ⟨hlogR, fun hal => ?_⟩
          rcases hal with ⟨ax, hi⟩ | ⟨q, hi⟩ <;> rw [hRrec.muts] at hi <;> cases hi
        · have hrAc : rA.c = c := by
            have h1 := topRec_recordOf_og hH rA; rw [hrAa, hE] at h1; exact (Option.some.inj h1).symm
          have hlog : InLogic c := (hsafeA c hE).1
          have hnal := topRec_not_axiomLike_new_ogc hS hH hrun.basisLoaded hrun.preludePinned hax hg6
            rA (hrAc ▸ hlog) (hrAa ▸ hninA) (hrAa ▸ hnewG)
          exact ⟨hlog, hrAc ▸ hnal⟩
        · have ec : child = c := Option.some.inj (hch.symm.trans hE)
          obtain ⟨_, _, _, hpr, -⟩ := localMemberGetCI_canonical_ogc hS hH hch hloc
          rw [← ec]
          exact ⟨inLogic_of_isProj_ogc hpr, fun hal => by
            rcases hal with ⟨ax, hi⟩ | ⟨q, hi⟩
            · exact proj_not_axiom_ogc hpr hi
            · exact proj_not_quot_ogc hpr hi⟩
      · obtain ⟨hpr, -, -⟩ := constAddrOf_payBlock_rec_ogc hP hg6 hg hB hcb hblk hca hE
        exact ⟨inLogic_of_isProj_ogc hpr, fun hal => by
          rcases hal with ⟨ax, hi⟩ | ⟨q, hi⟩
          · exact proj_not_axiom_ogc hpr hi
          · exact proj_not_quot_ogc hpr hi⟩
  refine ⟨fun A c hnew hc => (hInLogicAndNotAxLike A c hnew hc).1,
    fun A c ax hnew hc hi => (hInLogicAndNotAxLike A c hnew hc).2 (Or.inl ⟨ax, hi⟩),
    fun A c q hnew hc hi => (hInLogicAndNotAxLike A c hnew hc).2 (Or.inr ⟨q, hi⟩),
    fun A c hnew hc hp => ?_⟩
  obtain ⟨hnew', hnruA⟩ := groupNew_R1_imp_R'_ogc hnew
  have hc' : recordOf R' A = some c := recordOf_of_storeLe_ogc closureStoreOf_le_right_ogc hc
  obtain ⟨cb, hcb', hca⟩ :=
    ordinaryGroupStore'_projMember hS hH hrun.basisLoaded hax hP hg6 hg hw
      A c (hR ▸ hR' ▸ hnew') (hR' ▸ hc') hp
  have hcbR' : recordOf R' (Ix.Cert.ownerOf A c) = some cb := hR'.symm ▸ hcb'
  have hcbE : recordOf E₀ (Ix.Cert.ownerOf A c) = some cb := by
    rw [hR'] at hcbR'; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hcbR').2
  have hnruB : ¬ GroupRoleUnitAt t g (Ix.Cert.ownerOf A c) := by
    rcases hca with ⟨hEq, -⟩ | ⟨ms, _, _, hms, -⟩
    · rw [← hEq]; exact hnruA
    · rintro ⟨r, _, ha, _⟩
      exact roleBound_notBlock_ogc hS
        (hrun.validated _ (groupOf_lt_80_ogc r) r (role_mem_groupRoles_ogc r)) ha hcbE ⟨ms, hms⟩
  exact ⟨cb, recordOf_R1_of_not_roleUnit_ogc hcbR' hnruB, hca⟩

private theorem walk_refs_transitive_walkCallIn_ogc {calls : List (Call F)} {b : _root_.Address}
    {t : RoleTable} {lim : Option Nat} :
    ∀ (refs : List _root_.Address) (i : Nat) {idxs : List Nat}
      {x_rc x_refs x_consts r : SV} {h h' : Heap F} {cs : List (Call F)},
      i + refs.length < 8589934592 →
      Claim.RCLimRep t b lim h x_rc →
      RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem h refs x_refs →
      Claim.RepSortedIdxFrom h idxs i x_consts →
      ObsFn Obs.W "KernelClaim::walk_refs_transitive"
        [x_rc, x_refs, x_consts, .field (i : F)] h r h' cs →
      (∀ cl ∈ cs, cl ∈ calls) →
      ∀ j, (hj : j < refs.length) → i + j ∈ idxs → ¬ Claim.CoveredAt t lim refs[j] →
        ∃ cs_x, WalkCallIn calls b t lim refs[j] cs_x := by
  intro refs
  induction refs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j hj; cases hj
  | cons a rest ih =>
    intro i idxs x_rc x_refs x_consts r h h' cs hbound hrc hrefs hidxs ev hsub
    match Obs.«KernelClaim::walk_refs_transitive».obs ev with
    | .Nil (ld12 := ld12) .. => cases Lib.rep_nil_of_load hrefs ld12
    | .Cons (x_a := x_a) (x_rest := x_rest) (m_sszfdvej := m227) (cs_bixmeype := cs229)
        (cs238 := cs238) (ld12 := ld12) (ev_fibarwuo := evPop) (sg_opqpxwys := sg234)
        (op279 := op279) (ev240 := ev240) (hc281 := hc281) .. =>
      obtain ⟨a', rest', he, ha_head, hrest_rep⟩ := Lib.rep_cons_of_load hrefs ld12
      injection he with h1 h2; subst h1 h2
      have hi_lt56 : i < 72057594037927936 := by simp at hbound; omega
      obtain ⟨rfl, hiff_pop, hidxs_next⟩ := Claim.sorted_pop_spec idxs hi_lt56 hidxs evPop
      have hseg : Heap.Extends h m227 ∧
          (i ∈ idxs → ¬ Claim.CoveredAt t lim a → ∃ cs_x, WalkCallIn calls b t lim a cs_x) := by
        match sg234 with
        | .n1_n0 (cs_aflnesla := cs167) (ev_icqlvczq := ev90) (ev_qjsortre := ev121)
            (ev_uzqslaue := ev155) (ev_zvmflyhp := ev183) (ev_fjnopckc := ev169)
            (hc_ywmagcss := hc207) .. =>
          have ext_pre := ev90.heap_extends.trans (ev121.heap_extends.trans ev155.heap_extends)
          obtain ⟨ext_wc, hwc⟩ :=
            Claim.walk_ctx_lim_spec (hrc.mono ext_pre) (BaseSeams.addr_mono ext_pre ha_head) ev183
          refine ⟨ext_pre.trans (ext_wc.trans ev169.heap_extends), fun _ hnc => ?_⟩
          rcases hwc with rfl | ⟨hcov, -⟩
          · exact ⟨cs167, _, x_a, _, _, _, hrc.mono (ext_pre.trans ext_wc),
              BaseSeams.addr_mono (ext_pre.trans ext_wc) ha_head, ev169,
              fun cl hcl => hsub cl (by rw [hc281, hc207]; simp [hcl])⟩
          · exact (hnc hcov).elim
        | .n1_other (ev_icqlvczq := ev90) (ev_qjsortre := ev121)
            (hne_kcxluxmw := hne208) (he_vvdjdbjt := he215) .. =>
          have ext_ra := ev90.heap_extends
          obtain ⟨-, hv⟩ :=
            Claim.walk_covered_lim_spec (hrc.mono ext_ra) (BaseSeams.addr_mono ext_ra ha_head) ev121
          refine ⟨by rw [he215]; exact ext_ra.trans ev121.heap_extends, fun _ hnc => ?_⟩
          rcases hv with hv0 | hcov
          · exact absurd hv0 hne208
          · exact (hnc hcov).elim
        | .other (hne_yeueqpng := hne217) (he_eemargwo := he224) .. =>
          exact ⟨by subst he224; exact Heap.Extends.refl _, fun hin _ => absurd (hiff_pop.mpr hin) hne217⟩
      obtain ⟨ext1, hhead⟩ := hseg
      have hnext_val : evalBinOp .add (.field (i : F) : SV) (.field 1) = .ok (.field ((i + 1 : Nat) : F)) := by
        simp [evalBinOp, Nat.cast_add]
      have harg_eq := Except.ok.inj (op279.symm.trans hnext_val)
      rw [harg_eq] at ev240
      have htail := ih (i + 1) (by simp at hbound; omega) (hrc.mono ext1)
        (repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ ext1 hrest_rep)
        (hidxs_next.mono ext1) ev240
        (fun cl hcl => hsub cl (by rw [hc281]; simp [hcl]))
      intro j hj hij hnc
      cases j with
      | zero => exact hhead (by simpa using hij) (by simpa using hnc)
      | succ j' =>
        exact htail j' (by simp at hj; omega) (by rw [show i + 1 + j' = i + (j' + 1) by omega]; exact hij)
          (by simpa using hnc)

private theorem validate_role_axiom_walkCallIn_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀)
    {g : Nat} {ro : Ix.Kernel.Role} {a x : _root_.Address}
    (hv : RoleVal.ValidateRoleIn calls bAddr t g ro)
    (hstd : ro ∈ standardAxioms) (had : t.addressOf? ro = some a)
    (hu : UsedRef E₀ a x) (hnc : ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x) :
    ∃ cs_x, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) x cs_x := by
  obtain ⟨h, h', x_rc, x_tbl, r, cs_v, hrc, htbl, ev, hsub⟩ := hv
  have hk : RoleVal.roleSpecKindNat ro = 3 := (RoleVal.specKind_three_iff ro).mpr hstd
  cases Obs.«KernelRoles::validate_role».obs ev with
  | n0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _
  | n6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ev124 _ _ =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    rw [hk] at hsk_f; exact absurd (Aiur.Value.field.inj hsk_f) (by decide)
  | n3 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs288
      ev14 ev47 _ ev80 ev100 _ ev124 ev290 hc323 =>
    obtain ⟨ext_ba, a0, ha_m2, had0⟩ := RoleVal.role_bound_addr_uncond htbl.toTableRep ev14
    have ha0 : a0 = a := Option.some.inj (had0.symm.trans had); subst a0
    have ext_h_m111 : Heap.Extends h m111 :=
      ext_ba.trans (ev47.heap_extends.trans (ev80.heap_extends.trans
        (ev100.heap_extends.trans ev124.heap_extends)))
    match Obs.«KernelRoles::validate_standard_axiom».obs ev290 with
    | .run (m60 := b60) (m128 := b128) (m141 := b141) (m207 := b207) (m192 := b192)
        (m280 := b280) (m_abygsahs := m_sh) (m363 := b363) (cs202 := cs_ld) (cs341 := cs_w)
        (x_refs := x_refs) (v346 := v_idx) (ev72 := e72) (hm136 := hm) (ev109 := e109)
        (ev174 := e174) (ev153 := e153) (ev217 := e217) (ev204 := e204) (ev314 := e314)
        (ev292 := e292) (sg_betjktew := sg_sh) (ev373 := e373) (ev343 := e343)
        (hc388 := hca) .. =>
      have ext_snoc : Heap.Extends b60 b128 := by rw [hm]; exact Heap.Extends.snoc b60 _
      have ext_a : Heap.Extends m111 b141 :=
        e72.heap_extends.trans (ext_snoc.trans (e109.heap_extends.trans
          (e174.heap_extends.trans e153.heap_extends)))
      obtain ⟨ext_ba2, a', ha', had'⟩ :=
        RoleVal.role_bound_addr_uncond ((htbl.mono (ext_h_m111.trans ext_a)).toTableRep) e217
      have ha_eq : a' = a := Option.some.inj (had'.symm.trans had)
      rw [ha_eq] at ha'
      obtain ⟨ext_ld, rawBytes, c, hsz, hh_load, hblk, _, hdeExact, hrep, _⟩ :=
        Claim.load_verified_constant_de ha' e204
      have ext_b : Heap.Extends b192 b280 := e314.heap_extends.trans e292.heap_extends
      have hm_sh : m_sh = b280 := by
        match sg_sh with
        | .Nil (he_hvdubghk := hh) .. => exact hh
        | .Cons (heq_htcsbwbd := heq) .. => exact absurd (Aiur.Value.field.inj heq) zero_ne_one
      subst hm_sh
      obtain ⟨ext_idx, hidxs⟩ := Claim.const_idxs_of_spec (hrep.mono ext_b) e373
      have hrefs_rep :
          RepList Obs.Names.«Lists::Node<&[Field; 32]>» Claim.RepAddrElem b363 c.refs.toList x_refs := by
        obtain ⟨_, _, refsPtr, _, _, hv_c, _, _, hr_list, _, _⟩ := hrep
        injection hv_c with _ _ hargs_c
        simp only [List.cons.injEq] at hargs_c
        rw [← hargs_c.2.2.1] at hr_list
        exact repList_heapMono₂ _ Claim.repAddrElem_heapMono₂ (ext_b.trans ext_idx) hr_list
      have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound rawBytes c hdeExact
      have hrefs_bound : 0 + c.refs.toList.length < 8589934592 := by
        rw [Nat.zero_add, Array.length_toList]
        have : c.refs.size ≤ c.resourceSize := by dsimp [Ixon.Constant.resourceSize]; omega
        omega
      have e343' : ObsFn W "KernelClaim::walk_refs_transitive"
          [x_rc, x_refs, v_idx, .field ((0 : Nat) : F)] b363 r h' cs_w := by
        rw [Nat.cast_zero]; exact e343
      have hrc_w : Claim.RCLimRep t bAddr (some (RoleVal.groupValLimit g)) b363 x_rc :=
        hrc.mono (ext_h_m111.trans (ext_a.trans (ext_ba2.trans (ext_ld.trans
          (ext_b.trans ext_idx)))))
      have hsub_ld : ∀ cl ∈ cs_ld, cl ∈ calls := fun cl hm =>
        hsub cl (by rw [hc323]; simp [show cl ∈ cs288 by rw [hca]; simp [hm]])
      have hsub_w : ∀ cl ∈ cs_w, cl ∈ calls := fun cl hm =>
        hsub cl (by rw [hc323]; simp [show cl ∈ cs288 by rw [hca]; simp [hm]])
      obtain ⟨cE, j, hcE, hjUsed, hjEq⟩ := hu
      have hrec_eq : c = cE :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hcE)
          (Core.hashed_mono hsub_ld hh_load) hblk hdeExact
      subst hrec_eq
      have hjLt : j < c.refs.toList.length := by
        rw [Array.length_toList]
        exact (Array.getElem?_eq_some_iff.mp hjEq).1
      have hjVal : c.refs.toList[j] = x := by
        have h1 : c.refs.toList[j]? = some x := by rw [Array.getElem?_toList]; exact hjEq
        exact Option.some.inj ((List.getElem?_eq_getElem hjLt).symm.trans h1)
      rw [← hjVal] at hnc ⊢
      exact walk_refs_transitive_walkCallIn_ogc c.refs.toList 0 hrefs_bound hrc_w hrefs_rep
        hidxs e343' hsub_w j hjLt (by simpa [Assembly.usedRefIdxs_eq] using hjUsed) hnc

private theorem walkCallIn_of_groupReach_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (htwf : t.wf = true)
    (hval : ∀ k, k < 80 → ∀ r ∈ RoleVal.groupRoles k, RoleVal.ValidateRoleIn calls bAddr t k r)
    {g : Nat} (hg : g < 80) {a : _root_.Address}
    (ha : OrdinaryGroupReach t E₀ g a) :
    ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs := by
  have hvalG : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r := by
    rw [roleGroup_eq_groupRoles_ogc g hg]; exact hval g hg
  induction ha with
  | @root r a hr hwk had =>
    obtain ⟨h, h', x_rc, x_tbl, rv, cs_v, hrc, htbl, ev, hsub⟩ := hvalG r hr
    obtain ⟨a', x_a, r_w, h_w, h_w', cs_w, had', hrc_w, ha_w, ev_w, hsub_w⟩ :=
      RoleVal.validate_role_bound_walk hrc htbl ev hwk
    have haEq : a' = a := Option.some.inj (had'.symm.trans had); subst haEq
    exact ⟨cs_w, x_rc, x_a, r_w, h_w, h_w', hrc_w, ha_w, ev_w,
      fun cl hcl => hsub cl (hsub_w cl hcl)⟩
  | @axiomRef r a x hr hs had hu hns =>
    exact validate_role_axiom_walkCallIn_ogc hS (hvalG r hr) hs had hu
      (OrdinaryAlreadyStoredRole.not_covered hns)
  | @evidenceRef r arr thm x hr hev hprf hu hne hns =>
    obtain ⟨h, h', x_rc, x_tbl, rv, cs_v, hrc, htbl, ev, hsub⟩ := hvalG r hr
    have hspec25 : RoleVal.roleSpecKindNat r = 2 ∨ RoleVal.roleSpecKindNat r = 5 := by
      have heq := RoleVal.evidence_roleHasEquations_of_wf htwf hev
      have haux : ∀ ro : Ix.Kernel.Role, RoleVal.roleHasEquations ro = true →
          RoleVal.roleSpecKindNat ro = 2 ∨ RoleVal.roleSpecKindNat ro = 5 := by
        intro ro; cases ro <;> decide
      exact haux r heq
    rcases hspec25 with h2 | h5
    · have hwb2 : RoleVal.roleWalksBound r = true := by
        have haux : ∀ ro : Ix.Kernel.Role, RoleVal.roleSpecKindNat ro = 2 →
            RoleVal.roleWalksBound ro = true := by intro ro; cases ro <;> decide
        exact haux r h2
      obtain ⟨a, _, _, _, _, _, had, -, -, -, -⟩ := RoleVal.validate_role_bound_walk hrc htbl ev (Or.inl hwb2)
      have hcert := (RoleVal.validate_role_op_certificates_observed hrc htbl ev h2 arr thm a had hev hprf).mono hsub
      obtain ⟨rawBytes, c, hsz, hh, hbl, hde, -, hw⟩ := hcert
      have hrec : recordOf E₀ thm = some c := by
        rw [← hbl]; exact Claim.recordOf_of_hashed hH hh hsz hde
      obtain ⟨c', j, hc', hjUsed, hjEq⟩ := hu
      have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
      subst c'
      have hjLt : j < c.refs.toList.length := by
        rw [Array.length_toList]; exact (Array.getElem?_eq_some_iff.mp hjEq).1
      have hjVal : c.refs.toList[j] = x := by
        have h1 : c.refs.toList[j]? = some x := by rw [Array.getElem?_toList]; exact hjEq
        exact Option.some.inj ((List.getElem?_eq_getElem hjLt).symm.trans h1)
      have hxa : x ≠ a := fun e => hne (e ▸ had)
      have hused' : j ∈ Core.BaseSeams.usedRefIdxs c := by
        rw [Assembly.usedRefIdxs_eq]; exact hjUsed
      obtain ⟨-, h₁, h₂, h₃, x_rc', x_b, rc', r_w, cs_c, cs_w, hrc', hb', evc, evw, hsub_w⟩ :=
        hw j hjLt hused' (hjVal.symm ▸ hxa)
      rw [hjVal] at hb'
      obtain ⟨ext_wc, hwc⟩ :=
        Claim.walk_ctx_lim_spec (lim := some (RoleVal.groupValLimit g)) hrc' hb' evc
      rcases hwc with hrcEq | ⟨hcov, -⟩
      · rw [hrcEq] at evw
        exact ⟨cs_w, x_rc', x_b, r_w, h₂, h₃, hrc'.mono ext_wc,
          BaseSeams.addr_mono ext_wc hb', evw, hsub_w⟩
      · exact absurd hcov (OrdinaryAlreadyStoredRole.not_covered hns)
    · obtain ⟨h_w, h_w', rc, ap, r_w, cs_w, hrc_w, ha_w, ev_w, hsub_w⟩ :=
        RoleVal.validate_role_eqns_evidence_observed hrc htbl ev h5 arr thm hev hprf
      have hwt : WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) thm cs_w :=
        ⟨rc, ap, r_w, h_w, h_w', hrc_w, ha_w, ev_w, fun cl hcl => hsub cl (hsub_w cl hcl)⟩
      obtain ⟨cs_x, -, hwx⟩ :=
        walkCallIn_usedRef hS hwt hu (OrdinaryAlreadyStoredRole.not_covered hns)
      exact ⟨cs_x, hwx⟩
  | @eqnsProof r arr thm hr hk5 hev hprf =>
    obtain ⟨h, h', x_rc, x_tbl, rv, cs_v, hrc, htbl, ev, hsub⟩ := hvalG r hr
    obtain ⟨h_w, h_w', rc, ap, r_w, cs_w, hrc_w, ha_w, ev_w, hsub_w⟩ :=
      RoleVal.validate_role_eqns_evidence_observed hrc htbl ev hk5 arr thm hev hprf
    exact ⟨cs_w, rc, ap, r_w, h_w, h_w', hrc_w, ha_w, ev_w,
      fun cl hcl => hsub cl (hsub_w cl hcl)⟩
  | @eqnsAnchor r ar a hr hk5 har had =>
    obtain ⟨h, h', x_rc, x_tbl, rv, cs_v, hrc, htbl, ev, hsub⟩ := hvalG r hr
    obtain ⟨a', had', h_w, h_w', rc, ap, r_w, cs_w, hrc_w, ha_w, ev_w, hsub_w⟩ :=
      RoleVal.validate_role_eqns_anchors_observed hrc htbl ev hk5 ar har
    have haEq : a' = a := Option.some.inj (had'.symm.trans had); subst haEq
    exact ⟨cs_w, rc, ap, r_w, h_w, h_w', hrc_w, ha_w, ev_w,
      fun cl hcl => hsub cl (hsub_w cl hcl)⟩
  | @ref x y _ hu hns ih =>
    obtain ⟨cs_x, hwx⟩ := ih
    obtain ⟨cs_y, -, hwy⟩ :=
      walkCallIn_usedRef hS hwx hu (OrdinaryAlreadyStoredRole.not_covered hns)
    exact ⟨cs_y, hwy⟩
  | @owner x c _ hc hp ih =>
    obtain ⟨cs_x, hwx⟩ := ih
    obtain ⟨cs_b, -, hwb⟩ := walkCallIn_owner hS hwx hc hp
    exact ⟨cs_b, hwb⟩

private theorem walkCallIn_of_payReach_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls) (htwf : t.wf = true)
    (hval : ∀ k, k < 80 → ∀ r ∈ RoleVal.groupRoles k, RoleVal.ValidateRoleIn calls bAddr t k r)
    {g : Nat} (hg : g < 80) {a : _root_.Address}
    (ha : OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g a) :
    (∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs) ∨
    (∃ B, ordinaryFamOf calls bAddr t g B = some a ∧
      ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs) ∨
    (∃ B child, recordOf E₀ a = some child ∧ LocalMemberGetCI calls child B a ∧
      ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs) := by
  have hnoColl : ¬ HashConflict calls := by
    rintro ⟨b₁, b₂, h1, h2, hne, hbl⟩; exact hne (hS.hashed_inj h1 h2 hbl)
  induction ha with
  | @payload B rb hB hfb =>
    exact Or.inr (Or.inl ⟨B, hfb, walkCallIn_of_groupReach_ogc hS hH htwf hval hg hB⟩)
  | @payloadOf B rb hB hfb ih =>
    rcases ih with ⟨cs_B, hwB⟩ | ⟨B₀, hfb₀, -⟩ | ⟨B₀, child, hch, hloc, -⟩
    · exact Or.inr (Or.inl ⟨B, hfb, cs_B, hwB⟩)
    · exfalso
      obtain ⟨crb₀, rs₀, hR₀, _, _⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb₀
      have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hfb
      obtain ⟨cb, ms, ind₀, _, _, _, _, _, hcbE, hmsB, hm0, -⟩ :=
        checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbd hcf
      have ec : crb₀ = cb := Option.some.inj (hR₀.record.symm.trans hcbE)
      have ems : rs₀ = ms := Ixon.ConstantInfo.muts.inj ((ec ▸ hR₀.muts).symm.trans hmsB)
      obtain ⟨r₀, hbad⟩ := hR₀.recs (.indc ind₀) (ems ▸ Array.mem_toList_iff.mpr (Array.mem_of_getElem? hm0))
      cases hbad
    · exfalso
      obtain ⟨_, _, _, hproj, -⟩ := localMemberGetCI_canonical_ogc hS hH hch hloc
      have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hfb
      obtain ⟨cb, ms, _, _, _, _, _, _, hcbE, hmsB, -⟩ :=
        checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbd hcf
      exact proj_not_block (Option.some.inj (hch.symm.trans hcbE) ▸ hproj) ⟨ms, hmsB⟩
  | @ref x y hx hu hns ih =>
    have hnc := OrdinaryAlreadyStoredRole.not_covered hns
    rcases ih with ⟨cs_x, hwx⟩ | ⟨B, hfb, cs_B, hwB⟩ | ⟨B, child, hch, hlm, -⟩
    · obtain ⟨cs_y, -, hwy⟩ := walkCallIn_usedRef hS hwx hu hnc
      exact Or.inl ⟨cs_y, hwy⟩
    · have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hfb
      obtain ⟨_, ⟨child, hch, hlm⟩ | ⟨_, _, _, _, _, _, cs_y, hwy⟩⟩ :=
        check_family_refs_full_ogc hS hH hcf hu hnc
      · exact Or.inr (Or.inr ⟨B, child, hch, hlm, cs_B, hwB⟩)
      · exact Or.inl ⟨cs_y, hwy⟩
    · exfalso
      obtain ⟨_, _, _, _, _, hrefs⟩ := localMemberGetCI_canonical_ogc hS hH hch hlm
      obtain ⟨cx, i, hcx, _, hi⟩ := hu
      have ec : cx = child := Option.some.inj (hcx.symm.trans hch)
      subst ec
      rw [hrefs] at hi; simp at hi
  | @owner x c hx hc hp ih =>
    rcases ih with ⟨cs_x, hwx⟩ | ⟨B, hfb, -⟩ | ⟨B, child, hch, hlm, cs_B, hwB⟩
    · obtain ⟨cs_b, -, hwb⟩ := walkCallIn_owner hS hwx hc hp
      exact Or.inl ⟨cs_b, hwb⟩
    · exfalso
      obtain ⟨crb, rs, hR, -, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
      have ec : crb = c := Option.some.inj (hR.record.symm.trans hc)
      exact proj_not_block hp ⟨rs, ec ▸ hR.muts⟩
    · have ec : child = c := Option.some.inj (hch.symm.trans hc)
      subst ec
      obtain ⟨_, _, _, _, hownEq, _⟩ := localMemberGetCI_canonical_ogc hS hH hch hlm
      rw [hownEq]
      exact Or.inl ⟨cs_B, hwB⟩

private theorem ordinaryFamCallAtMin_of_walk_ogc {calls : List (Call F)}
    {bAddr : _root_.Address} {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls) (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    {g : Nat} {B : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst}
    {k : Nat} {ind₀ : Ixon.Inductive}
    (hcb : recordOf E₀ B = some cb) (hms : cb.info = .muts ms) (hmk : ms[k]? = some (.indc ind₀))
    (huns0 : ind₀.isUnsafe = false)
    (hnoZero : ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = B → False)
    (hex : ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs) :
    ∃ rb, OrdinaryFamCallAtMin calls bAddr t g B rb := by
  obtain ⟨cs_min, hlen_min, hw_min⟩ := minWalkSize_spec hex
  obtain ⟨rc0, ap0, r0, h0, h0', hrc0, ha0, ev_w, hsub_w⟩ := hw_min
  have hbd_min : Bounded cs_min := RomBound.bounded_mono hbd hsub_w
  obtain ⟨-, recs, hmem_B, -, -⟩ := Claim.run_check_transitive_lim_spec hrc0 ha0 ev_w
  obtain ⟨rB, hrB_mem, hrB_addr⟩ := List.mem_map.mp hmem_B
  have hrB_rec : recordOf E₀ B = some rB.c := by
    rw [← hrB_addr]; exact topRec_recordOf_og hH (rB.mono hsub_w)
  have hrB_c : rB.c = cb := Option.some.inj (hrB_rec.symm.trans hcb)
  have hmcK : Claim.MemberCheckedLimAt cs_min bAddr t B ms k (some (RoleVal.groupValLimit g)) := by
    rcases rB.hchecked with ⟨ms', hms', hmem⟩ | hdir
    · rw [hrB_c, hms] at hms'
      have ems : ms' = ms := Ixon.ConstantInfo.muts.inj hms'.symm
      subst ems
      rw [hrB_addr] at hmem
      exact hmem k (Array.getElem?_eq_some_iff.mp hmk).1
    · exact (Claim.checked_not_block hS (hrB_addr ▸ hcb) hms (hdir.mono hsub_w)).elim
  obtain ⟨h_pa, h_pre, m_chk, h'_chk, rc, x_members, x_block, ap, ptr, v, r_chk,
    cs_pa, cs_load, cs_chk, hmem_rep, ⟨bb, rbb, hbb⟩, ev_pa, -, hsub_pa,
    -, hrc_chk, ev_ld, -, hsub_ld, hld, ev_chk, -, hsub_chk⟩ := hmcK
  subst hbb
  obtain ⟨-, -, -, mc', ba, hget', rba, hba_eq, hh_proj⟩ :=
    Ingress.projection_addr_hashed_spec hmem_rep rbb ev_pa
  have hsub_pa_c : ∀ cl ∈ cs_pa, cl ∈ calls := fun cl hcl => hsub_w cl (hsub_pa cl hcl)
  have hsub_ld_c : ∀ cl ∈ cs_load, cl ∈ calls := fun cl hcl => hsub_w cl (hsub_ld cl hcl)
  have hsub_chk_c : ∀ cl ∈ cs_chk, cl ∈ calls := fun cl hcl => hsub_w cl (hsub_chk cl hcl)
  have hk_lt_gold : k < Aiur.Library.U32.Goldilocks.modulus := by
    have hk_lt := (Array.getElem?_eq_some_iff.mp hmk).1
    have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound rB.rawBytes rB.c rB.hdeExact
    have hmut_pos : ∀ l : List Ixon.MutConst, l.length ≤ (l.map Ixon.MutConst.resourceSize).sum := by
      intro l; induction l with
      | nil => simp
      | cons m rest ih =>
        have h1 : 1 ≤ m.resourceSize := by cases m <;> simp [Ixon.MutConst.resourceSize]
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    have hms_sz : ms.size ≤ rB.c.resourceSize := by
      have h1 := hmut_pos ms.toList
      rw [Array.length_toList] at h1
      simp only [Ixon.Constant.resourceSize, hrB_c, hms, Ixon.ConstantInfo.resourceSize]
      omega
    have hsz := rB.hsz
    unfold Aiur.Library.U32.Goldilocks.modulus; omega
  have hkv : ((k : F)).val = k := ZMod.val_natCast_of_lt hk_lt_gold
  rw [hkv, Array.getElem?_toList, hmk] at hget'
  injection hget' with hmc'_eq; subst mc'
  rw [hkv] at hba_eq hh_proj
  obtain ⟨ext_ld, raw, cp, blobs, hh_h, hba_h, hx_h, -, -, -, hrawRes⟩ :=
    Ingress.get_ci_spec (RomBound.bounded_mono hbd hsub_ld_c) rba ev_ld
  have hraw : raw = Ixon.serConstant ⟨.iPrj ⟨k.toUInt64, ixAddr bb⟩, #[], #[], #[], #[]⟩ :=
    hS.hashed_inj (Core.hashed_mono hsub_ld_c hh_h) (Core.hashed_mono hsub_pa_c hh_proj)
      (hba_h.trans hba_eq)
  rw [hraw, Ixon.Verify.deConstantExact_serConstant _ (Ingress.projConstant_wireWF_iPrj k.toUInt64 bb)] at hx_h
  injection hx_h with hcp_eq; subst cp
  simp only [Ingress.GetCIRawResult] at hrawRes
  obtain ⟨-, blkBytes, cb', ms', ind', v', hhB, haB, hdeB, -, hms', hind', hld', hrawI⟩ := hrawRes
  have hcb_eq : cb' = cb :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hcb)
      (Core.hashed_mono hsub_ld_c hhB) haB hdeB
  subst cb'
  have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
  subst ms'
  have hk64 : k.toUInt64.toNat = k := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by unfold Aiur.Library.U32.Goldilocks.modulus at hk_lt_gold; omega)
  rw [hk64, Array.getElem?_toList, hmk] at hind'
  injection hind' with hi_mc; injection hi_mc with hi_eq; subst ind'
  rw [hld'] at hld; injection hld with hv_eq; subst hv_eq
  obtain ⟨-, -, -, -, -, _, blkPtr, ba_b, hba_b_eq, rba_b, hv', -⟩ := hrawI
  subst hv'
  match Obs.«KernelCheck::check_const».obs ev_chk with
  | .Axiom_n1 (hv37 := hv) .. | .Axiom_other_n0 (hv37 := hv) .. | .Axiom_other_other (hv37 := hv) .. =>
    simp [Core.kciEnum] at hv
  | .Defn (hv269 := hv) .. => simp [Core.kciEnum] at hv
  | .Thm (hv526 := hv) .. => simp [Core.kciEnum] at hv
  | .Opaque (hv825 := hv) .. => simp [Core.kciEnum] at hv
  | .Quot (hv1076 := hv) .. => simp [Core.kciEnum] at hv
  | .Ctor_n0_n0 (hv1989 := hv) .. | .Ctor_n0_other (hv1989 := hv) ..
  | .Ctor_other_n0 (hv1989 := hv) .. | .Ctor_other_other (hv1989 := hv) .. => simp [Core.kciEnum] at hv
  | .Rec_n0 (hv2727 := hv) .. | .Rec_other (hv2727 := hv) .. => simp [Core.kciEnum] at hv
  | .Induct_n0 (m1283 := m1283) (m1333 := m1333) (m1354 := m1354) (m1376 := m1376)
      (m1427 := m1427) (cs1503 := cs_bm)
      (ev14 := ev_iu) (hv1240 := hv) (ev1295 := ev_ws)
      (hm1362 := hm1354) (hm1384 := hm1376) (ev1343 := ev_emb)
      (hm1435 := hm1427) (ev1408 := ev_es) (ev1452 := ev_saf)
      (ev1482 := ev_mk) (ev1505 := evbm) (hc1634 := hc_chk) .. =>
    exfalso
    injection hv with _ _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with hblkPtr _
    subst hblkPtr
    have e1376 : Heap.Extends m1283 m1376 := by rw [hm1376]; exact Heap.Extends.snoc _ _
    have e1354 : Heap.Extends m1376 m1354 := by rw [hm1354]; exact Heap.Extends.snoc _ _
    have e1427 : Heap.Extends m1333 m1427 := by rw [hm1427]; exact Heap.Extends.snoc _ _
    have ext_bm : Heap.Extends m_chk _ :=
      ev_iu.heap_extends.trans <| ev_ws.heap_extends.trans <| e1376.trans <| e1354.trans <|
        ev_emb.heap_extends.trans <| e1427.trans <| ev_es.heap_extends.trans <|
        ev_saf.heap_extends.trans ev_mk.heap_extends
    have sub_bm : ∀ cl ∈ cs_bm, cl ∈ calls :=
      fun cl hcl => hsub_chk_c cl (by rw [hc_chk]; simp [hcl])
    have hnoCol_bm : ¬ View.HashedCollision { env := E₀ } [] cs_bm :=
      fun hc => hnoCol (Core.collision_mono sub_bm hc)
    exact hnoZero blkPtr _ _ cs_bm ba_b evbm hnoCol_bm (RomBound.bounded_mono hbd sub_bm)
      (Bytes.repAddressRef_heapMono₂ addrTy ext_bm rba_b) hba_b_eq
  | .Induct_other_other (hv1240 := hv) (hne1975 := hneUns) .. =>
    exfalso
    injection hv with _ _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with huns _
    simp [Ingress.repBoolField, huns0] at huns
    exact hneUns huns.symm
  | .Induct_other_n0 (m1283 := m1283) (m1333 := m1333) (m1354 := m1354) (m1376 := m1376)
      (m1427 := m1427) (m1701 := m1653) (m1749 := m1701) (m1793 := m1745) (m1841 := m1793)
      (m1854 := m_mb)
      (ev14 := ev_iu) (hv1240 := hv) (ev1295 := ev_ws)
      (hm1362 := hm1354) (hm1384 := hm1376) (ev1343 := ev_emb)
      (hm1435 := hm1427) (ev1408 := ev_es) (ev1452 := ev_saf)
      (ev1482 := ev_mk) (ev1505 := ev_mod) (ev1663 := ev_role)
      (ev1711 := ev_fa) (ev1759 := ev_tele)
      (hm1849 := hm1793) (ev1805 := ev_rsl) (ev1866 := ev_mc) (hc1974 := hc_chk) .. =>
    injection hv with _ _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with _ hl; injection hl with _ hl; injection hl with _ hl
    injection hl with hblkPtr _
    subst hblkPtr
    have e1376 : Heap.Extends m1283 m1376 := by rw [hm1376]; exact Heap.Extends.snoc _ _
    have e1354 : Heap.Extends m1376 m1354 := by rw [hm1354]; exact Heap.Extends.snoc _ _
    have e1427 : Heap.Extends m1333 m1427 := by rw [hm1427]; exact Heap.Extends.snoc _ _
    have e1793 : Heap.Extends m1701 m1793 := by rw [hm1793]; exact Heap.Extends.snoc _ _
    have ext_mb : Heap.Extends m_chk m_mb :=
      ev_iu.heap_extends.trans <| ev_ws.heap_extends.trans <| e1376.trans <| e1354.trans <|
        ev_emb.heap_extends.trans <| e1427.trans <| ev_es.heap_extends.trans <|
        ev_saf.heap_extends.trans <| ev_mk.heap_extends.trans <| ev_mod.heap_extends.trans <|
        ev_role.heap_extends.trans <| ev_fa.heap_extends.trans <| ev_tele.heap_extends.trans <|
        e1793.trans <| ev_rsl.heap_extends.trans ev_mc.heap_extends
    have hmb_mem : (⟨"KernelModeled::check_modeled_block", [rc, blkPtr], m_mb⟩ : Call F) ∈ cs_min :=
      hsub_chk _ (by rw [hc_chk]; simp)
    have hrc_mb := hrc_chk.mono ext_mb
    have hown_mb := Bytes.repAddressRef_heapMono₂ addrTy ext_mb rba_b
    obtain ⟨out_mb, after_mb, cs_mb', ev_mb', hsub_mb', hlt_mb'⟩ := obsFn_call_observed_lt ev_w hmb_mem
    change ObsFn Obs.W "KernelModeled::check_modeled_block" [rc, blkPtr] m_mb out_mb after_mb cs_mb' at ev_mb'
    have hsub_mb'_calls : ∀ cl ∈ cs_mb', cl ∈ calls := fun cl hcl => hsub_w cl (hsub_mb' cl hcl)
    match Obs.«KernelModeled::check_modeled_block».obs ev_mb' with
    | .run (v_duavfotk := loc) (m_dndliurh := mid) (cs53 := cs_fam)
        (ev_wnggyske := ev_loc) (ev55 := ev_fam) (hc80 := hcs_mb') .. =>
      obtain ⟨rawLoc, hld_loc⟩ := locator_load ev_loc
      obtain ⟨_, _, _, _, extLoc, readLoc, hsub_loc⟩ := locator_read ev_fam
      obtain ⟨bytesLoc, _, _, _, _, hszLoc, _, _, hhashLoc, hpinsLoc, hdeLoc, _, _⟩ :=
        Ingress.load_verified_constant_spec (Aiur.Generic.Refinement.Stream.loadValue_extend extLoc hld_loc) readLoc
      have hrecPtr := Ingress.repAddressRef_of_load_digestV (locator_digest ev_loc hld_loc hpinsLoc)
      have hsub_fam_calls : ∀ cl ∈ cs_fam, cl ∈ calls :=
        fun cl hcl => hsub_mb'_calls cl (by rw [hcs_mb']; simp [hcl])
      have hcfMem : (⟨"KernelModeled::check_family", [rc, blkPtr, loc], mid⟩ : Call F) ∈ calls :=
        hsub_mb'_calls _ (by rw [hcs_mb']; simp)
      have hchkRec := (siblings hbd hsub_fam_calls hrecPtr
        (Bytes.repAddressRef_heapMono₂ addrTy ev_loc.heap_extends hown_mb) ev_fam).checked
        (fun ⟨b₁, b₂, h1, h2, hne, hbl⟩ => hne (hS.hashed_inj h1 h2 hbl))
      have hchkRecCopy := hchkRec
      obtain ⟨recBytes, recC, _, _, _, _, _, _, _, _, _, _, _,
        hhRec, hblRec, hdeRec, -⟩ := hchkRecCopy
      have hszRec : recBytes.size < 4294967296 := by
        have hEq : recBytes = ⟨bytesLoc.toArray⟩ :=
          hS.hashed_inj hhRec (Core.hashed_mono (fun cl hcl => hsub_fam_calls cl (hsub_loc cl hcl)) hhashLoc)
            (hblRec.trans rfl)
        rw [hEq]; simpa [ByteArray.size] using hszLoc
      have hlt_fam : cs_fam.length < cs_min.length := by
        have h1 : cs_fam.length < cs_mb'.length := by
          rw [hcs_mb']; simp only [List.length_cons, List.length_append]; omega
        exact Nat.lt_trans h1 hlt_mb'
      exact ⟨ixAddr _, rc, blkPtr, m_mb, loc, mid, after_mb, ba_b, _, cs_min, hlen_min,
        ⟨rc0, ap0, r0, h0, h0', hrc0, ha0, ev_w, hsub_w⟩, hmb_mem, hrc_mb, ⟨_, ev_loc⟩,
        hown_mb, hba_b_eq, hrecPtr, rfl, hchkRec,
        ⟨recBytes, recC, hhRec, hblRec, hszRec, hdeRec⟩,
        out_mb, cs_fam, hcfMem, ev_fam, hsub_fam_calls, hlt_fam⟩

private theorem walkCallIn_of_nonProj_new_R1_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env)
    {a : _root_.Address} {c : Ixon.Constant}
    (hnew : GroupNew (Rs g) (closureStoreOf t g (Rs g) (Rs (g + 1))) a)
    (hc : recordOf E₀ a = some c) (hnp : ¬ IsProj c) :
    (∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs) ∨
    (∃ B, ordinaryFamOf calls bAddr t g B = some a ∧
      ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs) := by
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have htwf : t.wf = true := hb.facts.envInv.tableWf
  have hP := ordinaryPayloadFacts_of_run hrun
  obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
  obtain ⟨hnew', hnru⟩ := groupNew_R1_imp_R'_ogc hnew
  have hR : Rs g = ordinaryGroupStore' calls bAddr t E₀ g := hrun.rsDef g
  have hR' : Rs (g + 1) = ordinaryGroupStore' calls bAddr t E₀ (g + 1) := hrun.rsDef (g + 1)
  obtain ⟨_, _, hadd, _⟩ := new_ordinaryGroupStore'_ogc hrun.basisLoaded hg6 (hR ▸ hR' ▸ hnew')
  rcases hadd with (hra | ⟨B, cb, hB, hcb, hblk, hca⟩ | ⟨ro, hro, hs, hadx⟩) | hpay
  · exact Or.inl (walkCallIn_of_groupReach_ogc hS hH htwf hrun.validated hg hra)
  · exact (hnp (constAddrOf_walkBlock_rec_ogc hS hH hw hB hcb hblk hca hc).1).elim
  · exact absurd ⟨ro, hro, hadx, Or.inr hs⟩ hnru
  · rcases hpay with hpr | ⟨B, cb, hB, hcb, hblk, hca⟩
    · rcases walkCallIn_of_payReach_ogc hS hH hrun.bounded htwf hrun.validated hg hpr with
        hwA | hfamA | ⟨B, child, hch, hloc, -⟩
      · exact Or.inl hwA
      · exact Or.inr hfamA
      · have ec : child = c := Option.some.inj (hch.symm.trans hc)
        obtain ⟨_, _, _, hpr', -⟩ := localMemberGetCI_canonical_ogc hS hH hch hloc
        exact (hnp (ec ▸ hpr')).elim
    · exact (hnp (constAddrOf_payBlock_rec_ogc hP hg6 hg hB hcb hblk hca hc).1).elim

private theorem blockRoute_true_has_indc_ogc {E₀ : Ixon.Env} {B : _root_.Address}
    {cb : Ixon.Constant} (hcb : recordOf E₀ B = some cb) (hroute : Route.blockRoute E₀ B = some true) :
    ∃ (ms : Array Ixon.MutConst) (k : Nat) (ind₀ : Ixon.Inductive),
      cb.info = .muts ms ∧ ms[k]? = some (.indc ind₀) := by
  unfold Route.blockRoute at hroute
  rw [hcb, Option.bind_some] at hroute
  unfold Route.recordRoute at hroute
  cases hci : cb.info with
  | muts ms =>
    rw [hci] at hroute
    dsimp only at hroute
    unfold Route.mutsRoute at hroute
    have hpos : 0 < (ms.toList.filter Core.Specs.Callees.isIndc).length := by
      cases hlen : (ms.toList.filter Core.Specs.Callees.isIndc).length with
      | zero => rw [hlen] at hroute; cases hroute
      | succ _ => omega
    have hne : ms.toList.filter Core.Specs.Callees.isIndc ≠ [] := by
      intro hn; rw [hn] at hpos; cases hpos
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hmIn, hmInd⟩ := List.mem_filter.mp hm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmIn
    rw [Array.getElem?_toList] at hk
    cases m with
    | indc ind₀ => exact ⟨ms, k, ind₀, rfl, hk⟩
    | defn _ | recr _ => simp [Core.Specs.Callees.isIndc, Core.isIndc] at hmInd
  | defn _ | axio _ | quot _ | recr _ | dPrj _ | iPrj _ | cPrj _ | rPrj _ =>
    rw [hci] at hroute; cases hroute

private theorem ordinaryIndBlock_of_checkFamilyCallAt_ogc {calls : List (Call F)}
    {bAddr : _root_.Address} {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat}
    {B rb : _root_.Address}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls)
    (hcf : CheckFamilyCallAt calls bAddr t E₀ lim B rb) :
    OrdinaryIndBlock E₀ B := by
  obtain ⟨cb, ms, ind₀, _, _, _, _, _, hcbE, hms, hm0, -⟩ :=
    checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbd hcf
  have hne : 0 < ms.size := (Array.getElem?_eq_some_iff.mp hm0).1
  obtain ⟨rc, blk, recBlk, out, h0, h1, csFam, own, recA, _, _, hown, hBeq, _, _, _, ev, hsub, _⟩ := hcf
  match Obs.«KernelModeled::check_family».obs ev with
  | .run (m_kfeauwei := mLd) (x_members := xMem) (v588 := vLen) (m589 := mLen) (cs599 := csLen)
      (cs_bsxxrnzi := csLd) (ev_spdgszmw := evClean) (ev_yqjbwijz := evOrder)
      (ev_tffdhkaf := evLd) (ev601 := evLen) (ev634 := evCnt) (heq650 := hcntEq)
      (hc1474 := hcsFam) .. =>
    have extLd : Heap.Extends h0 _ := evClean.heap_extends.trans evOrder.heap_extends
    have subLd : ∀ cl ∈ csLd, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcsFam]; simp [hcl])
    obtain ⟨cb', ms', hbl, hrepM⟩ := Claim.load_block_head
      (Bytes.repAddressRef_heapMono₂ addrTy extLd hown) evLd
    obtain ⟨hcbEq, -⟩ := (hbl.mono subLd).record hS (hBeq ▸ hcbE)
    obtain ⟨bsB, hszB, -, -, hdeB, hblMuts⟩ := hbl
    rw [hcbEq] at hblMuts hdeB
    have ems : ms' = ms := Ixon.ConstantInfo.muts.inj (hblMuts.symm.trans hms)
    subst ms'
    have hmem := Route.membersRep_of_repMutConstList hrepM
    have len' : ObsFn Obs.W (Aiur.Generic.Instance.mk "Lists::length" [.named "Ixon::MutConst" []]).symbol
        [xMem] mLd vLen mLen csLen := by
      rw [Obs.Names.«Lists::length<Ixon::MutConst>».symbol]; exact evLen
    have rows' : RepList (Aiur.Generic.Instance.mk "Lists::Node" [.named "Ixon::MutConst" []]).symbol
        Ingress.RepMutConst mLd ms.toList xMem := by
      rw [Obs.Names.«Lists::Node<Ixon::MutConst>».symbol]; exact hrepM
    obtain ⟨hlenV, heq1⟩ := Lib.Lists.length_spec len' rows'
    subst heq1
    obtain ⟨hcntV, -⟩ := Core.ModeledAux.muts_indc_count_spec hmem evCnt
    have hcastEq : (((ms.toList.filter Core.Specs.Callees.isIndc).length : Nat) : F) = ((ms.toList.length : Nat) : F) :=
      Aiur.Value.field.inj (hcntV.symm.trans (hcntEq.trans hlenV))
    have hle : (ms.toList.filter Core.Specs.Callees.isIndc).length ≤ ms.toList.length :=
      List.length_filter_le _ _
    have hszLt : ms.toList.length < Aiur.Library.U32.Goldilocks.modulus := by
      have hres := Ixon.Verify.ConstantBounds.deConstantExact_resource_bound bsB cb hdeB
      have hmut_pos : ∀ l : List Ixon.MutConst, l.length ≤ (l.map Ixon.MutConst.resourceSize).sum := by
        intro l; induction l with
        | nil => simp
        | cons m rest ih =>
          have h1 : 1 ≤ m.resourceSize := by cases m <;> simp [Ixon.MutConst.resourceSize]
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      have hmsSz : ms.size ≤ cb.resourceSize := by
        have h1 := hmut_pos ms.toList
        rw [Array.length_toList] at h1
        simp only [Ixon.Constant.resourceSize, hms, Ixon.ConstantInfo.resourceSize]
        omega
      unfold Aiur.Library.U32.Goldilocks.modulus
      rw [Array.length_toList]; omega
    have hcntNat : (ms.toList.filter Core.Specs.Callees.isIndc).length = ms.toList.length := by
      have h1 := congrArg ZMod.val hcastEq
      rwa [ZMod.val_natCast_of_lt (Nat.lt_of_le_of_lt hle hszLt),
           ZMod.val_natCast_of_lt hszLt] at h1
    have hallInd : ∀ m ∈ ms.toList, ∃ ind, m = .indc ind := by
      have aux : ∀ l : List Ixon.MutConst, (l.filter Core.Specs.Callees.isIndc).length = l.length →
          ∀ m ∈ l, ∃ ind, m = .indc ind := by
        intro l
        induction l with
        | nil => intro _ _ hm; cases hm
        | cons x xs ih =>
          intro heq m hm
          have hleXs := List.length_filter_le Core.Specs.Callees.isIndc xs
          cases x with
          | indc ind =>
            have hT : Core.Specs.Callees.isIndc (.indc ind) = true := rfl
            rw [List.filter_cons, hT] at heq
            simp only [↓reduceIte, List.length_cons] at heq
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨ind, rfl⟩
            · exact ih (by omega) m hm'
          | defn d =>
            have hF : Core.Specs.Callees.isIndc (.defn d) = false := rfl
            rw [List.filter_cons, hF] at heq
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at heq
            omega
          | recr r =>
            have hF : Core.Specs.Callees.isIndc (.recr r) = false := rfl
            rw [List.filter_cons, hF] at heq
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at heq
            omega
      exact aux ms.toList hcntNat
    exact ⟨cb, ms, hcbE, hms, by omega, hallInd⟩

/-- **Unconditional `OrdinaryGroupBridgeFacts.famModeled`**: every new, unclaimed modeled
inductive block `B` in group `g`'s closure store `R₁` with `Route.blockRoute R₁ B = some true`
is assigned a canonical family record by `ordinaryGroupFam`. -/
theorem ordinaryGroupStore'_famModeled_uncond {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env)
    (hcl₁ : UsedClosed (closureStoreOf t g (Rs g) (Rs (g + 1)))) :
    let R := Rs g
    let R' := Rs (g + 1)
    let R₁ := closureStoreOf t g R R'
    ∀ B cb, GroupNew R R₁ B → Unclaimed (ordinaryGroupFam calls bAddr t env E₀ R R₁ g) B →
      recordOf R₁ B = some cb → Route.blockRoute R₁ B = some true →
      ordinaryGroupFam calls bAddr t env E₀ R R₁ g B ≠ none := by
  intro R R' R₁ B cb hnewB hUB hcb1 hroute1
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hnoColl : ¬ HashConflict calls := by
    rintro ⟨b₁, b₂, h1, h2, hne, hbl⟩; exact hne (hS.hashed_inj h1 h2 hbl)
  have hR : R = ordinaryGroupStore' calls bAddr t E₀ g := hrun.rsDef g
  have hR' : R' = ordinaryGroupStore' calls bAddr t E₀ (g + 1) := hrun.rsDef (g + 1)
  have hle1E : ∀ y cy, recordOf R₁ y = some cy → recordOf E₀ y = some cy := by
    intro y cy hy
    have hy' : recordOf R' y = some cy := recordOf_of_storeLe_ogc closureStoreOf_le_right_ogc hy
    rw [hR'] at hy'; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hy').2
  have hcbE : recordOf E₀ B = some cb := hle1E B cb hcb1
  have hrouteE : Route.blockRoute E₀ B = some true :=
    Binding.FamilyRecon.blockRoute_mono_on hcb1 hcbE (fun a _ b hb => by
      unfold Route.isIndAt at hb ⊢
      cases hr : recordOf R₁ a with
      | none => rw [hr] at hb; cases hb
      | some ca => rw [hr] at hb; rw [hle1E a ca hr]; exact hb) true hroute1
  obtain ⟨ms, kInd, indK, hms, hmk⟩ := blockRoute_true_has_indc_ogc hcbE hrouteE
  obtain ⟨hInLog, -, -, -⟩ := closureStoreOf_new_facts_ogc hrun hg6 hg hb
  have hlogB : InLogic cb := hInLog B cb hnewB hcb1
  have hnpB : ¬ IsProj cb := fun hp => proj_not_block hp ⟨ms, hms⟩
  have hexB : ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs := by
    rcases walkCallIn_of_nonProj_new_R1_ogc hrun hg6 hg hb hnewB hcbE hnpB with hwB | ⟨B₀, hfb₀, -⟩
    · exact hwB
    · exfalso
      obtain ⟨crb₀, rs₀, hR₀, -, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb₀
      have ec0 : crb₀ = cb := Option.some.inj (hR₀.record.symm.trans hcbE)
      have ems0 : rs₀ = ms := Ixon.ConstantInfo.muts.inj ((ec0 ▸ hR₀.muts).symm.trans hms)
      obtain ⟨_, hbad⟩ := hR₀.recs (.indc indK) (ems0 ▸ Array.mem_toList_iff.mpr (Array.mem_of_getElem? hmk))
      cases hbad
  have hunsK : indK.isUnsafe = false := by
    have hsafe := hlogB
    simp [InLogic, hms] at hsafe
    exact (hsafe (.indc indK) (Array.mem_of_getElem? hmk)).1
  obtain ⟨rb₀, hmin₀⟩ :=
    ordinaryFamCallAtMin_of_walk_ogc hS hH hrun.bounded hrun.collisionFree.noCollision
      hcbE hms hmk hunsK
      (fun bp h h' cs b ev hnc hbd' hb' hbEq =>
        hmodeled_of_blockRoute_true_ogc (b₀ := b) (by rw [hbEq]; exact hrouteE)
          bp h h' cs b ev hnc hbd' hb' rfl)
      hexB
  have hcf₀ : CheckFamilyCallAt calls bAddr t E₀ (some (RoleVal.groupValLimit g)) B rb₀ := by
    obtain ⟨rc, blk, h0, loc, mid, after, own, recA, _, _, _, _, hrc, ⟨_, ev_loc⟩, hown, hBeq,
      hrec, hrbeq, _, ⟨recBytes, crb0, hhR, hblR, hszR, hdeR⟩, out, cs_fam, hcfMem, ev_fam, hsub_fam, _⟩ := hmin₀
    have hrecE : recordOf E₀ rb₀ = some crb0 := by
      rw [← hblR]; exact Claim.recordOf_hashed hS hH hhR hszR (Ingress.deConstant_of_deConstantExact hdeR) hdeR
    exact ⟨rc, blk, loc, out, mid, after, cs_fam, own, recA, crb0, hrc.mono ev_loc.heap_extends,
      Bytes.repAddressRef_heapMono₂ addrTy ev_loc.heap_extends hown, hBeq,
      hrec, hrbeq, hcfMem, ev_fam, hsub_fam, hrecE⟩
  have hIndB : OrdinaryIndBlock E₀ B :=
    ordinaryIndBlock_of_checkFamilyCallAt_ogc hS hH hrun.bounded hcf₀
  obtain ⟨cb', ms', hcbE', hms', hsz, hallInd⟩ := hIndB
  have ec' : cb' = cb := Option.some.inj (hcbE'.symm.trans hcbE); subst cb'
  have ems' : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms); subst ms'
  obtain ⟨rb, hfb⟩ := ordinaryFamOf_some_of_call hg6 hg hmin₀.toCall
  have hmin : OrdinaryFamCallAtMin calls bAddr t g B rb := ordinaryFamOf_min_spec hfb ⟨rb₀, hmin₀⟩
  -- `rb` is held in `R₁` (added via `OrdinaryPayReach.payload` or `.payloadOf`) and is `GroupNew R R₁ rb`.
  have hrbInR' : (recordOf R' rb).isSome = true := by
    obtain ⟨crb, rs, hRrec, -, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
    have hbelRb : OrdinaryStoredBelow calls bAddr t E₀ (g + 1) rb := by
      obtain ⟨hnewB', hnruB⟩ := groupNew_R1_imp_R'_ogc hnewB
      obtain ⟨_, _, haddB, _⟩ := new_ordinaryGroupStore'_ogc hrun.basisLoaded hg6 (hR ▸ hR' ▸ hnewB')
      have hP := ordinaryPayloadFacts_of_run hrun
      obtain ⟨recsW, hw⟩ := ordinaryGroupWalked_exists hH hg (hrun.validated g hg)
      rcases haddB with (hra | ⟨B', cb', hB', hcb', hblk', hca'⟩ | ⟨ro, hro, hs, hadx⟩) | hpay
      · exact ordinaryStoredBelow_of_adds hg6 (Or.inr (Or.inl (OrdinaryPayReach.payload hra hfb)))
      · exact (hnpB (constAddrOf_walkBlock_rec_ogc hS hH hw hB' hcb' hblk' hca' hcbE).1).elim
      · exact absurd ⟨ro, hro, hadx, Or.inr hs⟩ hnruB
      · rcases hpay with hpr | ⟨B', cb', hB', hcb', hblk', hca'⟩
        · exact ordinaryStoredBelow_of_adds hg6 (Or.inr (Or.inl (OrdinaryPayReach.payloadOf hpr hfb)))
        · exact (hnpB (constAddrOf_payBlock_rec_ogc hP hg6 hg hB' hcb' hblk' hca' hcbE).1).elim
    rw [hR', (ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mpr ⟨hbelRb, hRrec.record⟩]
    rfl
  obtain ⟨crb, hcrb'⟩ := Option.isSome_iff_exists.mp hrbInR'
  have hcrbE : recordOf E₀ rb = some crb := by
    rw [hR'] at hcrb'; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hcrb').2
  obtain ⟨crb', rs, hRrec, hGt1, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb
  have ecrb : crb' = crb := Option.some.inj (hRrec.record.symm.trans hcrbE); subst crb'
  have hnruRb : ¬ GroupRoleUnitAt t g rb := by
    rintro ⟨r, hr, ha, _⟩
    exact roleBound_notBlock_ogc hS
      (hrun.validated _ (groupOf_lt_80_ogc r) r (role_mem_groupRoles_ogc r)) ha hcrbE ⟨rs, hRrec.muts⟩
  have hcrb1 : recordOf R₁ rb = some crb := recordOf_R1_of_not_roleUnit_ogc hcrb' hnruRb
  -- Slot 0 of `B` is unstored in `env` because `GroupNew R R₁ B`.
  obtain ⟨ind₀, hm0⟩ : ∃ ind₀, ms[0]? = some (.indc ind₀) := by
    have h0 : 0 < ms.size := by omega
    obtain ⟨ind₀, hind₀⟩ := hallInd ms[0] (Array.mem_toList_iff.mpr (Array.getElem_mem h0))
    exact ⟨ind₀, by rw [Array.getElem?_eq_getElem h0, hind₀]⟩
  have hip0_1 : recordOf R₁ (Core.iprjAddr B 0) = some (memberProjection B 0 (.indc ind₀)) := by
    simpa [memberAddr, Core.iprjAddr, Core.projAddr, memberProjection, Core.Specs.Callees.memberProjInfo] using
      (hcl₁.2 B cb ms hcb1 hms 0 (.indc ind₀) hm0).1
  have hnewIp0 : GroupNew R R' (Core.iprjAddr B 0) := by
    refine ⟨by rw [recordOf_of_storeLe_ogc closureStoreOf_le_right_ogc hip0_1]; rfl, ?_⟩
    cases hr0 : recordOf R (Core.iprjAddr B 0) with
    | none => rfl
    | some c0 =>
      have hown0 := (hb.shape.usedClosed.1 (Core.iprjAddr B 0) c0 hr0).1
      have hEq0 : c0 = memberProjection B 0 (.indc ind₀) :=
        Option.some.inj ((recordOf_of_storeLe_ogc (closureStoreOf_le_left_ogc
          (by rw [hR, hR']; exact ordinaryGroupStore'_mono_ogc hrun.basisLoaded hg6)) hr0).symm.trans hip0_1)
      rw [hEq0, ownerOf_memberProjection] at hown0
      rw [hnewB.2] at hown0; cases hown0
  have hnsIp0 : ¬ StoredAt t env (Core.iprjAddr B 0) := not_storedAt_of_groupNew_ogc hrun hg6 hb hnewIp0
  have hnewRb : GroupNew R R₁ rb := by
    refine ⟨by rw [hcrb1]; rfl, ?_⟩
    cases h0 : recordOf R rb with
    | none => rfl
    | some crb0 =>
      have ec0 : crb0 = crb := Option.some.inj
        ((recordOf_of_storeLe_ogc (closureStoreOf_le_left_ogc
          (by rw [hR, hR']; exact ordinaryGroupStore'_mono_ogc hrun.basisLoaded hg6)) h0).symm.trans hcrb1)
      subst crb0
      have hcf := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hfb
      have hagree : StoresAgree R E₀ := by
        rw [hR]
        exact storesAgree_ordinaryGroupStore'_ogc hrun.basisLoaded (by omega)
      have h0lt : 0 < rs.size := by omega
      obtain ⟨rc₀, hrc₀⟩ := hRrec.recs rs[0] (Array.mem_toList_iff.mpr (Array.getElem_mem h0lt))
      have hr0m : rs[0]? = some (.recr rc₀) := by rw [Array.getElem?_eq_getElem h0lt, hrc₀]
      have hmem0 := (hb.shape.usedClosed.2 rb crb rs h0 hRrec.muts 0 (.recr rc₀) hr0m).1
      have hst0 : StoredAt t env (memberAddr rb 0 (.recr rc₀)) :=
        hb.facts.allStored _ _ hmem0 (fun _ h => by simp [memberProjection] at h)
      have hfresh := ordinary_famFresh_uncond hS hH hrun.bounded hcf hb.facts.envInv hagree
        hb.facts.whole hb.shape.reading.provenance
        (fun cb'' hcb'' => by
          have ec'' : cb'' = cb := Option.some.inj (hcb''.symm.trans hcbE)
          subst cb''
          exact ⟨Core.iprjAddr B 0,
            Or.inr ⟨ms, 0, .indc ind₀, hms, hm0, Or.inl (by simp [memberAddr, Core.iprjAddr, Core.projAddr, memberProjection])⟩, hnsIp0⟩)
        hcrbE (Or.inr ⟨rs, 0, .recr rc₀, hRrec.muts, hr0m, Or.inl rfl⟩)
      exact (hfresh hst0).elim
  have hMod : IsGroupModeledUnit calls bAddr t env E₀ R R₁ g B :=
    ⟨hnewB, ⟨cb, ms, hcbE, hms, hsz, hallInd⟩,
      ⟨cb, hcb1, hlogB, Core.iprjAddr B 0,
        Or.inr ⟨ms, 0, .indc ind₀, hms, hm0, Or.inl (by simp [memberAddr, Core.iprjAddr, Core.projAddr, memberProjection])⟩, hnsIp0⟩,
      ⟨rb, hfb, hnewRb⟩⟩
  unfold ordinaryGroupFam
  simp only [hMod, ↓reduceIte, hfb]
  simp

private theorem minWalkSize_lt_of_recBlock_walk_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls)
    {g : Nat} {u v : _root_.Address} {cs_v : List (Call F)}
    (hcf_u : CheckFamilyCallAt calls bAddr t E₀ (some (RoleVal.groupValLimit g)) u v)
    (hw_v : WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) v cs_v)
    (hnc0 : ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) (Core.iprjAddr u 0)) :
    (∃ cs_u, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) u cs_u) ∧
    minWalkSize calls bAddr t (some (RoleVal.groupValLimit g)) u < cs_v.length := by
  obtain ⟨_, _, ind₀, _, _, _, _, _, _, _, _, _, hrec0, _, _, _, _, _, _, _, _, hu0⟩ :=
    checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbd hcf_u
  obtain ⟨cs_0, hlt0, hw0⟩ := walkCallIn_usedRef hS hw_v hu0 hnc0
  obtain ⟨cs_u, hltU, hwu⟩ :=
    walkCallIn_owner hS hw0 hrec0 (memberProjection_isProj u 0 (.indc ind₀))
  rw [ownerOf_memberProjection] at hwu
  exact ⟨⟨cs_u, hwu⟩, Nat.lt_of_le_of_lt (minWalkSize_le hwu) (Nat.lt_trans hltU hlt0)⟩

private theorem hnoZero_of_ordinaryFamOf_ogc {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    {g : Nat} {B rb : _root_.Address}
    (hof : ordinaryFamOf calls bAddr t g B = some rb) :
    ∀ (bp : SV) (h h' : Heap F) (cs : List (Call F)) (b : Bytes.Address),
      ObsFn W "KernelModeled::block_is_modeled" [bp] h (.field 0) h' cs →
      ¬ View.HashedCollision { env := E₀ } [] cs → Bounded cs →
      Bytes.RepAddressRef addrTy h b bp → ixAddr b = B → False := by
  obtain ⟨_, _, hcall⟩ := ordinaryFamOf_spec hof
  obtain ⟨rc, blk, h0, _, _, _, own, _, _, hmbMem, _, hown, hBeq, -⟩ := hcall
  obtain ⟨bp, r_mod, m_mod, m_mod', cs_mod, b₀, ev_mod, hr_ne, hb₀, hb₀Eq, hsub_mod⟩ :=
    modeledObs_of_famCallsModeled_gate_ogc hmbMem hown hBeq
      (fun fname args h hc => by
        obtain ⟨r, h', cs, ev, hsub⟩ := hrun.callObs ⟨fname, args, h⟩ hc
        exact ⟨r, h', cs, hsub, ev⟩)
      hrun.famModeled
  intro bp' h h' cs b ev hnc hbd' hb' hbEq
  exact hmodeled_of_modeledObs_ogc hrun.collisionFree.noCollision
    hrun.bounded hrun.collisionFree.hashedStored ev_mod hr_ne hsub_mod hb₀ rfl
    bp' h h' cs b ev hnc hbd' hb' (hbEq.trans hb₀Eq.symm)

private theorem ind0_notUnsafe_of_checkFamilyCallAt_ogc {calls : List (Call F)}
    {bAddr : _root_.Address} {t : RoleTable} {E₀ : Ixon.Env} {lim : Option Nat}
    {B rb : _root_.Address} {cb : Ixon.Constant} {ms : Array Ixon.MutConst} {ind₀ : Ixon.Inductive}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hbd : Bounded calls)
    (hcf : CheckFamilyCallAt calls bAddr t E₀ lim B rb)
    (hcb : recordOf E₀ B = some cb) (hms : cb.info = .muts ms) (hm0 : ms[0]? = some (.indc ind₀)) :
    ind₀.isUnsafe = false := by
  have hnoColl : ¬ HashConflict calls := by
    rintro ⟨b₁, b₂, h1, h2, hne, hbl⟩; exact hne (hS.hashed_inj h1 h2 hbl)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hhIprj0, -, -⟩ :=
    checkFamilyCallAt_ind0_motiveCarrier0 hS hH hbd hcf
  obtain ⟨rc, blk, recBlk, out, h0, h1, csFam, own, recA, _, _, hown, hBeq, _, _, _, ev, hsub, _⟩ := hcf
  match Obs.«KernelModeled::check_family».obs ev with
  | .run (cs_bsxxrnzi := csLd) (ev_spdgszmw := evClean) (ev_yqjbwijz := evOrder)
      (ev_tffdhkaf := evLd) (ev601 := evLen) (ev634 := evCnt) (ev664 := evParams)
      (ev_fhwfbkbu := evOrig) (ev_srfmazjk := evNoTR) (ev_khhwlndz := evElim)
      (ev_gewhgzoi := evChkOrig) (hc1474 := hcsFam) .. =>
    have extLd : Heap.Extends h0 _ := evClean.heap_extends.trans evOrder.heap_extends
    have subLd : ∀ cl ∈ csLd, cl ∈ calls := fun cl hcl => hsub cl (by rw [hcsFam]; simp [hcl])
    obtain ⟨cb', ms', hbl, hrepM⟩ := Claim.load_block_head
      (Bytes.repAddressRef_heapMono₂ addrTy extLd hown) evLd
    obtain ⟨hcb'Eq, -⟩ := (hbl.mono subLd).record hS (hBeq ▸ hcb)
    subst cb'
    obtain ⟨-, -, -, -, -, hblMuts⟩ := hbl
    have ems : ms' = ms := Ixon.ConstantInfo.muts.inj (hblMuts.symm.trans hms)
    subst ms'
    have extOrig := evLen.heap_extends.trans (evCnt.heap_extends.trans evParams.heap_extends)
    have hmemOrig := repList_heapMono₂ _ (fun _ _ _ _ _ p => p) extOrig
      (Route.membersRep_of_repMutConstList hrepM)
    obtain ⟨_, xsO, hrepO, hnamesO⟩ := Ingress.build_recur_addrs_spec hmemOrig
      (Bytes.repAddressRef_heapMono₂ addrTy (extLd.trans (evLd.heap_extends.trans extOrig)) hown) evOrig
    have hxsOLen : xsO.length = ms.size := by
      have := congrArg List.length hnamesO; simpa using this
    have h0lt : 0 < ms.size := (Array.getElem?_eq_some_iff.mp hm0).1
    obtain ⟨a0, restO, hxsO_eq⟩ :=
      List.exists_cons_of_ne_nil (l := xsO) (by intro hn; rw [hn] at hxsOLen; simp at hxsOLen; omega)
    have ha0Eq : ixAddr a0 = Core.iprjAddr B 0 := by
      have h1 := congrArg (fun l => l[0]?) hnamesO
      rw [hxsO_eq] at h1
      simp only [List.map_cons, List.getElem?_cons_zero, List.getElem?_mapIdx,
        Array.getElem?_toList, hm0, Option.map_some, Option.some.injEq] at h1
      simpa [Core.iprjAddr, Core.Specs.Callees.memberProjInfo, hBeq] using h1
    have hrepOC := hxsO_eq ▸ repList_heapMono₂ addrListEnum (Bytes.repAddressRef_heapMono₂ addrTy)
      (evNoTR.heap_extends.trans evElim.heap_extends) hrepO
    match Obs.«KernelModeled::check_originals».obs evChkOrig with
    | .Nil (ld_bolbylmd := ldNil) .. =>
      exact absurd (Lib.rep_nil_of_load hrepOC ldNil) (List.cons_ne_nil _ _)
    | .Cons (ld_bolbylmd := ldCons) (cs_dhuytgng := csCi) (ev_fnvkiccg := evCi)
        (ld_gyhswifc := ldInd) (heq_pdkjesxg := hunsEq) (hc_gtnunfxa := hcsO) .. =>
      obtain ⟨a0', _, hcons, ha0Ref, _⟩ := Lib.rep_cons_of_load hrepOC ldCons
      injection hcons with h1 _; subst h1
      have subCi : ∀ cl ∈ csCi, cl ∈ calls := fun cl hcl =>
        hsub cl (by rw [hcsFam, hcsO]; simp [hcl])
      obtain ⟨_, dataCi, cCi, _, hhCi, hkeyCi, hdeCi, _, _, _, hrawCi⟩ :=
        Ingress.get_ci_spec (RomBound.bounded_mono hbd subCi) ha0Ref evCi
      have hsameCi : dataCi = Ixon.serConstant ⟨.iPrj ⟨0, B⟩, #[], #[], #[], #[]⟩ := by
        by_contra hne
        exact hnoColl ⟨_, _, Core.hashed_mono subCi hhCi, hhIprj0, hne, hkeyCi.trans ha0Eq⟩
      subst dataCi
      have hwfI0 : (⟨.iPrj ⟨0, B⟩, #[], #[], #[], #[]⟩ : Ixon.Constant).wireWF :=
        ⟨by rw [← hBeq]; exact own.size_toArray, by change 0 < UInt64.size; decide, by simp,
          by change 0 < UInt64.size; decide, by simp,
          by change 0 < UInt64.size; decide, by simp, Ixon.bindersWireWF_empty⟩
      have hcCiEq : cCi = ⟨.iPrj ⟨0, B⟩, #[], #[], #[], #[]⟩ :=
        Except.ok.inj (hdeCi.symm.trans (Ixon.Verify.deConstantExact_serConstant _ hwfI0))
      subst cCi
      simp only [Ingress.GetCIRawResult] at hrawCi
      obtain ⟨-, _, cb'', ms'', ind'', v'', hhB, haB, hdeB, _, hms'', hind'', hld'', hrawI⟩ := hrawCi
      have hcbEq : cb'' = cb :=
        hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hcb)
          (Core.hashed_mono subCi hhB) haB hdeB
      subst cb''
      have hmsEq : ms'' = ms := Ixon.ConstantInfo.muts.inj (hms''.symm.trans hms)
      subst ms''
      rw [show (0 : UInt64).toNat = 0 from rfl, Array.getElem?_toList, hm0] at hind''
      have hindEq : ind'' = ind₀ := Ixon.MutConst.indc.inj (Option.some.inj hind''.symm)
      subst ind''
      rw [hld''] at ldInd; injection ldInd with hvEq
      obtain ⟨-, -, -, -, -, _, _, _, _, _, hshape, -⟩ := hrawI
      rw [hshape] at hvEq
      have hf := (Aiur.Value.construct.inj hvEq).2.2
      simp only [List.cons.injEq] at hf
      have hunsField : Ingress.repBoolField ind₀.isUnsafe = .field 0 :=
        hf.2.2.2.2.2.1.trans hunsEq
      cases hb : ind₀.isUnsafe with
      | false => rfl
      | true =>
        rw [hb] at hunsField
        exact absurd (Aiur.Value.field.inj hunsField) (by decide)

private noncomputable def groupEffSizeProj (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (E₀ : Ixon.Env) (g : Nat) (a : _root_.Address) : Nat := by
  classical
  exact if ∃ ca, recordOf E₀ a = some ca ∧ IsProj ca then 0
    else groupEffSize calls bAddr t g a + 1

/-- **Unconditional acyclicity of `OrdinaryGroupRankEdge`** via `acyclic_of_natMeasure`
and strict `groupEffSizeProj` monotonicity. -/
theorem ordinaryGroupRankEdge_acyclic_uncond {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env)
    (hcl₁ : UsedClosed (closureStoreOf t g (Rs g) (Rs (g + 1)))) :
    let R := Rs g
    let R' := Rs (g + 1)
    let R₁ := closureStoreOf t g R R'
    let fam := ordinaryGroupFam calls bAddr t env E₀ R R₁ g
    let twin := ordinaryGroupTwin calls bAddr t E₀ R R₁ g fam
    ∀ u, ¬ Relation.TransGen (OrdinaryGroupRankEdge t env E₀ R R₁ fam twin) u u := by
  intro R R' R₁ fam twin
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have hnoColl : ¬ HashConflict calls := by
    rintro ⟨b₁, b₂, h1, h2, hne, hbl⟩; exact hne (hS.hashed_inj h1 h2 hbl)
  have hR : R = ordinaryGroupStore' calls bAddr t E₀ g := hrun.rsDef g
  have hR' : R' = ordinaryGroupStore' calls bAddr t E₀ (g + 1) := hrun.rsDef (g + 1)
  have hleR : GroupStoreLe R R' := by
    rw [hR, hR']; exact ordinaryGroupStore'_mono_ogc hrun.basisLoaded hg6
  have hle1E : ∀ y cy, recordOf R₁ y = some cy → recordOf E₀ y = some cy := by
    intro y cy hy
    have hy' : recordOf R' y = some cy := recordOf_of_storeLe_ogc closureStoreOf_le_right_ogc hy
    rw [hR'] at hy'; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hy').2
  have hfam_spec : ∀ B rb, fam B = some rb →
      IsGroupModeledUnit calls bAddr t env E₀ R R₁ g B ∧ ordinaryFamOf calls bAddr t g B = some rb := by
    intro B rb hfb
    dsimp only [fam, ordinaryGroupFam] at hfb
    split at hfb
    · next hM => exact ⟨hM, hfb⟩
    · cases hfb
  have htwin_spec : ∀ rb' B, twin rb' = some B →
      GroupNew R R₁ rb' ∧ Unclaimed fam rb' ∧
      (∃ crb' rs', OrdinaryFamRecRecord E₀ rb' crb' rs' ∧ rs'.size ≠ 0) ∧
      IsGroupTwinOf calls bAddr t E₀ g B rb' := by
    intro rb' B htw
    dsimp only [twin, ordinaryGroupTwin] at htw
    split at htw
    · next hH' =>
      have e := Option.some.inj htw
      subst e
      exact ⟨hH'.1, hH'.2.1, hH'.2.2.1, Classical.choose_spec hH'.2.2.2⟩
    · cases htw
  have hnotCov_of_notStored : ∀ x, NeedOk E₀ x → ¬ StoredAt t env x →
      ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x :=
    fun x hok hns hcov => hns (coveredAt_group_storedAt_ogc hrun hg6 hb hcov hok)
  have hnotCov_iprj0_of_fam : ∀ u rb, fam u = some rb →
      ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) (Core.iprjAddr u 0) := by
    intro u rb hfu hcov
    obtain ⟨⟨hnewU, ⟨cb, ms, hcbE, hms, hsz, hallInd⟩, ⟨cb1, hcb1, hlogU, -⟩, -⟩, _⟩ := hfam_spec u rb hfu
    have h0lt : 0 < ms.size := by omega
    obtain ⟨ind₀, hind₀⟩ := hallInd ms[0] (Array.mem_toList_iff.mpr (Array.getElem_mem h0lt))
    have hm0 : ms[0]? = some (.indc ind₀) := by rw [Array.getElem?_eq_getElem h0lt, hind₀]
    have ec : cb1 = cb := Option.some.inj ((hle1E u cb1 hcb1).symm.trans hcbE); subst ec
    have hip1 : recordOf R₁ (Core.iprjAddr u 0) = some (memberProjection u 0 (.indc ind₀)) := by
      simpa [memberAddr, Core.iprjAddr, Core.projAddr, memberProjection, Core.Specs.Callees.memberProjInfo] using
        (hcl₁.2 u cb1 ms hcb1 hms 0 (.indc ind₀) hm0).1
    have hipE : recordOf E₀ (Core.iprjAddr u 0) = some (memberProjection u 0 (.indc ind₀)) :=
      hle1E _ _ hip1
    have hok0 : NeedOk E₀ (Core.iprjAddr u 0) :=
      ⟨memberProjection u 0 (.indc ind₀), hipE,
        fun ⟨_, hm⟩ => by simp [memberProjection] at hm,
        inLogic_of_isProj_ogc (memberProjection_isProj u 0 (.indc ind₀)),
        fun cb' hcb' => by
          rw [ownerOf_memberProjection] at hcb'
          have ec' : cb' = cb1 := Option.some.inj (hcb'.symm.trans hcbE)
          exact ec' ▸ hlogU⟩
    have hst0 := coveredAt_group_storedAt_ogc hrun hg6 hb hcov hok0
    have hnew0 : GroupNew R R' (Core.iprjAddr u 0) := by
      refine ⟨by rw [recordOf_of_storeLe_ogc closureStoreOf_le_right_ogc hip1]; rfl, ?_⟩
      cases hr0 : recordOf R (Core.iprjAddr u 0) with
      | none => rfl
      | some c0 =>
        have hown0 := (hb.shape.usedClosed.1 (Core.iprjAddr u 0) c0 hr0).1
        have ec0 : c0 = memberProjection u 0 (.indc ind₀) :=
          Option.some.inj ((recordOf_of_storeLe_ogc (closureStoreOf_le_left_ogc hleR) hr0).symm.trans hip1)
        rw [ec0, ownerOf_memberProjection] at hown0
        rw [hnewU.2] at hown0; cases hown0
    exact not_storedAt_of_groupNew_ogc hrun hg6 hb hnew0 hst0
  have hfamMin_of_fam : ∀ B rb, fam B = some rb →
      OrdinaryFamCallAtMin calls bAddr t g B rb ∧
      ∃ cs_B, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs_B := by
    intro B rb hfb
    obtain ⟨⟨hnewB, ⟨cb, ms, hcbE, hms, hsz, hallInd⟩, ⟨cb1, hcb1, hlogB, -⟩, -⟩, hof⟩ := hfam_spec B rb hfb
    have ec : cb1 = cb := Option.some.inj ((hle1E B cb1 hcb1).symm.trans hcbE); subst ec
    have hnpB : ¬ IsProj cb1 := fun hp => proj_not_block hp ⟨ms, hms⟩
    have hexB : ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs := by
      rcases walkCallIn_of_nonProj_new_R1_ogc hrun hg6 hg hb hnewB hcbE hnpB with hwB | ⟨B₀, hfb₀, -⟩
      · exact hwB
      · exfalso
        obtain ⟨crb₀, rs₀, hR₀, hGt1, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb₀
        exact hR₀.not_indBlock (by omega) ⟨cb1, ms, hcbE, hms, hsz, hallInd⟩
    have h0lt : 0 < ms.size := by omega
    obtain ⟨ind₀, hind₀⟩ := hallInd ms[0] (Array.mem_toList_iff.mpr (Array.getElem_mem h0lt))
    have hm0 : ms[0]? = some (.indc ind₀) := by rw [Array.getElem?_eq_getElem h0lt, hind₀]
    have huns0 : ind₀.isUnsafe = false := by
      have hsafe := hlogB
      simp [InLogic, hms] at hsafe
      exact (hsafe (.indc ind₀) (Array.mem_of_getElem? hm0)).1
    obtain ⟨rb', hmin'⟩ :=
      ordinaryFamCallAtMin_of_walk_ogc hS hH hrun.bounded hrun.collisionFree.noCollision
        hcbE hms hm0 huns0 (hnoZero_of_ordinaryFamOf_ogc hrun hof) hexB
    exact ⟨ordinaryFamOf_min_spec hof ⟨rb', hmin'⟩, hexB⟩
  have hgroupEff_eq_minWalk_of_ind : ∀ B, OrdinaryIndBlock E₀ B →
      (∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs) →
      groupEffSize calls bAddr t g B = minWalkSize calls bAddr t (some (RoleVal.groupValLimit g)) B := by
    intro B hIndB hexB
    apply Nat.le_antisymm (groupEffSize_le_minWalk hexB)
    obtain ⟨cs, hlen, hcase⟩ := groupEffSize_spec (by obtain ⟨c, hc⟩ := hexB; exact ⟨c, Or.inl hc⟩)
    rcases hcase with hwB | ⟨B', hfb', _⟩
    · rw [← hlen]; exact minWalkSize_le hwB
    · exfalso
      obtain ⟨crb', rs', hR', hGt1, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb'
      exact hR'.not_indBlock (by omega) hIndB
  have hOwnLe : ∀ u x, GroupNew R R₁ u → Unclaimed fam u → OrdinaryOwns E₀ fam u x →
      (∃ cs_x, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) x cs_x) →
      groupEffSize calls bAddr t g u ≤ minWalkSize calls bAddr t (some (RoleVal.groupValLimit g)) x := by
    intro u x hu hUu hown hexX
    obtain ⟨cu, hcu, hca | ⟨rbu, crbu, hfu, hcrbu, hca⟩⟩ := hown
    · rcases hca with ⟨rfl, -⟩ | ⟨ms, i, m, hms, hm, hxm⟩
      · exact groupEffSize_le_minWalk hexX
      · obtain ⟨cs_x, hlen_x, hw_x⟩ := minWalkSize_spec hexX
        have hcu1 : recordOf R₁ u = some cu := by
          obtain ⟨c1, hc1⟩ := Option.isSome_iff_exists.mp hu.1
          exact (Option.some.inj ((hle1E u c1 hc1).symm.trans hcu)) ▸ hc1
        rcases hxm with rfl | ⟨ind, j, hind, hj, rfl⟩
        · have hrecX := hle1E _ _ (hcl₁.2 u cu ms hcu1 hms i m hm).1
          obtain ⟨cs_u, hlt_u, hw_u⟩ :=
            walkCallIn_owner hS hw_x hrecX (memberProjection_isProj u i m)
          rw [ownerOf_memberProjection] at hw_u
          exact Nat.le_of_lt (Nat.lt_of_le_of_lt (groupEffSize_le_walk hw_u) (hlen_x ▸ hlt_u))
        · have hrecX := hle1E _ _ ((hcl₁.2 u cu ms hcu1 hms i m hm).2 ind hind j hj)
          obtain ⟨cs_u, hlt_u, hw_u⟩ :=
            walkCallIn_owner hS hw_x hrecX (constructorProjection_isProj u i j)
          rw [ownerOf_constructorProjection] at hw_u
          exact Nat.le_of_lt (Nat.lt_of_le_of_lt (groupEffSize_le_walk hw_u) (hlen_x ▸ hlt_u))
    · have hcfU := checkFamilyCallAt_of_ordinaryFamOf_ogc hH (hfam_spec u rbu hfu).2
      have hnc0 := hnotCov_iprj0_of_fam u rbu hfu
      obtain ⟨cs_x, hlen_x, hw_x⟩ := minWalkSize_spec hexX
      have ⟨cs_rb, hle_rb, hw_rb⟩ : ∃ cs_rb, cs_rb.length ≤ cs_x.length ∧
          WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) rbu cs_rb := by
        rcases hca with ⟨rfl, -⟩ | ⟨rs, i, m, hrs, hm, hxm⟩
        · exact ⟨cs_x, Nat.le_refl _, hw_x⟩
        · obtain ⟨hM, hof⟩ := hfam_spec u rbu hfu
          obtain ⟨rb', hof', hnewRb'⟩ := hM.2.2.2
          have e := Option.some.inj (hof.symm.trans hof'); subst rb'
          have hcrbu1 : recordOf R₁ rbu = some crbu := by
            obtain ⟨c1, hc1⟩ := Option.isSome_iff_exists.mp hnewRb'.1
            exact (Option.some.inj ((hle1E rbu c1 hc1).symm.trans hcrbu)) ▸ hc1
          rcases hxm with rfl | ⟨ind, j, hind, hj, rfl⟩
          · have hrecX := hle1E _ _ (hcl₁.2 rbu crbu rs hcrbu1 hrs i m hm).1
            obtain ⟨cs_rb, hlt_rb, hw_rb⟩ :=
              walkCallIn_owner hS hw_x hrecX (memberProjection_isProj rbu i m)
            rw [ownerOf_memberProjection] at hw_rb
            exact ⟨cs_rb, Nat.le_of_lt hlt_rb, hw_rb⟩
          · have hrecX := hle1E _ _ ((hcl₁.2 rbu crbu rs hcrbu1 hrs i m hm).2 ind hind j hj)
            obtain ⟨cs_rb, hlt_rb, hw_rb⟩ :=
              walkCallIn_owner hS hw_x hrecX (constructorProjection_isProj rbu i j)
            rw [ownerOf_constructorProjection] at hw_rb
            exact ⟨cs_rb, Nat.le_of_lt hlt_rb, hw_rb⟩
      obtain ⟨hexU, hltU⟩ := minWalkSize_lt_of_recBlock_walk_ogc hS hH hrun.bounded hcfU hw_rb hnc0
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt (groupEffSize_le_minWalk hexU)
        (Nat.lt_of_lt_of_le hltU (hlen_x ▸ hle_rb)))
  have hEffHex : ∀ a,
      ((∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs) ∨
       (∃ B, ordinaryFamOf calls bAddr t g B = some a ∧
         ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs)) →
      ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) a cs ∨
        ∃ B, ordinaryFamOf calls bAddr t g B = some a ∧
          WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) B cs := by
    rintro a (⟨cs, h⟩ | ⟨B, hfb, cs, h⟩)
    · exact ⟨cs, Or.inl h⟩
    · exact ⟨cs, Or.inr ⟨B, hfb, h⟩⟩
  have hμ_notProj : ∀ w cw, recordOf E₀ w = some cw → ¬ IsProj cw →
      groupEffSizeProj calls bAddr t E₀ g w = groupEffSize calls bAddr t g w + 1 := by
    intro w cw hcw hnp
    unfold groupEffSizeProj
    have hnot : ¬ ∃ cw', recordOf E₀ w = some cw' ∧ IsProj cw' := by
      rintro ⟨cw', hcw', hpr'⟩
      have ec : cw' = cw := Option.some.inj (hcw'.symm.trans hcw)
      exact hnp (ec ▸ hpr')
    simp only [hnot, ↓reduceIte]
  refine acyclic_of_natMeasure (μ := groupEffSizeProj calls bAddr t E₀ g) ?_
  intro u v hedge
  rcases hedge with ⟨hv, hUv, hu, hUu, x, hused, hok, hns, hown, hne⟩ |
      ⟨rb, x, hfv, hused, hok, hns, hu, hUu, hown, hne⟩ | ⟨htw, rb, hfu⟩
  · -- Edge 1: `UsedRef E₀ v x`
    obtain ⟨cv1, hcv1⟩ := Option.isSome_iff_exists.mp hv.1
    have hcvE : recordOf E₀ v = some cv1 := hle1E v cv1 hcv1
    have hnpV : ¬ IsProj cv1 := by
      intro hp
      obtain ⟨cv', i, hcv', -, hget⟩ := hused
      have ec : cv' = cv1 := Option.some.inj (hcv'.symm.trans hcvE)
      subst cv'
      obtain ⟨-, -, -, hProjMem⟩ := closureStoreOf_new_facts_ogc hrun hg6 hg hb
      obtain ⟨cb0, hcb01, hca0⟩ := hProjMem v cv1 hv hcv1 hp
      rcases hca0 with ⟨hEq, hst⟩ | ⟨ms0, i0, m0, hms0, hm0, hxm⟩
      · have hcb01' : recordOf R₁ v = some cb0 := by rw [hEq]; exact hcb01
        have ec0 : cb0 = cv1 := Option.some.inj (hcb01'.symm.trans hcv1)
        exact standalone_not_proj (ec0 ▸ hst) hp
      · have hrefs : cv1.refs = #[] := by
          rcases hxm with hvEq | ⟨ind0, j0, hind0, hj0, hvEq⟩
          · have h1 := (hcl₁.2 (Ix.Cert.ownerOf v cv1) cb0 ms0 hcb01 hms0 i0 m0 hm0).1
            have e : cv1 = memberProjection (Ix.Cert.ownerOf v cv1) i0 m0 := Option.some.inj ((hvEq ▸ hcv1).symm.trans h1)
            rw [e]; rfl
          · have h2 := (hcl₁.2 (Ix.Cert.ownerOf v cv1) cb0 ms0 hcb01 hms0 i0 m0 hm0).2 ind0 hind0 j0 hj0
            have e : cv1 = constructorProjection (Ix.Cert.ownerOf v cv1) i0 j0 := Option.some.inj ((hvEq ▸ hcv1).symm.trans h2)
            rw [e]; rfl
        rw [hrefs] at hget; simp at hget
    rw [hμ_notProj v cv1 hcvE hnpV]
    by_cases hprU : ∃ cu, recordOf E₀ u = some cu ∧ IsProj cu
    · unfold groupEffSizeProj; simp only [hprU, ↓reduceIte]; omega
    · obtain ⟨cu1, hcu1⟩ := Option.isSome_iff_exists.mp hu.1
      have hcuE : recordOf E₀ u = some cu1 := hle1E u cu1 hcu1
      have hnpU : ¬ IsProj cu1 := fun h => hprU ⟨cu1, hcuE, h⟩
      rw [hμ_notProj u cu1 hcuE hnpU]
      have hexV := hEffHex v (walkCallIn_of_nonProj_new_R1_ogc hrun hg6 hg hb hv hcvE hnpV)
      obtain ⟨cs_v, hlen_v, hcase_v⟩ := groupEffSize_spec hexV
      have hncX := hnotCov_of_notStored x hok hns
      rcases hcase_v with hw_v | ⟨B', hfb', hw_B'⟩
      · obtain ⟨cs_x, hlt_x, hw_x⟩ := walkCallIn_usedRef hS hw_v hused hncX
        have h1 := hOwnLe u x hu hUu hown ⟨cs_x, hw_x⟩
        have h2 := Nat.lt_of_le_of_lt (minWalkSize_le hw_x) (hlen_v ▸ hlt_x)
        omega
      · have hcf' := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hfb'
        have hIndB' := ordinaryIndBlock_of_checkFamilyCallAt_ogc hS hH hrun.bounded hcf'
        obtain ⟨cb', ms', hcb'E, hms', hsz', hallInd'⟩ := hIndB'
        have h0lt' : 0 < ms'.size := by omega
        obtain ⟨ind₀', hind₀'⟩ := hallInd' ms'[0] (Array.mem_toList_iff.mpr (Array.getElem_mem h0lt'))
        have hm0' : ms'[0]? = some (.indc ind₀') := by rw [Array.getElem?_eq_getElem h0lt', hind₀']
        have huns0' := ind0_notUnsafe_of_checkFamilyCallAt_ogc hS hH hrun.bounded hcf' hcb'E hms' hm0'
        obtain ⟨rb', hmin'⟩ :=
          ordinaryFamCallAtMin_of_walk_ogc hS hH hrun.bounded hrun.collisionFree.noCollision
            hcb'E hms' hm0' huns0' (hnoZero_of_ordinaryFamOf_ogc hrun hfb') ⟨cs_v, hw_B'⟩
        have hminV : OrdinaryFamCallAtMin calls bAddr t g B' v := ordinaryFamOf_min_spec hfb' ⟨rb', hmin'⟩
        obtain ⟨rc, blk, h0, loc, mid, after, own, recA, cs_min, hlen_min, hw_min, hmb_mem,
          hrc, hloc, hown_ref, hB'eq, hrec_ref, hvEq, _, _, out, cs_fam, hcfMem, ev_fam, hsub_fam, hlt_fam⟩ := hminV
        obtain ⟨_, ev_loc⟩ := hloc
        obtain ⟨_, hcase_ref⟩ := check_family_refs_ev_lt_ogc hS hH
          (hrc.mono ev_loc.heap_extends)
          (Bytes.repAddressRef_heapMono₂ addrTy ev_loc.heap_extends hown_ref) hB'eq
          hrec_ref hvEq ev_fam hsub_fam hused hncX
        rcases hcase_ref with ⟨child, hch, hlmci⟩ | ⟨_, _, _, _, _, _, cs_x, hlt_x, hw_x⟩
        · exfalso
          obtain ⟨cb'', hcb''E, hca', hpr', hown', _⟩ := localMemberGetCI_canonical_ogc hS hH hch hlmci
          have ec'' : cb'' = cb' := Option.some.inj (hcb''E.symm.trans hcb'E); subst cb''
          have hxR1 : recordOf R₁ x = some child := by
            obtain ⟨cv', i, hcv', hiUsed, hget⟩ := hused
            have ec' : cv' = cv1 := Option.some.inj (hcv'.symm.trans hcvE); subst cv'
            obtain ⟨cx1, hcx1⟩ := Option.isSome_iff_exists.mp ((hcl₁.1 v cv1 hcv1).2 i hiUsed x hget)
            exact (Option.some.inj ((hle1E x cx1 hcx1).symm.trans hch)) ▸ hcx1
          have hB'R1 : recordOf R₁ B' = some cb' := by
            have h1 := (hcl₁.1 x child hxR1).1
            rw [hown'] at h1
            obtain ⟨cb1, hcb1⟩ := Option.isSome_iff_exists.mp h1
            exact (Option.some.inj ((hle1E B' cb1 hcb1).symm.trans hcb'E)) ▸ hcb1
          cases hB'R : recordOf R B' with
          | some cb0 =>
            have ec0 : cb0 = cb' :=
              Option.some.inj ((recordOf_of_storeLe_ogc (closureStoreOf_le_left_ogc hleR) hB'R).symm.trans hB'R1)
            subst cb0
            have hxR : recordOf R x = some child := by
              rcases hca' with ⟨hEq, -⟩ | ⟨ms'', i, m, hms'', hm, hxm⟩
              · have ec' : cb' = child := Option.some.inj ((hEq ▸ hcb'E).symm.trans hch)
                exact (proj_not_block hpr' ⟨ms', ec' ▸ hms'⟩).elim
              · obtain ⟨h1, h2⟩ := hb.shape.usedClosed.2 B' cb' ms'' hB'R hms'' i m hm
                rcases hxm with rfl | ⟨ind, j, hind, hj, rfl⟩
                · exact (Option.some.inj ((hle1E _ _ (recordOf_of_storeLe_ogc (closureStoreOf_le_left_ogc hleR) h1)).symm.trans hch)) ▸ h1
                · exact (Option.some.inj ((hle1E _ _ (recordOf_of_storeLe_ogc (closureStoreOf_le_left_ogc hleR) (h2 ind hind j hj))).symm.trans hch)) ▸ (h2 ind hind j hj)
            exact hns (hb.facts.allStored x child hxR (fun ms hms => proj_not_block hpr' ⟨ms, hms⟩))
          | none =>
            have hnewB' : GroupNew R R₁ B' := ⟨by rw [hB'R1]; rfl, hB'R⟩
            obtain ⟨hInLog, -, -, -⟩ := closureStoreOf_new_facts_ogc hrun hg6 hg hb
            have hModB' : IsGroupModeledUnit calls bAddr t env E₀ R R₁ g B' :=
              ⟨hnewB', ⟨cb', ms', hcb'E, hms', hsz', hallInd'⟩,
                ⟨cb', hB'R1, hInLog B' cb' hnewB' hB'R1, x, hca', hns⟩, ⟨v, hfb', hv⟩⟩
            have hfamB' : fam B' = some v := by
              dsimp only [fam, ordinaryGroupFam]; simp only [hModB', ↓reduceIte, hfb']
            exact hUv B' hfamB'
        · have h1 := hOwnLe u x hu hUu hown ⟨cs_x, hw_x⟩
          have hleB' : minWalkSize calls bAddr t (some (RoleVal.groupValLimit g)) B' ≤ cs_v.length :=
            minWalkSize_le hw_B'
          have h2 : minWalkSize calls bAddr t (some (RoleVal.groupValLimit g)) x ≤ cs_x.length :=
            minWalkSize_le hw_x
          omega
  · -- Edge 2: `fam v = some rb` and `UsedRef E₀ rb x`
    obtain ⟨cbV, msV, hcbVE, hmsV, -, -⟩ := (hfam_spec v rb hfv).1.2.1
    have hnpV : ¬ IsProj cbV := fun hp => proj_not_block hp ⟨msV, hmsV⟩
    rw [hμ_notProj v cbV hcbVE hnpV]
    by_cases hprU : ∃ cu, recordOf E₀ u = some cu ∧ IsProj cu
    · unfold groupEffSizeProj; simp only [hprU, ↓reduceIte]; omega
    · obtain ⟨cu1, hcu1⟩ := Option.isSome_iff_exists.mp hu.1
      have hcuE : recordOf E₀ u = some cu1 := hle1E u cu1 hcu1
      have hnpU : ¬ IsProj cu1 := fun h => hprU ⟨cu1, hcuE, h⟩
      rw [hμ_notProj u cu1 hcuE hnpU]
      obtain ⟨hminV, hexV⟩ := hfamMin_of_fam v rb hfv
      obtain ⟨rc, blk, h0, loc, mid, after, own, recA, cs_min, hlen_min, hw_min, hmb_mem,
        hrc, hloc, hown_ref, hveq, hrec_ref, hrbeq, _, _, out, cs_fam, hcfMem, ev_fam, hsub_fam, hlt_fam⟩ := hminV
      obtain ⟨_, ev_loc⟩ := hloc
      have hncX := hnotCov_of_notStored x hok hns
      obtain ⟨_, hcase_ref⟩ := check_family_refs_ev_lt_ogc hS hH
        (hrc.mono ev_loc.heap_extends)
        (Bytes.repAddressRef_heapMono₂ addrTy ev_loc.heap_extends hown_ref) hveq
        hrec_ref hrbeq ev_fam hsub_fam hused hncX
      rcases hcase_ref with ⟨child, hch, hlmci⟩ | ⟨_, _, _, _, _, _, cs_x, hlt_x, hw_x⟩
      · exfalso
        obtain ⟨_, _, _, hprCh, hownCh, _⟩ := localMemberGetCI_canonical_ogc hS hH hch hlmci
        obtain ⟨cu, hcu, hcaU | ⟨rbu, crbu, hfu, hcrbu, hcaU⟩⟩ := hown
        · rcases hcaU with ⟨rfl, -⟩ | ⟨msU, i, m, hmsU, hmU, hxm⟩
          · have ec : cu1 = child := Option.some.inj (hcuE.symm.trans hch)
            exact hnpU (ec ▸ hprCh)
          · have hcu1' : recordOf R₁ u = some cu := by
              have ec : cu1 = cu := Option.some.inj (hcuE.symm.trans hcu); exact ec ▸ hcu1
            rcases hxm with rfl | ⟨ind, j, hind, hj, rfl⟩
            · have e := Option.some.inj ((hle1E _ _ (hcl₁.2 u cu msU hcu1' hmsU i m hmU).1).symm.trans hch)
              rw [← e, ownerOf_memberProjection] at hownCh
              exact hne hownCh
            · have e := Option.some.inj ((hle1E _ _ ((hcl₁.2 u cu msU hcu1' hmsU i m hmU).2 ind hind j hj)).symm.trans hch)
              rw [← e, ownerOf_constructorProjection] at hownCh
              exact hne hownCh
        · obtain ⟨hM, hof⟩ := hfam_spec u rbu hfu
          obtain ⟨rb', hof', hnewRb'⟩ := hM.2.2.2
          have e := Option.some.inj (hof.symm.trans hof'); subst rb'
          obtain ⟨crb', rs', hR', hGt1, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hof
          have hcrbu1 : recordOf R₁ rbu = some crbu := by
            obtain ⟨c1, hc1⟩ := Option.isSome_iff_exists.mp hnewRb'.1
            exact (Option.some.inj ((hle1E rbu c1 hc1).symm.trans hcrbu)) ▸ hc1
          have hvEq : v = rbu := by
            rcases hcaU with ⟨rfl, -⟩ | ⟨rsU, i, m, hrsU, hmU, hxm⟩
            · have ec : crb' = child := Option.some.inj (hR'.record.symm.trans hch)
              exact (proj_not_block hprCh ⟨rs', ec ▸ hR'.muts⟩).elim
            · rcases hxm with rfl | ⟨ind, j, hind, hj, rfl⟩
              · have e1 := Option.some.inj ((hle1E _ _ (hcl₁.2 rbu crbu rsU hcrbu1 hrsU i m hmU).1).symm.trans hch)
                rw [← e1, ownerOf_memberProjection] at hownCh
                exact hownCh.symm
              · have e1 := Option.some.inj ((hle1E _ _ ((hcl₁.2 rbu crbu rsU hcrbu1 hrsU i m hmU).2 ind hind j hj)).symm.trans hch)
                rw [← e1, ownerOf_constructorProjection] at hownCh
                exact hownCh.symm
          subst hvEq
          exact hR'.not_indBlock (by omega) (hfam_spec v rb hfv).1.2.1
      · have h1 := hOwnLe u x hu hUu hown ⟨cs_x, hw_x⟩
        have heffV := hgroupEff_eq_minWalk_of_ind v (hfam_spec v rb hfv).1.2.1 hexV
        have h2 : minWalkSize calls bAddr t (some (RoleVal.groupValLimit g)) x ≤ cs_x.length :=
          minWalkSize_le hw_x
        omega
  · -- Edge 3: `twin v = some u` and `fam u = some rb`
    obtain ⟨hnewV, hUv, ⟨crbV, rsV, hRV, hrsV⟩, ⟨hIndU, hcfV⟩⟩ := htwin_spec v u htw
    obtain ⟨cbU, msU, hcbUE, hmsU, -, -⟩ := hIndU
    have hnpV : ¬ IsProj crbV := fun hp => proj_not_block hp ⟨rsV, hRV.muts⟩
    have hnpU : ¬ IsProj cbU := fun hp => proj_not_block hp ⟨msU, hmsU⟩
    rw [hμ_notProj u cbU hcbUE hnpU, hμ_notProj v crbV hRV.record hnpV]
    have hexV := hEffHex v (walkCallIn_of_nonProj_new_R1_ogc hrun hg6 hg hb hnewV hRV.record hnpV)
    obtain ⟨cs_v, hlen_v, hcase_v⟩ := groupEffSize_spec hexV
    rcases hcase_v with hw_v | ⟨B', hfb', _⟩
    · have hnc0 := hnotCov_iprj0_of_fam u rb hfu
      obtain ⟨hexU, hltU⟩ := minWalkSize_lt_of_recBlock_walk_ogc hS hH hrun.bounded hcfV hw_v hnc0
      have h1 := Nat.lt_of_le_of_lt (groupEffSize_le_minWalk hexU) (hlen_v ▸ hltU)
      omega
    · exfalso
      have hcf' := checkFamilyCallAt_of_ordinaryFamOf_ogc hH hfb'
      have hB'u : B' = u := ordinary_famInj_uncond hS hH hrun.bounded hcf' hcfV
      subst B'
      have hrbEq : rb = v := Option.some.inj ((hfam_spec u rb hfu).2.symm.trans hfb')
      exact hUv u (hrbEq ▸ hfu)

private theorem shapeAnchors_walked_ge6_ogc :
    IxVM.Consistency.shapeAnchors.all (fun r =>
      (Ix.SpecDigest.groupOf r < 6) || RoleVal.roleWalksBound r || RoleVal.anchorWalked r) = true :=
  rfl

private theorem preludeRoles_walked_ge6_ogc :
    IxVM.Consistency.preludeRoles.all (fun r =>
      (Ix.SpecDigest.groupOf r < 6) || RoleVal.roleWalksBound r || RoleVal.anchorWalked r) = true :=
  rfl

private theorem kept_nonUnit_walked_ge6_ogc
    (r : Ix.Kernel.Role) (hg : 6 ≤ Ix.SpecDigest.groupOf r)
    (hk : keptRole r ∨ r ∈ IxVM.Consistency.preludeRoles)
    (hnotru : ¬ (r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms)) :
    RoleVal.roleWalksBound r = true ∨ RoleVal.anchorWalked r = true := by
  rcases hk with ((hw | hs) | ha) | hp
  · exact Or.inl (by rwa [← Claim.walkedRole_eq_roleWalksBound])
  · have h := List.all_eq_true.mp shapeAnchors_walked_ge6_ogc r hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h6 | hwb) | haw
    · omega
    · exact Or.inl hwb
    · exact Or.inr haw
  · exact absurd (Or.inr ha) hnotru
  · have h := List.all_eq_true.mp preludeRoles_walked_ge6_ogc r hp
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h6 | hwb) | haw
    · omega
    · exact Or.inl hwb
    · exact Or.inr haw

private theorem opRole_walksBound_all_ogc :
    ordinaryOpRoles.all (fun r => RoleVal.roleWalksBound r) = true :=
  rfl

private theorem opRole_walksBound_ogc :
    ∀ r : Ix.Kernel.Role, r ∈ ordinaryOpRoles → RoleVal.roleWalksBound r = true :=
  fun r hr => List.all_eq_true.mp opRole_walksBound_all_ogc r hr

/-- **Unconditional `OrdinaryGroupBridgeFacts`** for every binding group `6 ≤ g < 80`:
discharges ALL 16 fields (`usedClosed`, `usedClosed₁`, `newInLogic`, `newNotAxiom`, `newNotQuot`,
`newProjMember`, `usedOwner`, `famInj`, `famFresh`, `famUsedOwner`, `acyclic`, `keptInClosure`,
`roleUnitOldStored`, `opsOwn`, `levelsParams`, `famModeled`) with ZERO residual hypotheses. -/
theorem ordinaryGroupBridgeFacts_uncond {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env) :
    OrdinaryGroupBridgeFacts calls bAddr t env E₀ (Rs g) (Rs (g + 1))
      (closureStoreOf t g (Rs g) (Rs (g + 1))) g := by
  let R := Rs g
  let R' := Rs (g + 1)
  let R₁ := closureStoreOf t g R R'
  let fam := ordinaryGroupFam calls bAddr t env E₀ R R₁ g
  have hS := hrun.collisionFree.runStore
  have hH := hrun.collisionFree.hashedStored
  have htwf : t.wf = true := hb.facts.envInv.tableWf
  have hax := ordinaryAxiomRolesDeclared_of_validated hH hrun.validated
  have hP := ordinaryPayloadFacts_of_run hrun
  have hnoColl : ¬ HashConflict calls := by
    rintro ⟨b₁, b₂, h1, h2, hne, hbl⟩; exact hne (hS.hashed_inj h1 h2 hbl)
  have hR : R = ordinaryGroupStore' calls bAddr t E₀ g := hrun.rsDef g
  have hR' : R' = ordinaryGroupStore' calls bAddr t E₀ (g + 1) := hrun.rsDef (g + 1)
  have hleR : GroupStoreLe R R' := by
    rw [hR, hR']; exact ordinaryGroupStore'_mono_ogc hrun.basisLoaded hg6
  have hle1E : ∀ y cy, recordOf R₁ y = some cy → recordOf E₀ y = some cy := by
    intro y cy hy
    have hy' : recordOf R' y = some cy := recordOf_of_storeLe_ogc closureStoreOf_le_right_ogc hy
    rw [hR'] at hy'; exact ((ordinaryGroupStore'_recordOf hrun.basisLoaded (by omega)).mp hy').2
  have hagreeR : StoresAgree R E₀ := by
    rw [hR]; exact storesAgree_ordinaryGroupStore'_ogc hrun.basisLoaded (by omega)
  have hbr : OrdinaryBasisRolesStored t := ordinaryBasisRolesStored_of_preludePinned hrun.preludePinned
  have hws : ∀ k, k < 80 → ∃ recs, OrdinaryGroupWalked calls bAddr t E₀ k recs :=
    fun k hk => ordinaryGroupWalked_exists hH hk (hrun.validated k hk)
  have hclR' : UsedClosed R' := by
    rw [hR']
    exact ordinaryGroupStore'_usedClosed_all hS hH hrun.basisLoaded hbr hax hP hws (g + 1) (by omega) (by omega)
  have hcl₁ : UsedClosed R₁ := closureStoreOf_usedClosed_uncond hrun htwf hg6 hg hb.shape.usedClosed hclR'
  obtain ⟨hInLog, hNoAx, hNoQuot, hProjMem⟩ := closureStoreOf_new_facts_ogc hrun hg6 hg hb
  have hfam_spec : ∀ B rb, fam B = some rb →
      IsGroupModeledUnit calls bAddr t env E₀ R R₁ g B ∧ ordinaryFamOf calls bAddr t g B = some rb := by
    intro B rb hfb
    dsimp only [fam, ordinaryGroupFam] at hfb
    split at hfb
    · next hM => exact ⟨hM, hfb⟩
    · cases hfb
  have hfamUnclaimed : ∀ B rb, fam B = some rb → Unclaimed fam B := by
    intro B rb hfb B' hfb'
    obtain ⟨crb', rs', hR', hGt1, -⟩ :=
      ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl (hfam_spec B' B hfb').2
    exact hR'.not_indBlock (by omega) (hfam_spec B rb hfb).1.2.1
  have hownerOfHeld : ∀ x, (recordOf R₁ x).isSome = true → NeedOk E₀ x → ¬ StoredAt t env x →
      ∃ D cx, recordOf R₁ x = some cx ∧ GroupNew R R₁ D ∧ Unclaimed fam D ∧
        OrdinaryOwns E₀ fam D x ∧
        ((¬ IsProj cx ∧ D = x) ∨
         (IsProj cx ∧
           ((D = Ix.Cert.ownerOf x cx ∧ ∃ cb, recordOf R₁ D = some cb ∧ ConstAddrOf D cb x) ∨
            (∃ rb crb, fam D = some rb ∧ rb = Ix.Cert.ownerOf x cx ∧ recordOf R₁ rb = some crb ∧ ConstAddrOf rb crb x)))) := by
    intro x hx1 hok hns
    obtain ⟨cx, hcx1⟩ := Option.isSome_iff_exists.mp hx1
    have hcxE : recordOf E₀ x = some cx := hle1E x cx hcx1
    obtain ⟨cx', hcx'E, hnb, -, -⟩ := hok
    have ec : cx' = cx := Option.some.inj (hcx'E.symm.trans hcxE); subst cx'
    have hnewX : GroupNew R R₁ x := by
      refine ⟨by rw [hcx1]; rfl, ?_⟩
      cases h0 : recordOf R x with
      | none => rfl
      | some c0 =>
        have ec0 : c0 = cx := Option.some.inj ((recordOf_of_storeLe_ogc (closureStoreOf_le_left_ogc hleR) h0).symm.trans hcx1)
        exact absurd (hb.facts.allStored x cx (ec0 ▸ h0) (fun ms hms => hnb ⟨ms, hms⟩)) hns
    by_cases hpr : IsProj cx
    · obtain ⟨cb0, hcb01, hca0⟩ := hProjMem x cx hnewX hcx1 hpr
      let B₀ := Ix.Cert.ownerOf x cx
      have hnewB0 : GroupNew R R₁ B₀ := by
        refine ⟨by rw [hcb01]; rfl, ?_⟩
        cases h0 : recordOf R B₀ with
        | none => rfl
        | some cb0' =>
          have ec0 : cb0' = cb0 := Option.some.inj ((recordOf_of_storeLe_ogc (closureStoreOf_le_left_ogc hleR) h0).symm.trans hcb01)
          subst cb0'
          rcases hca0 with ⟨hEq, -⟩ | ⟨ms, i, m, hms, hm, hxm⟩
          · dsimp only [B₀] at h0; rw [← hEq, hnewX.2] at h0; cases h0
          · obtain ⟨h1, h2⟩ := hb.shape.usedClosed.2 B₀ cb0 ms h0 hms i m hm
            have hxR : (recordOf R x).isSome = true := by
              rcases hxm with hxEq | ⟨ind, j, hind, hj, hxEq⟩
              · rw [hxEq]; dsimp only [B₀] at h1; rw [h1]; rfl
              · rw [hxEq]; dsimp only [B₀] at h2; rw [h2 ind hind j hj]; rfl
            rw [hnewX.2] at hxR; cases hxR
      by_cases hU0 : Unclaimed fam B₀
      · exact ⟨B₀, cx, hcx1, hnewB0, hU0, ⟨cb0, hle1E B₀ cb0 hcb01, Or.inl hca0⟩,
          Or.inr ⟨hpr, Or.inl ⟨rfl, cb0, hcb01, hca0⟩⟩⟩
      · have hEx : ∃ B₁, fam B₁ = some B₀ := by
          by_contra hnone; apply hU0; intro B₁ hfb1; exact hnone ⟨B₁, hfb1⟩
        obtain ⟨B₁, hfb1⟩ := hEx
        obtain ⟨cb1, _, hcb1E, -, -, -⟩ := (hfam_spec B₁ B₀ hfb1).1.2.1
        exact ⟨B₁, cx, hcx1, (hfam_spec B₁ B₀ hfb1).1.1, hfamUnclaimed B₁ B₀ hfb1,
          ⟨cb1, hcb1E, Or.inr ⟨B₀, cb0, hfb1, hle1E B₀ cb0 hcb01, hca0⟩⟩,
          Or.inr ⟨hpr, Or.inr ⟨B₀, cb0, hfb1, rfl, hcb01, hca0⟩⟩⟩
    · have hUX : Unclaimed fam x := by
        intro B' hfb'
        obtain ⟨crb', rs', hR', -, -⟩ :=
          ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl (hfam_spec B' x hfb').2
        have ec' : crb' = cx := Option.some.inj (hR'.record.symm.trans hcxE)
        exact hnb ⟨rs', ec' ▸ hR'.muts⟩
      have hstCx : Standalone cx := by
        rcases kind_cases cx with h | h | ⟨ms, h⟩
        · exact h
        · exact (hpr h).elim
        · exact (hnb ⟨ms, h⟩).elim
      exact ⟨x, cx, hcx1, hnewX, hUX,
        ⟨cx, hcxE, Or.inl (Or.inl ⟨rfl, hstCx⟩)⟩,
        Or.inl ⟨hpr, rfl⟩⟩
  refine
    { usedClosed := hclR'
      usedClosed₁ := hcl₁
      newInLogic := hInLog
      newNotAxiom := hNoAx
      newNotQuot := hNoQuot
      newProjMember := hProjMem
      usedOwner := fun A x hnewA hUA hused hok => by
        by_cases hst : StoredAt t env x
        · exact Or.inl hst
        · obtain ⟨cA, hcA1⟩ := Option.isSome_iff_exists.mp hnewA.1
          have hcAE : recordOf E₀ A = some cA := hle1E A cA hcA1
          have hx1 : (recordOf R₁ x).isSome = true := by
            obtain ⟨cA', i, hcA', hi, hget⟩ := hused
            have ec : cA' = cA := Option.some.inj (hcA'.symm.trans hcAE); subst cA'
            exact (hcl₁.1 A cA hcA1).2 i hi x hget
          obtain ⟨D, cx, hcx1, hnewD, hUD, hownD, hcases⟩ := hownerOfHeld x hx1 hok hst
          by_cases hDA : D = A
          · subst hDA
            rcases hcases with ⟨hnpCx, rfl⟩ | ⟨hpr, ⟨hEq, cb, hcb1, hca⟩ | ⟨rb, crb, hfb, hEqRb, hcrb1, hca⟩⟩
            · obtain ⟨cx', hcx'E, hnb, -, -⟩ := hok
              have ec' : cx' = cx := Option.some.inj (hcx'E.symm.trans (hle1E D cx hcx1))
              have hstCx : Standalone cx := by
                rcases kind_cases cx with h | h | ⟨ms, h⟩
                · exact h
                · exact (hnpCx h).elim
                · exact (hnb ⟨ms, ec' ▸ h⟩).elim
              exact Or.inr (Or.inl ⟨cx, hcx1, Or.inl ⟨rfl, hstCx⟩⟩)
            · exact Or.inr (Or.inl ⟨cb, hcb1, hca⟩)
            · -- `fam D = some rb` and `UsedRef E₀ D x` where `x` is a projection of `rb`:
              -- impossible by strict `minWalkSize` cycle `D < rb < x < D`!
              exfalso
              have hnpD : ¬ IsProj cA := by
                obtain ⟨_, msD, hcbDE, hmsD, -, -⟩ := (hfam_spec D rb hfb).1.2.1
                have ec : cA = _ := Option.some.inj (hcAE.symm.trans hcbDE)
                exact fun hp => proj_not_block hp ⟨msD, ec ▸ hmsD⟩
              have hexD : ∃ cs, WalkCallIn calls bAddr t (some (RoleVal.groupValLimit g)) D cs := by
                rcases walkCallIn_of_nonProj_new_R1_ogc hrun hg6 hg hb hnewD hcAE hnpD with hwD | ⟨B₀, hfb₀, -⟩
                · exact hwD
                · exfalso
                  obtain ⟨crb₀, rs₀, hR₀, hGt1, -⟩ := ordinaryFamRecRecord_of_ordinaryFamOf_ogc hS hH hnoColl hfb₀
                  exact hR₀.not_indBlock (by omega) (hfam_spec D rb hfb).1.2.1
              obtain ⟨cs_D, hlen_D, hw_D⟩ := minWalkSize_spec hexD
              have hncX : ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x :=
                fun hcov => hst (coveredAt_group_storedAt_ogc hrun hg6 hb hcov hok)
              obtain ⟨cs_x, hlt_x, hw_x⟩ := walkCallIn_usedRef hS hw_D hused hncX
              obtain ⟨cs_rb, hlt_rb, hw_rb⟩ := walkCallIn_owner hS hw_x (hle1E x cx hcx1) hpr
              rw [← hEqRb] at hw_rb
              have hcfD := checkFamilyCallAt_of_ordinaryFamOf_ogc hH (hfam_spec D rb hfb).2
              have hnc0 : ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) (Core.iprjAddr D 0) := by
                intro hcov
                obtain ⟨cbD, msD, hcbDE, hmsD, hszD, hallIndD⟩ := (hfam_spec D rb hfb).1.2.1
                have h0lt : 0 < msD.size := by omega
                obtain ⟨ind₀, hind₀⟩ := hallIndD msD[0] (Array.mem_toList_iff.mpr (Array.getElem_mem h0lt))
                have hm0 : msD[0]? = some (.indc ind₀) := by rw [Array.getElem?_eq_getElem h0lt, hind₀]
                have ec : cbD = cA := Option.some.inj (hcbDE.symm.trans hcAE); subst cbD
                have hip1 : recordOf R₁ (Core.iprjAddr D 0) = some (memberProjection D 0 (.indc ind₀)) := by
                  simpa [memberAddr, Core.iprjAddr, Core.projAddr, memberProjection, Core.Specs.Callees.memberProjInfo] using
                    (hcl₁.2 D cA msD hcA1 hmsD 0 (.indc ind₀) hm0).1
                have hok0 : NeedOk E₀ (Core.iprjAddr D 0) :=
                  ⟨memberProjection D 0 (.indc ind₀), hle1E _ _ hip1,
                    fun ⟨_, hm⟩ => by simp [memberProjection] at hm,
                    inLogic_of_isProj_ogc (memberProjection_isProj D 0 (.indc ind₀)),
                    fun cb' hcb' => by
                      rw [ownerOf_memberProjection] at hcb'
                      exact (Option.some.inj (hcb'.symm.trans hcAE)) ▸ hInLog D cA hnewD hcA1⟩
                have hst0 := coveredAt_group_storedAt_ogc hrun hg6 hb hcov hok0
                have hnew0 : GroupNew R R' (Core.iprjAddr D 0) := by
                  refine ⟨by rw [recordOf_of_storeLe_ogc closureStoreOf_le_right_ogc hip1]; rfl, ?_⟩
                  cases hr0 : recordOf R (Core.iprjAddr D 0) with
                  | none => rfl
                  | some c0 =>
                    have hown0 := (hb.shape.usedClosed.1 (Core.iprjAddr D 0) c0 hr0).1
                    have ec0 : c0 = memberProjection D 0 (.indc ind₀) :=
                      Option.some.inj ((recordOf_of_storeLe_ogc (closureStoreOf_le_left_ogc hleR) hr0).symm.trans hip1)
                    rw [ec0, ownerOf_memberProjection] at hown0
                    rw [hnewD.2] at hown0; cases hown0
                exact not_storedAt_of_groupNew_ogc hrun hg6 hb hnew0 hst0
              obtain ⟨-, hltD⟩ := minWalkSize_lt_of_recBlock_walk_ogc hS hH hrun.bounded hcfD hw_rb hnc0
              rw [← hlen_D] at hltD
              omega
          · exact Or.inr (Or.inr ⟨D, hnewD, hUD, hownD, hDA⟩)
      famInj := fun B B' rb _ _ hfb hfb' _ _ =>
        ordinary_famInj_uncond hS hH hrun.bounded
          (checkFamilyCallAt_of_ordinaryFamOf_ogc hH (hfam_spec B rb hfb).2)
          (checkFamilyCallAt_of_ordinaryFamOf_ogc hH (hfam_spec B' rb hfb').2)
      famFresh := fun B rb crb x hfb hcrb hx => by
        obtain ⟨⟨_, _, ⟨cb1, hcb1, _, y, hy, hnsY⟩, _⟩, hof⟩ := hfam_spec B rb hfb
        exact ordinary_famFresh_uncond hS hH hrun.bounded
          (checkFamilyCallAt_of_ordinaryFamOf_ogc hH hof) hb.facts.envInv hagreeR
          hb.facts.whole hb.shape.reading.provenance
          (fun cbE hcbE => by
            have ec : cb1 = cbE := Option.some.inj ((hle1E B cb1 hcb1).symm.trans hcbE)
            exact ⟨y, ec ▸ hy, hnsY⟩) hcrb hx
      famUsedOwner := fun B rb x hfb hused hok => by
        by_cases hst : StoredAt t env x
        · exact Or.inl hst
        · obtain ⟨hM, hof⟩ := hfam_spec B rb hfb
          obtain ⟨rb', hof', hnewRb'⟩ := hM.2.2.2
          have e := Option.some.inj (hof.symm.trans hof'); subst e
          obtain ⟨crb, hcrb1⟩ := Option.isSome_iff_exists.mp hnewRb'.1
          have hcrbE : recordOf E₀ rb = some crb := hle1E rb crb hcrb1
          have hx1 : (recordOf R₁ x).isSome = true := by
            obtain ⟨crb', i, hcrb', hi, hget⟩ := hused
            have ec : crb' = crb := Option.some.inj (hcrb'.symm.trans hcrbE); subst crb'
            exact (hcl₁.1 rb crb hcrb1).2 i hi x hget
          obtain ⟨D, cx, hcx1, hnewD, hUD, hownD, hcases⟩ := hownerOfHeld x hx1 hok hst
          by_cases hDB : D = B
          · subst hDB
            rcases hcases with ⟨_, rfl⟩ | ⟨hpr, ⟨hEq, cb, hcb1, hca⟩ | ⟨rb₀, crb₀, hfb₀, _, hcrb01, hca⟩⟩
            · exfalso
              obtain ⟨cbB, msB, hcbBE, hmsB, -, -⟩ := hM.2.1
              have ec : cx = cbB := Option.some.inj ((hle1E D cx hcx1).symm.trans hcbBE)
              obtain ⟨cx', hcx'E, hnb, -, -⟩ := hok
              have ec' : cx' = cx := Option.some.inj (hcx'E.symm.trans (hle1E D cx hcx1))
              exact hnb ⟨msB, (ec'.trans ec) ▸ hmsB⟩
            · exact Or.inr (Or.inl ⟨cb, hcb1, hca⟩)
            · have e0 : rb₀ = rb := Option.some.inj (hfb₀.symm.trans hfb)
              exact Or.inr (Or.inr (Or.inl ⟨crb₀, e0 ▸ hcrb01, e0 ▸ hca⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨D, hnewD, hUD, hownD, hDB⟩))
      acyclic := ordinaryGroupRankEdge_acyclic_uncond hrun hg6 hg hb hcl₁
      keptInClosure := fun r hr hk hnotru a ha => by
        have hgEq : Ix.SpecDigest.groupOf r = g := groupOf_of_mem_roleGroup_ogc g hg r hr
        have hwk := kept_nonUnit_walked_ge6_ogc r (hgEq ▸ hg6) hk hnotru
        have hreach : OrdinaryGroupReach t E₀ g a := OrdinaryGroupReach.root hr hwk ha
        obtain ⟨recsW, hw⟩ := hws g hg
        obtain ⟨rA, -, hrAa⟩ := hreach.listed hH hw
        have hrecE : recordOf E₀ a = some rA.c := by rw [← hrAa]; exact topRec_recordOf_og hH rA
        have hrecR' : recordOf R' a = some rA.c := by
          rw [hR', (ordinaryGroupStore'_recordOf_of_walkedRole hrun.basisLoaded hg6 hr hwk ha).1]
          exact hrecE
        have hnru : ¬ GroupRoleUnitAt t g a := by
          rintro ⟨r', hr', ha', hkind⟩
          have e : r = r' := addressOf_role_inj_ogc htwf ha ha'
          exact hnotru (e ▸ hkind)
        have hrecR1 : recordOf R₁ a = some rA.c := recordOf_R1_of_not_roleUnit_ogc hrecR' hnru
        have hnm : ∀ ms, rA.c.info ≠ .muts ms := fun ms hms =>
          roleBound_notBlock_ogc hS
            (hrun.validated _ (groupOf_lt_80_ogc r) r (role_mem_groupRoles_ogc r)) ha hrecE ⟨ms, hms⟩
        have hlog : InLogic rA.c :=
          (ordinaryGroupReach_safe hS hH hrun.validated hax hg hw hreach rA.c hrecE).1
        refine ⟨rA.c, hrecR1, hnm, hlog, fun hsome => ?_⟩
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.mp hsome
        have ec : c0 = rA.c := Option.some.inj ((recordOf_of_storeLe_ogc hleR hc0).symm.trans hrecR')
        exact hb.facts.allStored a rA.c (ec ▸ hc0) hnm
      roleUnitOldStored := fun r hr hru a ha hnnew => by
        have hrecE : ∃ c, recordOf E₀ a = some c ∧ recordOf R' a = some c := by
          rcases hru with hop | hstd
          · have hwk : RoleVal.roleWalksBound r = true := opRole_walksBound_ogc r hop
            obtain ⟨recsW, hw⟩ := hws g hg
            obtain ⟨rA, -, hrAa⟩ := (OrdinaryGroupReach.root hr (Or.inl hwk) ha).listed hH hw
            have hE : recordOf E₀ a = some rA.c := by rw [← hrAa]; exact topRec_recordOf_og hH rA
            exact ⟨rA.c, hE, by rw [hR', (ordinaryGroupStore'_recordOf_of_walkedRole hrun.basisLoaded hg6 hr (Or.inl hwk) ha).1]; exact hE⟩
          · obtain ⟨c, _, hE, -, -⟩ := hax r hstd a ha
            exact ⟨c, hE, by rw [hR', (ordinaryGroupStore'_recordOf_of_stdAxiom hrun.basisLoaded hg6 hr hstd ha).1]; exact hE⟩
        obtain ⟨c, hE, hR'c⟩ := hrecE
        have hRc : recordOf R a = some c := by
          cases h0 : recordOf R a with
          | none => exact (hnnew ⟨by rw [hR'c]; rfl, h0⟩).elim
          | some c0 =>
            have ec : c0 = c := Option.some.inj ((recordOf_of_storeLe_ogc hleR h0).symm.trans hR'c)
            rw [ec]
        have hnm : ∀ ms, c.info ≠ .muts ms := fun ms hms =>
          roleBound_notBlock_ogc hS
            (hrun.validated _ (groupOf_lt_80_ogc r) r (role_mem_groupRoles_ogc r)) ha hE ⟨ms, hms⟩
        exact hb.facts.allStored a c hRc hnm
      opsOwn := fun x r hnew ha hop =>
        ordinaryGroupStore'_opsOwn_uncond hrun htwf hg6 hg x r (hR ▸ hR' ▸ hnew) ha hop
      levelsParams := ordinaryGroupStore'_levelsParams_uncond hrun hg6 hg hb hclR'
      famModeled := ordinaryGroupStore'_famModeled_uncond hrun hg6 hg hb hcl₁ }

/-- **Unconditional `OrdinaryGroupGraph` + `OrdinaryGroupStepFacts`** for every binding group
`6 ≤ g < 80`, directly discharging the group closure graph with ZERO residual hypotheses. -/
theorem ordinaryGroupGraph_uncond {calls : List (Call F)} {bAddr : _root_.Address}
    {t : RoleTable} {E₀ : Ixon.Env} {Rs : Nat → Ixon.Env} {g : Nat}
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    {env : Env .anon}
    (hrun : OrdinaryBindingRun' calls bAddr t E₀ Rs)
    (hg6 : 6 ≤ g) (hg : g < 80)
    (hcl : OrdinaryGroupClosure calls bAddr t E₀ g recs)
    (hb : OrdinaryBnd.{u} t (· < g) (Rs g) env) :
    let R := Rs g
    let R' := Rs (g + 1)
    let R₁ := closureStoreOf t g R R'
    ∃ (rank : _root_.Address → Nat) (fam twin : _root_.Address → Option _root_.Address),
      OrdinaryGroupGraph t env E₀ R R' R₁ g rank fam twin ∧
      OrdinaryGroupStepFacts calls bAddr t env E₀ R R₁ g fam twin :=
  ordinaryGroupGraph_of_bindingRun hrun hrun.allBound hg6 hg hcl hb
    (ordinaryGroupBridgeFacts_uncond hrun hg6 hg hb)

end BridgeSection34

end BindingSection3

/-! ## Section 4: Model-Free Twin Recursor Bridges, `ordinaryTwinStep_uncond`, and `ordinaryTwinStored_uncond` -/

section TwinSection4

set_option maxHeartbeats 2400000

/-! ### 4.1 Pure `WrapRelLean` ↔ `WrapT` / `SymWrapT` / `WrapRel` / `RuleFollows` / `TwinRuleMatch` Algebra -/

/-- One authenticated Lean wrapper consumption step is a `consumeWrapper` step. -/
theorem consumeLeanOnce_to_consumeWrapper_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {g a : KExpr} (h : consumeLeanOnce find? g = some a) :
    consumeWrapper find? g = some a := by
  unfold consumeLeanOnce at h
  unfold consumeWrapper
  cases hfn : g.getAppFn <;> simp only [hfn] at h ⊢
  case const w us =>
    cases hargs : g.getAppArgs with
    | nil => simp only [hargs] at h; cases h
    | cons a' rest =>
      simp only [hargs] at h ⊢
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        simp only [hcond.2, ↓reduceIte]
        exact h
      · cases h
  all_goals exact h

/-- Multi-step authenticated Lean wrapper consumption embeds into `ConsumeStar`. -/
theorem consumeLeanSteps_to_consumeStar_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {k : Nat} {g a : KExpr} (h : ConsumeLeanSteps find? k g a) :
    ConsumeStar find? g a := by
  induction h with
  | zero g => exact .refl g
  | step _ h1 _ ih => exact .step (consumeLeanOnce_to_consumeWrapper_ogc h1) ih

/-- `WrapRelLean` embeds into `WrapT` whenever the target expression is `letFree`. -/
theorem wrapRelLean_to_wrapT_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {G D : KExpr} (h : WrapRelLean find? G D) (hlf : letFree D = true) :
    WrapT find? G D := by
  induction h with
  | bvar i => exact .bvar i
  | fvar _ _ => exact .fvar _ _ _
  | sort hu => exact .sort hu
  | const hus => exact .const (Binding.FamilyRecon.wrapLevels_of_lvEqList hus)
  | lit l => exact .lit l
  | app _ _ ihf iha =>
    simp only [letFree, Bool.and_eq_true] at hlf
    exact .app (ihf hlf.1) (iha hlf.2)
  | lam hpw hcs _ _ ihd ihb =>
    simp only [letFree, Bool.and_eq_true] at hlf
    exact .lam hpw (consumeLeanSteps_to_consumeStar_ogc hcs) (ihd hlf.1) (ihb hlf.2)
  | forallE hpw hcs _ _ ihd ihb =>
    simp only [letFree, Bool.and_eq_true] at hlf
    exact .forallE hpw (consumeLeanSteps_to_consumeStar_ogc hcs) (ihd hlf.1) (ihb hlf.2)
  | letE _ _ _ => simp [letFree] at hlf
  | proj _ ih => exact .proj (ih hlf)

private theorem wrapT_to_symWrapT_aux_ogc {find? : KKey → Option (ConstantInfo .anon)} :
    ∀ (n : Nat) (G D₁ D₂ : KExpr), G.sizeB < n →
      WrapT find? G D₁ → WrapT find? G D₂ → SymWrapT find? D₁ D₂
  | 0, _, _, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | n + 1, _, _, _, hlt, h₁, h₂ => by
    cases h₁ with
    | bvar i => cases h₂; exact .bvar i
    | fvar _ _ _ => cases h₂; exact .fvar _ _ _
    | sort hu₁ =>
      cases h₂ with
      | sort hu₂ => exact .sort (fun φ => (hu₁ φ).symm.trans (hu₂ φ))
    | const hus₁ =>
      cases h₂ with
      | const hus₂ =>
        have htr : ∀ {l₁ l₂ l₃ : List KLevel},
            Forall₂ (fun a b => ∀ φ, a.eval φ = b.eval φ) l₁ l₂ →
            Forall₂ (fun a b => ∀ φ, a.eval φ = b.eval φ) l₁ l₃ →
            Forall₂ (fun a b => ∀ φ, a.eval φ = b.eval φ) l₂ l₃ := by
          intro l₁ l₂ l₃ ha hb
          induction ha generalizing l₃ with
          | nil => cases hb; exact .nil
          | cons hx _ ih =>
            cases hb with
            | cons hy hrest => exact .cons (fun φ => (hx φ).symm.trans (hy φ)) (ih hrest)
        exact .const (htr hus₁ hus₂)
    | lit l => cases h₂; exact .lit l
    | app hf₁ ha₁ =>
      cases h₂ with
      | app hf₂ ha₂ =>
        simp only [Expr.sizeB] at hlt
        exact .app
          (wrapT_to_symWrapT_aux_ogc n _ _ _ (by omega) hf₁ hf₂)
          (wrapT_to_symWrapT_aux_ogc n _ _ _ (by omega) ha₁ ha₂)
    | lam hpw₁ hcs₁ hd₁ hb₁ =>
      cases h₂ with
      | lam hpw₂ hcs₂ hd₂ hb₂ =>
        simp only [Expr.sizeB] at hlt
        have hb := wrapT_to_symWrapT_aux_ogc n _ _ _ (by omega) hb₁ hb₂
        rcases hcs₁.linear hcs₂ with h12 | h21
        · obtain ⟨d₁', hstar, hd₁'⟩ := hd₁.consumeStar h12
          have hsz := hcs₂.sizeB_le
          exact .lamL (hpw₁.symm.trans hpw₂) hstar
            (wrapT_to_symWrapT_aux_ogc n _ _ _ (by omega) hd₁' hd₂) hb
        · obtain ⟨d₂', hstar, hd₂'⟩ := hd₂.consumeStar h21
          have hsz := hcs₁.sizeB_le
          exact .lamR (hpw₁.symm.trans hpw₂) hstar
            (wrapT_to_symWrapT_aux_ogc n _ _ _ (by omega) hd₁ hd₂') hb
    | forallE hpw₁ hcs₁ hd₁ hb₁ =>
      cases h₂ with
      | forallE hpw₂ hcs₂ hd₂ hb₂ =>
        simp only [Expr.sizeB] at hlt
        have hb := wrapT_to_symWrapT_aux_ogc n _ _ _ (by omega) hb₁ hb₂
        rcases hcs₁.linear hcs₂ with h12 | h21
        · obtain ⟨d₁', hstar, hd₁'⟩ := hd₁.consumeStar h12
          have hsz := hcs₂.sizeB_le
          exact .forallEL (hpw₁.symm.trans hpw₂) hstar
            (wrapT_to_symWrapT_aux_ogc n _ _ _ (by omega) hd₁' hd₂) hb
        · obtain ⟨d₂', hstar, hd₂'⟩ := hd₂.consumeStar h21
          have hsz := hcs₁.sizeB_le
          exact .forallER (hpw₁.symm.trans hpw₂) hstar
            (wrapT_to_symWrapT_aux_ogc n _ _ _ (by omega) hd₁ hd₂') hb
    | proj he₁ =>
      cases h₂ with
      | proj he₂ =>
        simp only [Expr.sizeB] at hlt
        exact .proj (wrapT_to_symWrapT_aux_ogc n _ _ _ (by omega) he₁ he₂)

/-- Two `letFree` expressions related by `WrapRelLean` to a common canonical expression `G` are
related by `SymWrapT`. -/
theorem wrapRelLean_to_symWrapT_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {G D₁ D₂ : KExpr}
    (h₁ : WrapRelLean find? G D₁) (h₂ : WrapRelLean find? G D₂)
    (hlf₁ : letFree D₁ = true) (hlf₂ : letFree D₂ = true) :
    SymWrapT find? D₁ D₂ :=
  wrapT_to_symWrapT_aux_ogc (G.sizeB + 1) G D₁ D₂ (Nat.lt_succ_self _)
    (wrapRelLean_to_wrapT_ogc h₁ hlf₁) (wrapRelLean_to_wrapT_ogc h₂ hlf₂)

private theorem mkAppN_instantiateLevelParams_ogc (ps : List LevelParam) (us : List KLevel) :
    ∀ (args : List KExpr) (f : KExpr),
      (Expr.mkAppN f args).instantiateLevelParams ps us =
        Expr.mkAppN (f.instantiateLevelParams ps us)
          (args.map (Expr.instantiateLevelParams ps us))
  | [], _ => rfl
  | a :: as, f => by
    simp only [Expr.mkAppN, List.map_cons]
    exact mkAppN_instantiateLevelParams_ogc ps us as (.app f a)

private theorem consumeWrapper_instantiateLevelParams_ogc {find? : KKey → Option (ConstantInfo .anon)}
    (ps : List LevelParam) (us : List KLevel) {t a : KExpr}
    (h : consumeWrapper find? t = some a) :
    consumeWrapper find? (t.instantiateLevelParams ps us) =
      some (a.instantiateLevelParams ps us) := by
  obtain ⟨w, lvs, rest, rfl, hw⟩ := consumeWrapper_inv h
  rw [mkAppN_instantiateLevelParams_ogc]
  simp only [Expr.instantiateLevelParams, List.map_cons]
  exact consumeWrapper_mkAppN (by simpa using hw)

private theorem consumeStar_instantiateLevelParams_ogc {find? : KKey → Option (ConstantInfo .anon)}
    (ps : List LevelParam) (us : List KLevel) {t a : KExpr}
    (h : ConsumeStar find? t a) :
    ConsumeStar find? (t.instantiateLevelParams ps us) (a.instantiateLevelParams ps us) := by
  induction h with
  | refl => exact .refl _
  | step h1 _ ih => exact .step (consumeWrapper_instantiateLevelParams_ogc ps us h1) ih

private theorem level_eval_subst_congr_ogc (ps : List LevelParam) (us : List KLevel)
    {u v : KLevel} (h : ∀ φ, u.eval φ = v.eval φ) :
    ∀ φ, (Level.subst ps us u).eval φ = (Level.subst ps us v).eval φ := by
  intro φ
  rw [Level.eval_subst, Level.eval_subst]
  exact h _

private theorem forall2_eval_subst_ogc (ps : List LevelParam) (us : List KLevel) :
    ∀ {l₁ l₂ : List KLevel},
      Forall₂ (fun a b => ∀ φ, a.eval φ = b.eval φ) l₁ l₂ →
      Forall₂ (fun a b => ∀ φ, a.eval φ = b.eval φ)
        (l₁.map (Level.subst ps us)) (l₂.map (Level.subst ps us))
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hr =>
    .cons (level_eval_subst_congr_ogc ps us h) (forall2_eval_subst_ogc ps us hr)

/-- `SymWrapT` commutes with `Expr.instantiateLevelParams`. -/
theorem symWrapT_instantiateLevelParams_ogc {find? : KKey → Option (ConstantInfo .anon)}
    (ps : List LevelParam) (us : List KLevel) {d₁ d₂ : KExpr}
    (h : SymWrapT find? d₁ d₂) :
    SymWrapT find? (d₁.instantiateLevelParams ps us) (d₂.instantiateLevelParams ps us) := by
  induction h with
  | bvar i => exact .bvar i
  | fvar i _ _ => exact .fvar i _ _
  | sort huv => exact .sort (level_eval_subst_congr_ogc ps us huv)
  | const hlv => exact .const (forall2_eval_subst_ogc ps us hlv)
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app ihf iha
  | lamL hpw hs _ _ ihd ihb =>
    exact .lamL (show Level.substPW ps us _ = Level.substPW ps us _ by rw [hpw])
      (consumeStar_instantiateLevelParams_ogc ps us hs) ihd ihb
  | lamR hpw hs _ _ ihd ihb =>
    exact .lamR (show Level.substPW ps us _ = Level.substPW ps us _ by rw [hpw])
      (consumeStar_instantiateLevelParams_ogc ps us hs) ihd ihb
  | forallEL hpw hs _ _ ihd ihb =>
    exact .forallEL (show Level.substPW ps us _ = Level.substPW ps us _ by rw [hpw])
      (consumeStar_instantiateLevelParams_ogc ps us hs) ihd ihb
  | forallER hpw hs _ _ ihd ihb =>
    exact .forallER (show Level.substPW ps us _ = Level.substPW ps us _ by rw [hpw])
      (consumeStar_instantiateLevelParams_ogc ps us hs) ihd ihb
  | proj _ ih => exact .proj ih

/-- Transport `SymWrapT` from positional level parameters back to any permutation `ps` of
`List.range ps.length`. -/
theorem symWrapT_of_posOf_perm_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {ps : List LevelParam} (hperm : ps.Perm (List.range ps.length)) {d₁ d₂ : KExpr}
    (h : SymWrapT find? (Core.posOf ps d₁) (Core.posOf ps d₂)) :
    SymWrapT find? d₁ d₂ := by
  have h1 := symWrapT_instantiateLevelParams_ogc (List.range ps.length) (ps.map .param) h
  rwa [Decl.posOf_perm_inv hperm d₁, Decl.posOf_perm_inv hperm d₂] at h1

private theorem letFree_instantiateLevelParams_ogc (ps : List LevelParam) (us : List KLevel) :
    ∀ (e : KExpr), letFree (e.instantiateLevelParams ps us) = letFree e
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lit _ => rfl
  | .app f a => by
    simp [Expr.instantiateLevelParams, letFree,
      letFree_instantiateLevelParams_ogc ps us f, letFree_instantiateLevelParams_ogc ps us a]
  | .lam t b _ => by
    simp [Expr.instantiateLevelParams, letFree,
      letFree_instantiateLevelParams_ogc ps us t, letFree_instantiateLevelParams_ogc ps us b]
  | .forallE t b _ => by
    simp [Expr.instantiateLevelParams, letFree,
      letFree_instantiateLevelParams_ogc ps us t, letFree_instantiateLevelParams_ogc ps us b]
  | .letE _ _ _ _ => rfl
  | .proj _ _ e => letFree_instantiateLevelParams_ogc ps us e

/-- Discharges `OrdinaryTwinSlotObsPerm.typeWrap` directly from two `WrapRelLean` comparisons
against a common positional canonical type `G` (covering unwrapped, one-wrapped, and both-wrapped
recursor types uniformly via `SymWrapT.exists_join`). -/
theorem typeWrap_of_wrapRelLean_pos_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {ps : List LevelParam} (hperm : ps.Perm (List.range ps.length))
    {G tyC tyA : KExpr}
    (hC : WrapRelLean find? G (Core.posOf ps tyC))
    (hA : WrapRelLean find? G (Core.posOf ps tyA))
    (hfvC : tyC.hasFvar = false) (hfvA : tyA.hasFvar = false)
    (hlfC : letFree tyC = true) (hlfA : letFree tyA = true) :
    ∃ tyG : KExpr,
      WrapRel find? tyG tyC ∧
      WrapRel find? tyG tyA ∧
      SymWrapT find? tyC tyA := by
  have hlfC' : letFree (Core.posOf ps tyC) = true := by
    unfold Core.posOf; rw [letFree_instantiateLevelParams_ogc]; exact hlfC
  have hlfA' : letFree (Core.posOf ps tyA) = true := by
    unfold Core.posOf; rw [letFree_instantiateLevelParams_ogc]; exact hlfA
  have hsymPos : SymWrapT find? (Core.posOf ps tyC) (Core.posOf ps tyA) :=
    wrapRelLean_to_symWrapT_ogc hC hA hlfC' hlfA'
  have hsym : SymWrapT find? tyC tyA := symWrapT_of_posOf_perm_ogc hperm hsymPos
  obtain ⟨tyG, hGC, hGA, hfvG, -⟩ := hsym.exists_join hlfC hlfA
  have hfvG' : tyG.hasFvar = false := hfvG hfvC hfvA
  exact ⟨tyG, hGC.toWrapRel hfvG', hGA.toWrapRel hfvG', hsym⟩

private theorem lamsAlong_of_stripLams_pw_ogc {elim : KLevel} :
    ∀ {n : Nat} {l p r pBody : KExpr} {lbs pbs : List (KExpr × BinderMeta)},
      l.stripLams n = some (lbs, r) →
      p.stripPis n = some (pbs, pBody) →
      lbs.map Prod.fst = pbs.map Prod.fst →
      (∀ b ∈ lbs, b.2.pw = Level.zeronessOf elim) →
      Binding.FamilyRecon.LamsAlong elim n l p r
  | 0, l, p, r, _, lbs, pbs, hl, hp, _, _ => by
    simp only [Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨_, rfl⟩ := hl
    exact .zero
  | n + 1, l, p, r, pBody, lbs, pbs, hl, hp, hdoms, hpw => by
    cases l with
    | lam ld lb lm =>
      cases p with
      | forallE pd pb pm =>
        simp only [Expr.stripLams] at hl
        simp only [Expr.stripPis] at hp
        cases h1 : lb.stripLams n with
        | none => rw [h1] at hl; cases hl
        | some pair1 =>
          rcases pair1 with ⟨lbs', r'⟩
          rw [h1] at hl
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          cases h2 : pb.stripPis n with
          | none => rw [h2] at hp; cases hp
          | some pair2 =>
            rcases pair2 with ⟨pbs', pBody'⟩
            rw [h2] at hp
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            simp only [List.map_cons, List.cons.injEq] at hdoms
            obtain ⟨hdEq, hdoms'⟩ := hdoms
            exact .succ
              (hpw (ld, lm) List.mem_cons_self)
              (hdEq ▸ Core.ExprLvEq.refl ld)
              (lamsAlong_of_stripLams_pw_ogc h1 h2 hdoms' (fun b hb => hpw b (List.mem_cons_of_mem _ hb)))
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        simp [Expr.stripPis] at hp
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [Expr.stripLams] at hl

private theorem peelForalls_of_stripPis_ogc :
    ∀ (n : Nat) {e body : KExpr} {bs : List (KExpr × BinderMeta)},
      e.stripPis n = some (bs, body) →
      Binding.FamilyFlat.peelForalls n e = some body
  | 0, e, body, _, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    simp [Binding.FamilyFlat.peelForalls, h.2]
  | n + 1, .forallE _ b _, body, _, h => by
    simp only [Expr.stripPis] at h
    cases h1 : b.stripPis n with
    | none => rw [h1] at h; cases h
    | some pair =>
      rcases pair with ⟨bs', b'⟩
      rw [h1] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact peelForalls_of_stripPis_ogc n h1
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

/-- Converts a circuit-extracted `RecsGeneratorEq.CompareRuleCert` directly to
`Binding.FamilyRecon.RuleFollows`. -/
theorem ruleFollows_of_compareRuleCert_ogc
    {np nmot nmin moff pos nc cidx nf : Nat} {ℓ_elim : KLevel} {dTy dRhs cBody : KExpr}
    (hcert : CompareRuleCert np nmot nmin moff pos nc ℓ_elim dTy (cidx, nf, dRhs) cBody) :
    Binding.FamilyRecon.RuleFollows dTy np nmot nmin (moff + pos) nf ℓ_elim dRhs cBody := by
  obtain ⟨_, _, preLbs, afterPre, prePbs, tyAfterPre, mbs, mdom, mcod, mbm, fLbs, fPbs, fPbody,
    hstPreL, hstPreP, hpreDoms, hprePw, hstM, hstFL, hstFP, hfDoms, hfPw⟩ := hcert
  exact ⟨afterPre, mdom, mcod, cBody, mbm,
    lamsAlong_of_stripLams_pw_ogc hstPreL hstPreP hpreDoms hprePw,
    peelForalls_of_stripPis_ogc (np + nmot + (moff + pos)) hstM,
    lamsAlong_of_stripLams_pw_ogc hstFL hstFP hfDoms hfPw,
    Core.ExprLvEq.refl cBody⟩

private theorem renameConsts_liftLooseBVars_ogc (f : KKey → KKey) (n : Nat) :
    ∀ (e : KExpr) (c : Nat),
      (e.liftLooseBVars n c).renameConsts f = (e.renameConsts f).liftLooseBVars n c
  | .bvar i, c => by simp only [Expr.liftLooseBVars, Expr.renameConsts]; split <;> rfl
  | .fvar _ t, c => by
    simp [Expr.liftLooseBVars, Expr.renameConsts]
  | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app g a, c => by
    simp [Expr.liftLooseBVars, Expr.renameConsts,
      renameConsts_liftLooseBVars_ogc f n g c, renameConsts_liftLooseBVars_ogc f n a c]
  | .lam t b _, c => by
    simp [Expr.liftLooseBVars, Expr.renameConsts,
      renameConsts_liftLooseBVars_ogc f n t c, renameConsts_liftLooseBVars_ogc f n b (c + 1)]
  | .forallE t b _, c => by
    simp [Expr.liftLooseBVars, Expr.renameConsts,
      renameConsts_liftLooseBVars_ogc f n t c, renameConsts_liftLooseBVars_ogc f n b (c + 1)]
  | .letE t v b _, c => by
    simp [Expr.liftLooseBVars, Expr.renameConsts,
      renameConsts_liftLooseBVars_ogc f n t c, renameConsts_liftLooseBVars_ogc f n v c,
      renameConsts_liftLooseBVars_ogc f n b (c + 1)]
  | .proj _ _ e, c => by
    simp [Expr.liftLooseBVars, Expr.renameConsts, renameConsts_liftLooseBVars_ogc f n e c]

private theorem renameConsts_instantiateLevelParams_ogc (f : KKey → KKey) (ps : List LevelParam)
    (us : List KLevel) :
    ∀ (e : KExpr), (e.instantiateLevelParams ps us).renameConsts f =
      (e.renameConsts f).instantiateLevelParams ps us
  | .bvar _ | .sort _ | .const _ _ | .lit _ => rfl
  | .fvar _ t => by
    simp [Expr.instantiateLevelParams, Expr.renameConsts,
      renameConsts_instantiateLevelParams_ogc f ps us t]
  | .app g a => by
    simp [Expr.instantiateLevelParams, Expr.renameConsts,
      renameConsts_instantiateLevelParams_ogc f ps us g,
      renameConsts_instantiateLevelParams_ogc f ps us a]
  | .lam t b _ => by
    simp [Expr.instantiateLevelParams, Expr.renameConsts,
      renameConsts_instantiateLevelParams_ogc f ps us t,
      renameConsts_instantiateLevelParams_ogc f ps us b]
  | .forallE t b _ => by
    simp [Expr.instantiateLevelParams, Expr.renameConsts,
      renameConsts_instantiateLevelParams_ogc f ps us t,
      renameConsts_instantiateLevelParams_ogc f ps us b]
  | .letE t v b _ => by
    simp [Expr.instantiateLevelParams, Expr.renameConsts,
      renameConsts_instantiateLevelParams_ogc f ps us t,
      renameConsts_instantiateLevelParams_ogc f ps us v,
      renameConsts_instantiateLevelParams_ogc f ps us b]
  | .proj _ _ e => by
    simp [Expr.instantiateLevelParams, Expr.renameConsts,
      renameConsts_instantiateLevelParams_ogc f ps us e]

private theorem liftLooseBVars_instantiateLevelParams_ogc (ps : List LevelParam) (us : List KLevel) :
    ∀ (e : KExpr) (n c : Nat),
      (e.liftLooseBVars n c).instantiateLevelParams ps us =
        (e.instantiateLevelParams ps us).liftLooseBVars n c
  | .bvar i, n, c => by simp only [Expr.liftLooseBVars, Expr.instantiateLevelParams]; split <;> rfl
  | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lit _, _, _ => rfl
  | .app f a, n, c => by
    simp [Expr.liftLooseBVars, Expr.instantiateLevelParams,
      liftLooseBVars_instantiateLevelParams_ogc ps us f n c,
      liftLooseBVars_instantiateLevelParams_ogc ps us a n c]
  | .lam t b _, n, c => by
    simp [Expr.liftLooseBVars, Expr.instantiateLevelParams,
      liftLooseBVars_instantiateLevelParams_ogc ps us t n c,
      liftLooseBVars_instantiateLevelParams_ogc ps us b n (c + 1)]
  | .forallE t b _, n, c => by
    simp [Expr.liftLooseBVars, Expr.instantiateLevelParams,
      liftLooseBVars_instantiateLevelParams_ogc ps us t n c,
      liftLooseBVars_instantiateLevelParams_ogc ps us b n (c + 1)]
  | .letE t v b _, n, c => by
    simp [Expr.liftLooseBVars, Expr.instantiateLevelParams,
      liftLooseBVars_instantiateLevelParams_ogc ps us t n c,
      liftLooseBVars_instantiateLevelParams_ogc ps us v n c,
      liftLooseBVars_instantiateLevelParams_ogc ps us b n (c + 1)]
  | .proj _ _ e, n, c => by
    simp [Expr.liftLooseBVars, Expr.instantiateLevelParams,
      liftLooseBVars_instantiateLevelParams_ogc ps us e n c]

private theorem exprLvEq_renameConsts_ogc (f : KKey → KKey) {e₁ e₂ : KExpr}
    (h : Core.ExprLvEq e₁ e₂) : Core.ExprLvEq (e₁.renameConsts f) (e₂.renameConsts f) := by
  induction h with
  | bvar => exact .bvar
  | fvar _ ih => exact .fvar ih
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | lit => exact .lit
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | forallE _ _ ih1 ih2 => exact .forallE ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact .letE ih1 ih2 ih3
  | proj _ ih => exact .proj ih

private theorem lamsAlong_renameConsts_ogc (f : KKey → KKey) {elim : KLevel} {n : Nat}
    {l p r : KExpr} (h : Binding.FamilyRecon.LamsAlong elim n l p r) :
    Binding.FamilyRecon.LamsAlong elim n (l.renameConsts f) (p.renameConsts f) (r.renameConsts f) := by
  induction h with
  | zero => exact .zero
  | succ hpw hdom _ ih => exact .succ hpw (exprLvEq_renameConsts_ogc f hdom) ih

private theorem peelForalls_renameConsts_ogc (f : KKey → KKey) :
    ∀ (n : Nat) {e r : KExpr}, Binding.FamilyFlat.peelForalls n e = some r →
      Binding.FamilyFlat.peelForalls n (e.renameConsts f) = some (r.renameConsts f)
  | 0, _, _, h => by simp only [Binding.FamilyFlat.peelForalls, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, .forallE _ _ _, _, h => peelForalls_renameConsts_ogc f n h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _ _, _, h
  | _ + 1, .letE _ _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Binding.FamilyFlat.peelForalls] at h

private theorem lamsAlong_letFree_ogc {elim : KLevel} {n : Nat} {l p r : KExpr}
    (h : Binding.FamilyRecon.LamsAlong elim n l p r) (hlf : letFree l = true) :
    letFree r = true := by
  induction h with
  | zero => exact hlf
  | succ _ _ _ ih =>
    simp only [letFree, Bool.and_eq_true] at hlf
    exact ih hlf.2

private theorem letFree_of_exprLvEq_ogc {e₁ e₂ : KExpr} (h : Core.ExprLvEq e₁ e₂) :
    letFree e₁ = letFree e₂ := by
  induction h with
  | bvar | fvar | sort | const | lit => rfl
  | app _ _ ih1 ih2 | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 => simp [letFree, ih1, ih2]
  | letE _ _ _ => rfl
  | proj _ ih => exact ih

private theorem exprLvEq_to_wrapT_empty_ogc {e₁ e₂ : KExpr} (h : Core.ExprLvEq e₁ e₂)
    (hlf : letFree e₁ = true) :
    WrapT (fun _ : KKey => (none : Option (ConstantInfo .anon))) e₁ e₂ := by
  induction h with
  | bvar => exact .bvar _
  | fvar _ => exact .fvar _ _ _
  | sort hu => exact .sort hu
  | const hus => exact .const (Binding.FamilyRecon.wrapLevels_of_lvEqList hus)
  | lit => exact .lit _
  | app _ _ ih1 ih2 =>
    simp only [letFree, Bool.and_eq_true] at hlf
    exact .app (ih1 hlf.1) (ih2 hlf.2)
  | lam _ _ ih1 ih2 =>
    simp only [letFree, Bool.and_eq_true] at hlf
    exact .lam rfl (.refl _) (ih1 hlf.1) (ih2 hlf.2)
  | forallE _ _ ih1 ih2 =>
    simp only [letFree, Bool.and_eq_true] at hlf
    exact .forallE rfl (.refl _) (ih1 hlf.1) (ih2 hlf.2)
  | letE _ _ _ => simp [letFree] at hlf
  | proj _ ih => exact .proj (ih hlf)

private theorem consumeWrapper_liftLooseBVars_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {t a : KExpr} (n c : Nat) (h : consumeWrapper find? t = some a) :
    consumeWrapper find? (t.liftLooseBVars n c) = some (a.liftLooseBVars n c) := by
  obtain ⟨w, us, rest, rfl, hw⟩ := consumeWrapper_inv h
  have hmk : ∀ (args : List KExpr) (f : KExpr),
      (Expr.mkAppN f args).liftLooseBVars n c =
        Expr.mkAppN (f.liftLooseBVars n c) (args.map (fun e => e.liftLooseBVars n c)) := by
    intro args; induction args with
    | nil => intro _; rfl
    | cons x xs ih => intro f; simp only [Expr.mkAppN, List.map_cons]; exact ih (.app f x)
  rw [hmk]
  simp only [Expr.liftLooseBVars, List.map_cons]
  exact consumeWrapper_mkAppN (by simpa using hw)

private theorem consumeStar_liftLooseBVars_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {t a : KExpr} (n c : Nat) (h : ConsumeStar find? t a) :
    ConsumeStar find? (t.liftLooseBVars n c) (a.liftLooseBVars n c) := by
  induction h with
  | refl => exact .refl _
  | step h1 _ ih => exact .step (consumeWrapper_liftLooseBVars_ogc n c h1) ih

private theorem symWrapT_liftLooseBVars_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {d₁ d₂ : KExpr} (h : SymWrapT find? d₁ d₂) (n c : Nat) :
    SymWrapT find? (d₁.liftLooseBVars n c) (d₂.liftLooseBVars n c) := by
  induction h generalizing c with
  | bvar i => simp only [Expr.liftLooseBVars]; split <;> exact .bvar _
  | fvar i _ _ => exact .fvar i _ _
  | sort huv => exact .sort huv
  | const hlv => exact .const hlv
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app (ihf c) (iha c)
  | lamL hpw hs _ _ ihd ihb =>
    exact .lamL hpw (consumeStar_liftLooseBVars_ogc n c hs) (ihd c) (ihb (c + 1))
  | lamR hpw hs _ _ ihd ihb =>
    exact .lamR hpw (consumeStar_liftLooseBVars_ogc n c hs) (ihd c) (ihb (c + 1))
  | forallEL hpw hs _ _ ihd ihb =>
    exact .forallEL hpw (consumeStar_liftLooseBVars_ogc n c hs) (ihd c) (ihb (c + 1))
  | forallER hpw hs _ _ ihd ihb =>
    exact .forallER hpw (consumeStar_liftLooseBVars_ogc n c hs) (ihd c) (ihb (c + 1))
  | proj _ ih => exact .proj (ih c)

private theorem consumeStar_of_exprLvEq_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {e₁ e₂ a₂ : KExpr} (heq : Core.ExprLvEq e₁ e₂) (hcs : ConsumeStar find? e₂ a₂) :
    ∃ a₁, ConsumeStar find? e₁ a₁ ∧ Core.ExprLvEq a₁ a₂ := by
  have h1 : ∀ {x₁ x₂ y₂ : KExpr}, Core.ExprLvEq x₁ x₂ → consumeWrapper find? x₂ = some y₂ →
      ∃ y₁, consumeWrapper find? x₁ = some y₁ ∧ Core.ExprLvEq y₁ y₂ := by
    intro x₁ x₂ y₂ heqW hcW
    obtain ⟨w, us, rest, rfl, hw⟩ := consumeWrapper_inv hcW
    have hmk : ∀ (args : List KExpr) {f t : KExpr},
        Core.ExprLvEq t (Expr.mkAppN f args) →
        ∃ f' args', t = Expr.mkAppN f' args' ∧ args'.length = args.length ∧
          Core.ExprLvEq f' f ∧ List.Forall₂ Core.ExprLvEq args' args := by
      intro args; induction args with
      | nil => intro f t ht; exact ⟨t, [], rfl, rfl, ht, .nil⟩
      | cons x xs ih =>
        intro f t ht
        obtain ⟨fa', xs', rfl, hlen, hfa, hxs⟩ := ih (f := .app f x) ht
        cases hfa with
        | app hf hx => exact ⟨_, _ :: xs', rfl, by simp [hlen], hf, .cons hx hxs⟩
    obtain ⟨f', args', rfl, hlen, hf, hargs⟩ := hmk (y₂ :: rest) heqW
    cases hf with
    | const _ =>
      cases hargs with
      | cons ha hrest =>
        rename_i y₁ rest₁
        have hlen' : rest₁.length = rest.length := by simpa using hlen
        exact ⟨y₁, consumeWrapper_mkAppN (by rw [hlen']; exact hw), ha⟩
  induction hcs generalizing e₁ with
  | refl => exact ⟨e₁, .refl e₁, heq⟩
  | step hc _ ih =>
    obtain ⟨a₁', hc1, heq1⟩ := h1 heq hc
    obtain ⟨a₁, hcs1, heqFin⟩ := ih heq1
    exact ⟨a₁, .step hc1 hcs1, heqFin⟩

private theorem symWrapT_congr_exprLvEq_left_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {d₁ d₁' d₂ : KExpr} (heq : Core.ExprLvEq d₁ d₁') (h : SymWrapT find? d₁' d₂) :
    SymWrapT find? d₁ d₂ := by
  induction h generalizing d₁ with
  | bvar i => cases heq; exact .bvar i
  | fvar i _ _ => cases heq; exact .fvar i _ _
  | sort huv =>
    cases heq with
    | sort h1 => exact .sort (fun φ => (h1 φ).trans (huv φ))
  | const hlv =>
    cases heq with
    | const h1 =>
      have htr : ∀ {l₁ l₂ l₃ : List KLevel},
          Forall₂ (fun a b => ∀ φ, a.eval φ = b.eval φ) l₁ l₂ →
          Forall₂ (fun a b => ∀ φ, a.eval φ = b.eval φ) l₂ l₃ →
          Forall₂ (fun a b => ∀ φ, a.eval φ = b.eval φ) l₁ l₃ := by
        intro l₁ l₂ l₃ ha hb
        induction ha generalizing l₃ with
        | nil => cases hb; exact .nil
        | cons hx _ ih =>
          cases hb with
          | cons hy hrest => exact .cons (fun φ => (hx φ).trans (hy φ)) (ih hrest)
      exact .const (htr (Binding.FamilyRecon.wrapLevels_of_lvEqList h1) hlv)
  | lit l => cases heq; exact .lit l
  | app _ _ ihf iha =>
    cases heq with
    | app hf ha => exact .app (ihf hf) (iha ha)
  | lamL hpw hs _ _ ihd ihb =>
    cases heq with
    | lam hd hb =>
      obtain ⟨a₁, hs₁, heq₁⟩ := consumeStar_of_exprLvEq_ogc hd hs
      exact .lamL hpw hs₁ (ihd heq₁) (ihb hb)
  | lamR hpw hs _ _ ihd ihb =>
    cases heq with
    | lam hd hb => exact .lamR hpw hs (ihd hd) (ihb hb)
  | forallEL hpw hs _ _ ihd ihb =>
    cases heq with
    | forallE hd hb =>
      obtain ⟨a₁, hs₁, heq₁⟩ := consumeStar_of_exprLvEq_ogc hd hs
      exact .forallEL hpw hs₁ (ihd heq₁) (ihb hb)
  | forallER hpw hs _ _ ihd ihb =>
    cases heq with
    | forallE hd hb => exact .forallER hpw hs (ihd hd) (ihb hb)
  | proj _ ih =>
    cases heq with
    | proj he => exact .proj (ih he)

private theorem symWrapT_congr_exprLvEq_right_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {d₁ d₂ d₂' : KExpr} (h : SymWrapT find? d₁ d₂) (heq : Core.ExprLvEq d₂ d₂') :
    SymWrapT find? d₁ d₂' :=
  (symWrapT_congr_exprLvEq_left_ogc heq.symm h.symm).symm

private theorem symWrapT_peelForalls_ogc {find? : KKey → Option (ConstantInfo .anon)} :
    ∀ (n : Nat) {t₁ t₂ r₁ r₂ : KExpr},
      SymWrapT find? t₁ t₂ →
      Binding.FamilyFlat.peelForalls n t₁ = some r₁ →
      Binding.FamilyFlat.peelForalls n t₂ = some r₂ →
      SymWrapT find? r₁ r₂
  | 0, _, _, _, _, h, h1, h2 => by
    simp only [Binding.FamilyFlat.peelForalls, Option.some.injEq] at h1 h2
    subst h1 h2; exact h
  | n + 1, _, _, _, _, h, h1, h2 => by
    cases h with
    | forallEL _ _ _ hb | forallER _ _ _ hb => exact symWrapT_peelForalls_ogc n hb h1 h2
    | bvar | fvar | sort | const | lit | app | lamL | lamR | proj =>
      simp [Binding.FamilyFlat.peelForalls] at h1

private theorem consumeStar_forallE_eq_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {d b a : KExpr} {m : BinderMeta} (h : ConsumeStar find? (.forallE d b m) a) :
    a = .forallE d b m := by
  cases h with
  | refl => rfl
  | step hc _ => simp [consumeWrapper, Expr.getAppFn] at hc

private theorem liftLooseBVars_eq_forallE_ogc {e d b : KExpr} {m : BinderMeta} {n c : Nat}
    (h : e.liftLooseBVars n c = .forallE d b m) :
    ∃ d₀ b₀, e = .forallE d₀ b₀ m := by
  cases e with
  | forallE d₀ b₀ m₀ =>
    simp only [Expr.liftLooseBVars, Expr.forallE.injEq] at h
    exact ⟨d₀, b₀, by rw [h.2.2]⟩
  | bvar _ => simp only [Expr.liftLooseBVars] at h; split at h <;> cases h
  | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    simp [Expr.liftLooseBVars] at h

private theorem symWrapT_of_lamsAlong_clean_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {elim : KLevel} :
    ∀ {n : Nat} {lC pC rC lW pW rW : KExpr},
      SymWrapT find? pC pW →
      Binding.FamilyRecon.LamsAlong elim n lC pC rC →
      Binding.FamilyRecon.LamsAlong elim n lW pW rW →
      SymWrapT find? rC rW →
      SymWrapT find? lC lW
  | 0, _, _, _, _, _, _, _, .zero, .zero, hr => hr
  | _ + 1, _, _, _, _, _, _, hp, .succ hpwC hdC hC', .succ hpwW hdW hW', hr => by
    cases hp with
    | forallEL _ hcs hdom hb =>
      obtain ⟨a₁, hs₁, heq₁⟩ := consumeStar_of_exprLvEq_ogc hdC hcs
      exact .lamL (hpwC.trans hpwW.symm) hs₁
        (symWrapT_congr_exprLvEq_left_ogc heq₁ (symWrapT_congr_exprLvEq_right_ogc hdom hdW.symm))
        (symWrapT_of_lamsAlong_clean_ogc hb hC' hW' hr)
    | forallER _ hcs hdom hb =>
      obtain ⟨a₂, hs₂, heq₂⟩ := consumeStar_of_exprLvEq_ogc hdW hcs
      exact .lamR (hpwC.trans hpwW.symm) hs₂
        (symWrapT_congr_exprLvEq_left_ogc hdC (symWrapT_congr_exprLvEq_right_ogc hdom heq₂.symm))
        (symWrapT_of_lamsAlong_clean_ogc hb hC' hW' hr)

/-- Symmetric rule comparison from `RuleFollows`: lifts `SymWrapT` from recursor types to renamed
rule right-hand sides. -/
theorem symWrapT_rule_of_ruleFollows_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {f : KKey → KKey} {tyC tyW rhsC rhsW cbC cbW : KExpr}
    {nP nMot nMin minor nf : Nat} {elim : KLevel}
    (hty : SymWrapT find? tyC tyW) (hty_fix : tyC.renameConsts f = tyC)
    (hC : Binding.FamilyRecon.RuleFollows tyC nP nMot nMin minor nf elim rhsC cbC)
    (hW : Binding.FamilyRecon.RuleFollows tyW nP nMot nMin minor nf elim rhsW cbW)
    (hcb : Core.ExprLvEq (cbC.renameConsts f) cbW)
    (hlfW : letFree rhsW = true) :
    SymWrapT find? (rhsC.renameConsts f) rhsW := by
  obtain ⟨afterC, mdomC, restC, sbC, mmC, hlam1C, hpeelC, hlam2C, hsbC⟩ := hC
  obtain ⟨afterW, mdomW, restW, sbW, mmW, hlam1W, hpeelW, hlam2W, hsbW⟩ := hW
  have hlam1C' : Binding.FamilyRecon.LamsAlong elim (nP + nMot + nMin) (rhsC.renameConsts f) tyC
      (afterC.renameConsts f) := by
    have h := lamsAlong_renameConsts_ogc f hlam1C
    rwa [hty_fix] at h
  have hpeelC' : Binding.FamilyFlat.peelForalls (nP + nMot + minor) tyC =
      some (.forallE (mdomC.renameConsts f) (restC.renameConsts f) mmC) := by
    have h := peelForalls_renameConsts_ogc f (nP + nMot + minor) hpeelC
    rwa [hty_fix] at h
  have hmdom_fix : mdomC.renameConsts f = mdomC := by
    have h := Option.some.inj (hpeelC'.symm.trans hpeelC)
    injection h
  have hlam2C' : Binding.FamilyRecon.LamsAlong elim nf (afterC.renameConsts f)
      (mdomC.liftLooseBVars (nMin - minor) 0) (sbC.renameConsts f) := by
    have h := lamsAlong_renameConsts_ogc f hlam2C
    rw [renameConsts_liftLooseBVars_ogc, hmdom_fix] at h
    exact h
  have hsb_lv : Core.ExprLvEq (sbC.renameConsts f) sbW :=
    ((exprLvEq_renameConsts_ogc f hsbC).trans hcb).trans hsbW.symm
  have hlf_sbW : letFree sbW = true := lamsAlong_letFree_ogc hlam2W (lamsAlong_letFree_ogc hlam1W hlfW)
  have hlf_sbC : letFree (sbC.renameConsts f) = true := by
    rw [letFree_of_exprLvEq_ogc hsb_lv]; exact hlf_sbW
  have hsb : SymWrapT find? (sbC.renameConsts f) sbW :=
    SymWrapT.of_wrapT ((exprLvEq_to_wrapT_empty_ogc hsb_lv hlf_sbC).mono_empty (find? := find?))
  have hafter : SymWrapT find? (afterC.renameConsts f) afterW := by
    cases nf with
    | zero => cases hlam2C; cases hlam2W; exact hsb
    | succ nf' =>
      have hpeel_s := symWrapT_peelForalls_ogc (nP + nMot + minor) hty hpeelC hpeelW
      have hdomC_fa : ∃ d b m, mdomC = .forallE d b m := by
        generalize hm : mdomC.liftLooseBVars (nMin - minor) 0 = mL at hlam2C
        cases hlam2C
        obtain ⟨d₀, b₀, heq⟩ := liftLooseBVars_eq_forallE_ogc hm
        exact ⟨d₀, b₀, _, heq⟩
      have hdomW_fa : ∃ d b m, mdomW = .forallE d b m := by
        generalize hm : mdomW.liftLooseBVars (nMin - minor) 0 = mL at hlam2W
        cases hlam2W
        obtain ⟨d₀, b₀, heq⟩ := liftLooseBVars_eq_forallE_ogc hm
        exact ⟨d₀, b₀, _, heq⟩
      have hdomM : SymWrapT find? mdomC mdomW := by
        cases hpeel_s with
        | forallEL _ hcs hd _ =>
          obtain ⟨d₀, b₀, m₀, rfl⟩ := hdomC_fa
          have ha := consumeStar_forallE_eq_ogc hcs; subst ha; exact hd
        | forallER _ hcs hd _ =>
          obtain ⟨d₀, b₀, m₀, rfl⟩ := hdomW_fa
          have ha := consumeStar_forallE_eq_ogc hcs; subst ha; exact hd
      exact symWrapT_of_lamsAlong_clean_ogc (symWrapT_liftLooseBVars_ogc hdomM (nMin - minor) 0) hlam2C' hlam2W hsb
  exact symWrapT_of_lamsAlong_clean_ogc hty hlam1C' hlam1W hafter

private theorem lamsAlong_to_lamDomAlong_ogc {elim : KLevel} :
    ∀ {n : Nat} {l p r : KExpr},
      Binding.FamilyRecon.LamsAlong elim n l p r → letFree l = true →
      LamDomAlong n l p r ∧ letFree r = true
  | 0, _, _, _, .zero, hlf => ⟨.zero, hlf⟩
  | _ + 1, _, _, _, .succ _ hdom hrest, hlf => by
    simp only [letFree, Bool.and_eq_true] at hlf
    obtain ⟨hL, hlfR⟩ := lamsAlong_to_lamDomAlong_ogc hrest hlf.2
    exact ⟨.succ (exprLvEq_to_wrapT_empty_ogc hdom hlf.1) hL, hlfR⟩

private theorem lamsAlong_to_stripLams_ogc {elim : KLevel} {n : Nat} {l p r : KExpr}
    (h : Binding.FamilyRecon.LamsAlong elim n l p r) : stripLams n l = some r := by
  induction h with
  | zero => rfl
  | succ _ _ _ ih => exact ih

private theorem stripLams_of_exprLvEq_ogc :
    ∀ (n : Nat) {e₁ e₂ r₂ : KExpr},
      Core.ExprLvEq e₁ e₂ → stripLams n e₂ = some r₂ →
      ∃ r₁, stripLams n e₁ = some r₁ ∧ Core.ExprLvEq r₁ r₂
  | 0, _, _, _, h, hs => by
    simp only [stripLams, Option.some.injEq] at hs; subst hs; exact ⟨_, rfl, h⟩
  | n + 1, _, _, _, h, hs => by
    cases h with
    | lam _ hb => exact stripLams_of_exprLvEq_ogc n hb hs
    | bvar | fvar | sort | const | app | forallE | letE | lit | proj => simp [stripLams] at hs

private theorem wrapT_empty_instantiateLevelParams_ogc (ps : List LevelParam) (us : List KLevel)
    {e₁ e₂ : KExpr}
    (h : WrapT (fun _ : KKey => (none : Option (ConstantInfo .anon))) e₁ e₂) :
    WrapT (fun _ : KKey => (none : Option (ConstantInfo .anon)))
      (e₁.instantiateLevelParams ps us) (e₂.instantiateLevelParams ps us) := by
  induction h with
  | bvar i => exact .bvar i
  | fvar i _ _ => exact .fvar i _ _
  | sort huv => exact .sort (level_eval_subst_congr_ogc ps us huv)
  | const hlv => exact .const (forall2_eval_subst_ogc ps us hlv)
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app ihf iha
  | lam hpw hs _ _ ihd ihb =>
    rcases hs.eq_of_empty with rfl
    exact .lam (show Level.substPW ps us _ = Level.substPW ps us _ by rw [hpw])
      (.refl _) ihd ihb
  | forallE hpw hs _ _ ihd ihb =>
    rcases hs.eq_of_empty with rfl
    exact .forallE (show Level.substPW ps us _ = Level.substPW ps us _ by rw [hpw])
      (.refl _) ihd ihb
  | proj _ ih => exact .proj ih

private theorem lamDomAlong_instantiateLevelParams_ogc (ps : List LevelParam) (us : List KLevel)
    {n : Nat} {l p r : KExpr} (h : LamDomAlong n l p r) :
    LamDomAlong n (l.instantiateLevelParams ps us) (p.instantiateLevelParams ps us)
      (r.instantiateLevelParams ps us) := by
  induction h with
  | zero => exact .zero
  | succ hdom _ ih => exact .succ (wrapT_empty_instantiateLevelParams_ogc ps us hdom) ih

private theorem stripLams_instantiateLevelParams_ogc (ps : List LevelParam) (us : List KLevel) :
    ∀ (n : Nat) {e r : KExpr},
      stripLams n e = some r →
      stripLams n (e.instantiateLevelParams ps us) = some (r.instantiateLevelParams ps us)
  | 0, _, _, h => by simp only [stripLams, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, .lam _ b _, _, h => stripLams_instantiateLevelParams_ogc ps us n h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .forallE _ _ _, _, h
  | _ + 1, .letE _ _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [stripLams] at h

private theorem renameConsts_eq_self_of_exprLvEq_ogc {f : KKey → KKey} {e₁ e₂ : KExpr}
    (h : Core.ExprLvEq e₁ e₂) (h2 : e₂.renameConsts f = e₂) : e₁.renameConsts f = e₁ := by
  induction h with
  | bvar | sort _ | lit => rfl
  | fvar _ ih =>
    simp only [Expr.renameConsts, Expr.fvar.injEq, true_and] at h2 ⊢
    exact ih h2
  | const _ =>
    simp only [Expr.renameConsts, Expr.const.injEq, and_true] at h2 ⊢
    exact h2
  | app _ _ ih1 ih2 =>
    simp only [Expr.renameConsts, Expr.app.injEq] at h2 ⊢
    exact ⟨ih1 h2.1, ih2 h2.2⟩
  | lam _ _ ih1 ih2 =>
    simp only [Expr.renameConsts, Expr.lam.injEq, and_true] at h2 ⊢
    exact ⟨ih1 h2.1, ih2 h2.2⟩
  | forallE _ _ ih1 ih2 =>
    simp only [Expr.renameConsts, Expr.forallE.injEq, and_true] at h2 ⊢
    exact ⟨ih1 h2.1, ih2 h2.2⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    simp only [Expr.renameConsts, Expr.letE.injEq, and_true] at h2 ⊢
    exact ⟨ih1 h2.1, ih2 h2.2.1, ih3 h2.2.2⟩
  | proj _ ih =>
    simp only [Expr.renameConsts, Expr.proj.injEq, true_and] at h2 ⊢
    exact ih h2

private theorem lamDomsFix_of_lamsAlong_ogc {f : KKey → KKey} {elim : KLevel} :
    ∀ {n : Nat} {lC pC rC lW pW rW : KExpr},
      Binding.FamilyRecon.LamsAlong elim n lC pC rC →
      Binding.FamilyRecon.LamsAlong elim n lW pW rW →
      pC.renameConsts f = pC → pW.renameConsts f = pW →
      LamDomsFix f n lC lW
  | 0, _, _, _, _, _, _, .zero, .zero, _, _ => .zero
  | _ + 1, _, _, _, _, _, _, .succ _ hdC hC', .succ _ hdW hW', hpC, hpW => by
    simp only [Expr.renameConsts, Expr.forallE.injEq] at hpC hpW
    exact .succ
      (renameConsts_eq_self_of_exprLvEq_ogc hdC hpC.1)
      (renameConsts_eq_self_of_exprLvEq_ogc hdW hpW.1)
      (lamDomsFix_of_lamsAlong_ogc hC' hW' hpC.2.1 hpW.2.1)

private theorem lamDomsFix_add_ogc {f : KKey → KKey} :
    ∀ {m n : Nat} {lC lW rC rW : KExpr},
      LamDomsFix f m lC lW →
      stripLams m lC = some rC → stripLams m lW = some rW →
      LamDomsFix f n rC rW →
      LamDomsFix f (m + n) lC lW
  | 0, _, _, _, _, _, .zero, hC, hW, hr => by
    simp only [stripLams, Option.some.injEq] at hC hW
    subst hC hW; simpa using hr
  | m + 1, n, _, _, _, _, .succ hdC hdW hrest, hC, hW, hr => by
    rw [Nat.succ_add]
    exact .succ hdC hdW (lamDomsFix_add_ogc hrest hC hW hr)

private theorem lamDomsFix_congr_left_ogc {f : KKey → KKey} :
    ∀ {n : Nat} {lC lC' lW : KExpr},
      Core.ExprLvEq lC lC' → LamDomsFix f n lC' lW → LamDomsFix f n lC lW
  | 0, _, _, _, _, .zero => .zero
  | _ + 1, _, _, _, heq, .succ hdC hdW hrest => by
    cases heq with
    | lam hd hb =>
      exact .succ (renameConsts_eq_self_of_exprLvEq_ogc hd hdC) hdW
        (lamDomsFix_congr_left_ogc hb hrest)

private theorem lamDomsFix_instantiateLevelParams_ogc {f : KKey → KKey}
    (ps : List LevelParam) (us : List KLevel) :
    ∀ {n : Nat} {lC lW : KExpr},
      LamDomsFix f n lC lW →
      LamDomsFix f n (lC.instantiateLevelParams ps us) (lW.instantiateLevelParams ps us)
  | 0, _, _, .zero => .zero
  | _ + 1, _, _, .succ hdC hdW hrest =>
    .succ
      (by rw [renameConsts_instantiateLevelParams_ogc, hdC])
      (by rw [renameConsts_instantiateLevelParams_ogc, hdW])
      (lamDomsFix_instantiateLevelParams_ogc ps us hrest)

private theorem peelForalls_instantiateLevelParams_ogc (ps : List LevelParam) (us : List KLevel) :
    ∀ (n : Nat) {e r : KExpr},
      Binding.FamilyFlat.peelForalls n e = some r →
      Binding.FamilyFlat.peelForalls n (e.instantiateLevelParams ps us) =
        some (r.instantiateLevelParams ps us)
  | 0, _, _, h => by simp only [Binding.FamilyFlat.peelForalls, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, .forallE _ _ _, _, h => peelForalls_instantiateLevelParams_ogc ps us n h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _ _, _, h
  | _ + 1, .letE _ _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Binding.FamilyFlat.peelForalls] at h

private theorem stripLams_renameConsts_ogc (f : KKey → KKey) :
    ∀ (n : Nat) {e r : KExpr}, stripLams n e = some r →
      stripLams n (e.renameConsts f) = some (r.renameConsts f)
  | 0, _, _, h => by simp only [stripLams, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, .lam _ b _, _, h => stripLams_renameConsts_ogc f n h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .forallE _ _ _, _, h
  | _ + 1, .letE _ _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [stripLams] at h

/-- Builds `TwinRuleMatch` together with a common `WrapRel` ancestor `rhsG` at level parameters `ps`
from `SymWrapT` on positional types and `RuleFollows` on both canonical and twin rules, via
IxCK's `SymWrapT.exists_join_prefix`. -/
theorem twinRuleMatch_with_join_of_ruleFollows_ogc {find? : KKey → Option (ConstantInfo .anon)}
    {f : KKey → KKey} {ps : List LevelParam} (hperm : ps.Perm (List.range ps.length))
    {tyC_ld tyW_ld tyW' rC_rhs rhsC_ld rW'_rhs rhsW_ld cbC cbW : KExpr}
    {nP nMot nMin minor nf : Nat} {elim : KLevel}
    (hty_sym : SymWrapT find? tyC_ld tyW_ld)
    (htyC_fix : tyC_ld.renameConsts f = tyC_ld)
    (htyW_fix : tyW_ld.renameConsts f = tyW_ld)
    (htyW_eq : Core.posOf ps tyW' = tyW_ld)
    (hrhsC_lv : Core.ExprLvEq (Core.posOf ps rC_rhs) rhsC_ld)
    (hrhsW_eq : Core.posOf ps rW'_rhs = rhsW_ld)
    (hfvC : rC_rhs.hasFvar = false) (hfvW : rW'_rhs.hasFvar = false)
    (hlfC : letFree rC_rhs = true) (hlfW : letFree rW'_rhs = true)
    (hmin_lt : minor < nMin)
    (hC : Binding.FamilyRecon.RuleFollows tyC_ld nP nMot nMin minor nf elim rhsC_ld cbC)
    (hW : Binding.FamilyRecon.RuleFollows tyW_ld nP nMot nMin minor nf elim rhsW_ld cbW)
    (hcb : Core.ExprLvEq (cbC.renameConsts f) cbW) :
    ∃ rhsG : KExpr,
      WrapRel find? rhsG rC_rhs ∧
      WrapRel find? (rhsG.renameConsts f) rW'_rhs ∧
      TwinRuleMatch find? f tyW' rC_rhs rW'_rhs := by
  have hlfW_ld : letFree rhsW_ld = true := by
    rw [← hrhsW_eq]; unfold Core.posOf; rw [letFree_instantiateLevelParams_ogc]; exact hlfW
  have hsym_ld : SymWrapT find? (rhsC_ld.renameConsts f) rhsW_ld :=
    symWrapT_rule_of_ruleFollows_ogc hty_sym htyC_fix hC hW hcb hlfW_ld
  have hsym_pos : SymWrapT find? (Core.posOf ps (rC_rhs.renameConsts f)) (Core.posOf ps rW'_rhs) := by
    rw [hrhsW_eq]
    unfold Core.posOf
    rw [← renameConsts_instantiateLevelParams_ogc]
    exact symWrapT_congr_exprLvEq_left_ogc (exprLvEq_renameConsts_ogc f hrhsC_lv) hsym_ld
  have hsym_fin : SymWrapT find? (rC_rhs.renameConsts f) rW'_rhs :=
    symWrapT_of_posOf_perm_ogc hperm hsym_pos
  obtain ⟨afterC, mdomC, restC, sbC_ld, mmC, hlam1C, hpeelC, hlam2C, hsbC⟩ := hC
  obtain ⟨afterW_pos, mdomW_pos, restW_pos, sbW_pos, mmW, hlam1W, hpeelW, hlam2W, hsbW⟩ := hW
  obtain ⟨hLD1_pos, hlf_afterW⟩ := lamsAlong_to_lamDomAlong_ogc hlam1W hlfW_ld
  obtain ⟨hLD2_pos, hlf_sbW⟩ := lamsAlong_to_lamDomAlong_ogc hlam2W hlf_afterW
  have hSC_ld : stripLams (nP + nMot + nMin + nf) rhsC_ld = some sbC_ld := by
    rw [Ix.Kernel.Semantics.stripLams_add, lamsAlong_to_stripLams_ogc hlam1C]
    exact lamsAlong_to_stripLams_ogc hlam2C
  have hSW_ld : stripLams (nP + nMot + nMin + nf) rhsW_ld = some sbW_pos := by
    rw [Ix.Kernel.Semantics.stripLams_add, lamsAlong_to_stripLams_ogc hlam1W]
    exact lamsAlong_to_stripLams_ogc hlam2W
  obtain ⟨sbC_pos, hSC_pos, hsbC_pos_lv⟩ := stripLams_of_exprLvEq_ogc _ hrhsC_lv hSC_ld
  have hsb_pos_lv : Core.ExprLvEq (sbC_pos.renameConsts f) sbW_pos :=
    ((exprLvEq_renameConsts_ogc f (hsbC_pos_lv.trans hsbC)).trans hcb).trans hsbW.symm
  have hlf_sbC_pos : letFree (sbC_pos.renameConsts f) = true := by
    rw [letFree_of_exprLvEq_ogc hsb_pos_lv]; exact hlf_sbW
  have hBase_pos : WrapT (fun _ : KKey => (none : Option (ConstantInfo .anon)))
      (sbC_pos.renameConsts f) sbW_pos :=
    exprLvEq_to_wrapT_empty_ogc hsb_pos_lv hlf_sbC_pos
  let inst : KExpr → KExpr := Expr.instantiateLevelParams (List.range ps.length) (ps.map .param)
  have hinst_tyW : inst tyW_ld = tyW' := by
    dsimp only [inst]; rw [← htyW_eq]; exact Decl.posOf_perm_inv hperm tyW'
  have hinst_rhsW : inst rhsW_ld = rW'_rhs := by
    dsimp only [inst]; rw [← hrhsW_eq]; exact Decl.posOf_perm_inv hperm rW'_rhs
  have hLD1 : LamDomAlong (nP + nMot + nMin) rW'_rhs tyW' (inst afterW_pos) := by
    have h := lamDomAlong_instantiateLevelParams_ogc (List.range ps.length) (ps.map .param) hLD1_pos
    simpa only [inst, hinst_rhsW, hinst_tyW] using h
  have hLD2 : LamDomAlong nf (inst afterW_pos)
      ((inst mdomW_pos).liftLooseBVars (nMin - minor) 0) (inst sbW_pos) := by
    have h := lamDomAlong_instantiateLevelParams_ogc (List.range ps.length) (ps.map .param) hLD2_pos
    simpa only [inst, liftLooseBVars_instantiateLevelParams_ogc] using h
  have hpeelW_base : Binding.FamilyFlat.peelForalls (nP + nMot + minor) tyW' =
      some (.forallE (inst mdomW_pos) (inst restW_pos)
        { mmW with pw := Level.substPW (List.range ps.length) (ps.map .param) mmW.pw }) := by
    have h := peelForalls_instantiateLevelParams_ogc (List.range ps.length) (ps.map .param)
      (nP + nMot + minor) hpeelW
    simpa only [inst, hinst_tyW, Expr.instantiateLevelParams] using h
  have hstripPiW : ∃ bs, tyW'.stripPis (nP + nMot + minor) =
      some (bs, .forallE (inst mdomW_pos) (inst restW_pos)
        { mmW with pw := Level.substPW (List.range ps.length) (ps.map .param) mmW.pw }) := by
    have aux : ∀ (k : Nat) (e r : KExpr),
        Binding.FamilyFlat.peelForalls k e = some r → ∃ bs, e.stripPis k = some (bs, r) := by
      intro k; induction k with
      | zero =>
        intro e r h; simp only [Binding.FamilyFlat.peelForalls, Option.some.injEq] at h
        exact ⟨[], by simp [Expr.stripPis, h]⟩
      | succ k ih =>
        intro e r h
        cases e with
        | forallE d b m =>
          obtain ⟨bs, hbs⟩ := ih b r h
          exact ⟨(d, m) :: bs, by simp [Expr.stripPis, hbs]⟩
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ => simp [Binding.FamilyFlat.peelForalls] at h
    exact aux (nP + nMot + minor) tyW' _ hpeelW_base
  obtain ⟨bsW, hbsW⟩ := hstripPiW
  have hSC_base : stripLams (nP + nMot + nMin + nf) rC_rhs = some (inst sbC_pos) := by
    have h := stripLams_instantiateLevelParams_ogc (List.range ps.length) (ps.map .param) _ hSC_pos
    simpa only [inst, Decl.posOf_perm_inv hperm rC_rhs] using h
  have hSW_pos : stripLams (nP + nMot + nMin + nf) (Core.posOf ps rW'_rhs) = some sbW_pos := by
    rwa [hrhsW_eq]
  have hSW_base : stripLams (nP + nMot + nMin + nf) rW'_rhs = some (inst sbW_pos) := by
    have h := stripLams_instantiateLevelParams_ogc (List.range ps.length) (ps.map .param) _ hSW_pos
    simpa only [inst, Decl.posOf_perm_inv hperm rW'_rhs] using h
  have hBase : WrapT (fun _ : KKey => (none : Option (ConstantInfo .anon)))
      ((inst sbC_pos).renameConsts f) (inst sbW_pos) := by
    have h := wrapT_empty_instantiateLevelParams_ogc (List.range ps.length) (ps.map .param) hBase_pos
    dsimp only [inst]
    rw [← renameConsts_instantiateLevelParams_ogc] at h
    exact h
  have hMatch : TwinRuleMatch find? f tyW' rC_rhs rW'_rhs :=
    ⟨hsym_fin, nP + nMot + nMin, nf, inst afterW_pos, inst sbW_pos, (inst sbC_pos).renameConsts f,
      hLD1,
      Or.inr ⟨nP + nMot + minor, bsW, inst mdomW_pos, inst restW_pos, _,
        by omega, hbsW, by
          rw [show nP + nMot + nMin - (nP + nMot + minor) = nMin - minor by omega]
          exact hLD2⟩,
      stripLams_renameConsts_ogc f _ hSC_base, hBase⟩
  have hmdomC_fix : mdomC.renameConsts f = mdomC := by
    have h := peelForalls_renameConsts_ogc f (nP + nMot + minor) hpeelC
    rw [htyC_fix] at h
    have h1 := Option.some.inj (h.symm.trans hpeelC)
    injection h1
  have hmdomW_fix : mdomW_pos.renameConsts f = mdomW_pos := by
    have h := peelForalls_renameConsts_ogc f (nP + nMot + minor) hpeelW
    rw [htyW_fix] at h
    have h1 := Option.some.inj (h.symm.trans hpeelW)
    injection h1
  have hfix_ld : LamDomsFix f (nP + nMot + nMin + nf) rhsC_ld rhsW_ld :=
    lamDomsFix_add_ogc
      (lamDomsFix_of_lamsAlong_ogc hlam1C hlam1W htyC_fix htyW_fix)
      (lamsAlong_to_stripLams_ogc hlam1C) (lamsAlong_to_stripLams_ogc hlam1W)
      (lamDomsFix_of_lamsAlong_ogc hlam2C hlam2W
        (by rw [renameConsts_liftLooseBVars_ogc, hmdomC_fix])
        (by rw [renameConsts_liftLooseBVars_ogc, hmdomW_fix]))
  have hfix_pos : LamDomsFix f (nP + nMot + nMin + nf) (Core.posOf ps rC_rhs) (Core.posOf ps rW'_rhs) := by
    rw [hrhsW_eq]
    exact lamDomsFix_congr_left_ogc hrhsC_lv hfix_ld
  have hfix : LamDomsFix f (nP + nMot + nMin + nf) rC_rhs rW'_rhs := by
    have h := lamDomsFix_instantiateLevelParams_ogc (List.range ps.length) (ps.map .param) hfix_pos
    rwa [Decl.posOf_perm_inv hperm rC_rhs, Decl.posOf_perm_inv hperm rW'_rhs] at h
  obtain ⟨rhsG, hGC, hGW⟩ :=
    SymWrapT.exists_join_prefix (nP + nMot + nMin + nf) hMatch.1 hSC_base hSW_base hBase hfix
      hfvC hfvW hlfC hlfW
  exact ⟨rhsG, hGC, hGW, hMatch⟩

/-! ### 4.2 Unconditional `OrdinaryTwinSlotObsPerm`, `ordinaryTwinStep_uncond`, and `ordinaryTwinStored_uncond` -/

/-- Per-slot twin recursor observations tying a `CheckFamilyCallAt` run on twin block `(A, c)`
to its already-stored canonical recursor block `(rb, crb)` in `cS.env`, using `WrapRelLean`
(from `Stage4Closure.wrap_rel_any_mode_spec` / `WrapRelLean.ofExprSemEq`),
`RecsGeneratorEq.CompareRuleCert`, `Stage4Closure.get_ci_rprj_canon_tmExact`, and
`OrdinaryTwinStep.twinRuleJ_of_scopedMajor` (zero channel-7, zero `.model` companions). -/
structure ScopedTwinSlotBridge (cS : ScopedCtx) (calls : List (Call F))
    (rc block recBlock originals flat own family count np bnl off : SV)
    (hStart hEnd : Heap F) (t : RoleTable) (E₀ : Ixon.Env)
    (A : _root_.Address) (c : Ixon.Constant)
    (ws : List (TwinRecPart .anon)) (j : Nat) (w : TwinRecPart .anon)
    (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr) : Prop where
  modelNone : w.model? = none
  cvW'Eq : w.cvW' = { w.cvW with type := tyA }
  keyFromConst : ∃ x, ConstAddrOf A c x ∧ w.cvW.name = keyOf t x ∧
    ∃ ci₀, Reads t E₀ x ci₀ ∧ StoredAs (.recInfo w.cvW' w.mI w.rP w.rulesW') ci₀
  rnlLt : rnl < 4294967296
  lpsPerm : w.cvW.levelParams.Perm (List.range rnl)
  unres : reservedBasisNames.contains w.cvW.name = false
  nproj : w.cvW.name.isProjFnShape = false
  lb : w.cvW.type.looseBVarsBounded 0 = true
  nfv : w.cvW.type.hasFvar = false
  annT : Annotates tyA w.cvW.type
  resA : tyA.constsResolve cS.env = true
  slotFacts : ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
    j slotAddr hStart hEnd
  slotRep : ∀ ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi,
    Heap.Extends hStart h →
    ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
    loadValue m₁ x = .ok ci →
    ci = .construct "KernelTypes::KConstantInfo" "Rec"
      [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
    ScopedHeaderFacts calls rc block recBlock originals family ptr count np bnl off
      (.field (j : F)) ci m₁ m₂ →
    nl' = .field (rnl : F) ∧
      ∃ Γ, Decl.TmExact cS.κ 0 Γ m₁ 0 (Core.posOf w.cvW.levelParams tyA) ty
  canonFind : cS.env.find? w.kC = some (.recInfo w.cvC w.mI w.rP w.rulesC)
  lpsCanon : w.cvW.levelParams = w.cvC.levelParams
  canonHasFvar : w.cvC.type.hasFvar = false
  canonLetFree : letFree w.cvC.type = true
  majorAgree : ∀ bsW domW bodyW bmW,
    tyA.stripPis w.mI = some (bsW, .forallE domW bodyW bmW) →
    ∃ bsC domC bodyC bmC,
      w.cvC.type.stripPis w.mI = some (bsC, .forallE domC bodyC bmC) ∧
      domW.getAppFn = domC.getAppFn ∧
      domW.getAppArgs = domC.getAppArgs
  canonTyGen : ∃ tyG_pos : KExpr,
    WrapRelLean cS.env.find? tyG_pos (Core.posOf w.cvW.levelParams w.cvC.type) ∧
    WrapRelLean cS.env.find? tyG_pos (Core.posOf w.cvW.levelParams tyA)
  tyCFix : (Core.posOf w.cvW.levelParams w.cvC.type).renameConsts (twinRenameOf ws) =
    Core.posOf w.cvW.levelParams w.cvC.type
  tyWFix : (Core.posOf w.cvW.levelParams tyA).renameConsts (twinRenameOf ws) =
    Core.posOf w.cvW.levelParams tyA
  rulesLen : w.rulesW.length = w.rulesW'.length
  rulesBridge : ∀ (npN nmotN nminN niN : Nat) (tyM expectedM auxM argsM levelsM : SV)
      (hM hM' : Heap F),
    ScopedMajorFacts calls tyM (.field (npN : F)) (.field (nmotN : F)) (.field (nminN : F))
      (.field (niN : F)) expectedM auxM argsM levelsM hM hM' →
    w.rP = npN + nmotN + nminN →
    w.mI = npN + nmotN + nminN + niN →
    npN + nmotN + nminN + niN < 549755813888 →
    cS.tmk 0 Core.FireAux.Γ₀ 0 hM (Core.posOf w.cvW.levelParams tyA) tyM →
    Forall₂ (fun (p : RecRule .anon × RecRule .anon) rC =>
      p.1.ctor = p.2.ctor ∧
      p.1.nfields = p.2.nfields ∧
      p.1.rhs.looseBVarsBounded 0 = true ∧
      p.1.rhs.hasFvar = false ∧
      Annotates p.2.rhs p.1.rhs ∧
      p.2.rhs.allLevelParamsDefined w.cvC.levelParams = true ∧
      p.2.rhs.constsResolve ⟨twinProv ws ++ cS.env.consts⟩ = true ∧
      p.2.ctor = rC.ctor ∧
      p.2.nfields = rC.nfields ∧
      p.2.ctorParams = rC.ctorParams ∧
      p.2.fire = rC.fire ∧
      p.2.k = rC.k ∧
      p.2.paramsBlind = rC.paramsBlind ∧
      p.2.eta = Ix.Kernel.recRuleEtaOf cS.env.find? w.cvW.name rC.ctor ∧
      rC.rhs.hasFvar = false ∧
      letFree rC.rhs = true ∧
      (p.2.fire = .plain →
        auxM = .field 0 ∧ p.2.ctorParams = npN ∧
        Decl.TmExact cS.κ 0 Core.FireAux.Γ₀ hM 0 (Core.posOf w.cvW.levelParams tyA) tyM ∧
        ∃ expLvls, RepKLevelList hM expLvls levelsM ∧
          ∀ cvj cnP cnF, cS.env.find? p.2.ctor = some (.ctorInfo cvj cnP cnF) →
            cvj.levelParams.map Level.param =
              expLvls.map (Level.subst (List.range w.cvW.levelParams.length)
                (w.cvW.levelParams.map Level.param))) ∧
      (∀ lvls pins, p.2.fire = .nested lvls pins →
        ∃ (bp : BlockShape .anon) (bj : Nat),
          bp.rulePrefixAt bj = w.rP ∧ bp.majorIdxAt bj = w.mI ∧
          tyA.allLevelParamsDefined w.cvW.levelParams = true ∧
          auxMajorRead bp bj pins.length w.cvW.levelParams tyA = some (lvls, pins)) ∧
      (∃ (minor : Nat) (elim : KLevel) (rhsC_ld cbC cbW : KExpr),
        minor < nminN ∧
        Core.ExprLvEq (Core.posOf w.cvW.levelParams rC.rhs) rhsC_ld ∧
        Binding.FamilyRecon.RuleFollows (Core.posOf w.cvW.levelParams w.cvC.type)
          npN nmotN nminN minor p.2.nfields elim rhsC_ld cbC ∧
        Binding.FamilyRecon.RuleFollows (Core.posOf w.cvW.levelParams tyA)
          npN nmotN nminN minor p.2.nfields elim (Core.posOf w.cvW.levelParams p.2.rhs) cbW ∧
        Core.ExprLvEq (cbC.renameConsts (twinRenameOf ws)) cbW))
      (w.rulesW.zip w.rulesW') w.rulesC

/-- Assembles ALL 20 fields of `OrdinaryTwinSlotObsPerm` from `ScopedTwinSlotBridge`, discharging
`ann`, `letFreeTy`, `typeWrap`, and `rulesTwin` unconditionally via `Decl.annot_of_annotates`,
`Decl.annotates_letFree`, `typeWrap_of_wrapRelLean_pos_ogc`,
`twinRuleMatch_with_join_of_ruleFollows_ogc`, and `OrdinaryTwinStep.twinRuleJ_of_scopedMajor`. -/
theorem ordinaryTwinSlotObsPerm_of_bridge_ogc {cS : ScopedCtx} {calls : List (Call F)}
    {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F} {t : RoleTable} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant}
    {ws : List (TwinRecPart .anon)} {j : Nat} {w : TwinRecPart .anon}
    {slotAddr : ByteAddr} {rnl : Nat} {tyA : KExpr}
    (hef : Core.CoreEnvFacts cS.toCtx)
    (hlf : Core.ScopedLoadFacts cS)
    (hgood : Core.CoreGood cS calls)
    (hB : ScopedTwinSlotBridge cS calls rc block recBlock originals flat own family count np bnl off
      hStart hEnd t E₀ A c ws j w slotAddr rnl tyA)
    (hmajBind : ∃ (npN nmotN nminN niN : Nat) (tyM expectedM auxM argsM levelsM : SV)
        (hM hM' : Heap F),
      ScopedMajorFacts calls tyM (.field (npN : F)) (.field (nmotN : F)) (.field (nminN : F))
        (.field (niN : F)) expectedM auxM argsM levelsM hM hM' ∧
      w.rP = npN + nmotN + nminN ∧
      w.mI = npN + nmotN + nminN + niN ∧
      npN + nmotN + nminN + niN < 549755813888 ∧
      cS.tmk 0 Core.FireAux.Γ₀ 0 hM (Core.posOf w.cvW.levelParams tyA) tyM) :
    OrdinaryTwinSlotObsPerm cS calls rc block recBlock originals flat own family count np bnl off
      hStart hEnd t E₀ A c ws j w slotAddr rnl tyA := by
  have hlenPs : w.cvW.levelParams.length = rnl := by
    have := hB.lpsPerm.length_eq; simpa using this
  have hpermLen : w.cvW.levelParams.Perm (List.range w.cvW.levelParams.length) := by
    rw [hlenPs]; exact hB.lpsPerm
  have hlfA : letFree tyA = true := Decl.annotates_letFree hB.annT
  have hfvA : tyA.hasFvar = false := Decl.annotates_hasFvar_false hB.annT hB.nfv
  obtain ⟨tyG_pos, hGC_pos, hGA_pos⟩ := hB.canonTyGen
  have hlfC_pos : letFree (Core.posOf w.cvW.levelParams w.cvC.type) = true := by
    unfold Core.posOf; rw [letFree_instantiateLevelParams_ogc]; exact hB.canonLetFree
  have hlfA_pos : letFree (Core.posOf w.cvW.levelParams tyA) = true := by
    unfold Core.posOf; rw [letFree_instantiateLevelParams_ogc]; exact hlfA
  have hsymPos : SymWrapT cS.env.find?
      (Core.posOf w.cvW.levelParams w.cvC.type) (Core.posOf w.cvW.levelParams tyA) :=
    wrapRelLean_to_symWrapT_ogc hGC_pos hGA_pos hlfC_pos hlfA_pos
  obtain ⟨tyG, hWrapC, hWrapA, hSymTy⟩ :=
    typeWrap_of_wrapRelLean_pos_ogc hpermLen hGC_pos hGA_pos hB.canonHasFvar hfvA
      hB.canonLetFree hlfA
  obtain ⟨npN, nmotN, nminN, niN, tyM, expectedM, auxM, argsM, levelsM, hM, hM',
    hmaj, hrPEq, hmIEq, hbound, hrepPos⟩ := hmajBind
  have hrulesB := hB.rulesBridge npN nmotN nminN niN tyM expectedM auxM argsM levelsM hM hM'
    hmaj hrPEq hmIEq hbound hrepPos
  have hrulesTwin : Forall₂ (fun (p : RecRule .anon × RecRule .anon) rC =>
      TwinRuleJ rulesJ cS.env ⟨twinProv ws ++ cS.env.consts⟩ (twinRenameOf ws)
        w.cvW.name w.cvC.levelParams { w.cvW with type := tyA } w.mI w.rP p.1 p.2 rC)
      (w.rulesW.zip w.rulesW') w.rulesC := by
    refine hrulesB.imp fun p rC h => ?_
    obtain ⟨hctorW, hnfW, hlbW, hnfvW, hannW, hlpsW, hresW, hctorC, hnfC, hcpC, hfireC,
      hkC, hpbC, heta, hfvC_r, hlfC_r, hplain, hnested,
      minor, elim, rhsC_ld, cbC, cbW, hminLt, hrhsCLv, hRFC, hRFW, hcbLv⟩ := h
    have hlfW_r : letFree p.2.rhs = true := Decl.annotates_letFree hannW
    have hfvW_r : p.2.rhs.hasFvar = false := Decl.annotates_hasFvar_false hannW hnfvW
    obtain ⟨rhsG, hGRC, hGRW, hMatch⟩ :=
      twinRuleMatch_with_join_of_ruleFollows_ogc hpermLen hsymPos hB.tyCFix hB.tyWFix rfl
        hrhsCLv rfl hfvC_r hfvW_r hlfC_r hlfW_r hminLt hRFC hRFW hcbLv
    exact twinRuleJ_of_scopedMajor hef hlf hgood hbound hrPEq hmIEq hrepPos hmaj
      hctorW hnfW hlbW hnfvW (Decl.annot_of_annotates hannW hnfvW hlbW 0) hlpsW hresW hlfW_r
      hctorC hnfC hcpC hfireC hkC hpbC heta
      (fun hp => by
        obtain ⟨haux, hcp, htmEx, expLvls, hlvls, hct⟩ := hplain hp
        exact ⟨haux, hcp, hpermLen, htmEx, expLvls, hlvls, hct⟩)
      (fun lvls pins hn => by
        obtain ⟨bp, bj, hrP', hmI', htyDef, hread⟩ := hnested lvls pins hn
        exact ⟨bp, bj, hrP', hmI', hB.resA, htyDef, hread⟩)
      ⟨rhsG, hGRC, hGRW, Or.inr (Or.inr hMatch)⟩
  exact
    { modelNone := hB.modelNone
      cvW'Eq := hB.cvW'Eq
      keyFromConst := hB.keyFromConst
      rnlLt := hB.rnlLt
      lpsPerm := hB.lpsPerm
      unres := hB.unres
      nproj := hB.nproj
      lb := hB.lb
      nfv := hB.nfv
      ann := Decl.annot_of_annotates hB.annT hB.nfv hB.lb 0
      resA := hB.resA
      slotFacts := hB.slotFacts
      slotRep := hB.slotRep
      letFreeTy := hlfA
      canonFind := hB.canonFind
      lpsCanon := hB.lpsCanon
      majorAgree := hB.majorAgree
      typeWrap := ⟨tyG, hWrapC, hWrapA, Or.inr (Or.inr hSymTy)⟩
      rulesLen := hB.rulesLen
      rulesTwin := hrulesTwin }

/-- **Unconditional `UniformTwinStep`** from `Decl.UniformPrefixInv`, `Core.CoreGood`, and
`ScopedTwinSlotBridge`: builds `cS := Core.Ctx.stored ⟨E₀, env, t, lim⟩` via
`UniformPrefixInv.scopedCoreFacts`, discharges all 20 fields of `OrdinaryTwinSlotObsPerm` via
`ordinaryTwinSlotObsPerm_of_bridge_ogc`, and runs `OrdinaryGraphs.ordinaryTwinStep_of_perm`
(ZERO channel-7, ZERO `.model` companions). -/
theorem ordinaryTwinStep_uncond
    {calls : List (Call F)} {t : RoleTable} {lim : Option Nat}
    {envT : Env .anon} {E₀ : Ixon.Env}
    {A : _root_.Address} {c : Ixon.Constant} {rb : _root_.Address} {crb : Ixon.Constant}
    (hnoCol : ¬ View.HashedCollision { env := E₀ } [] calls)
    (hbd : Bounded calls)
    (hpref : ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      Decl.UniformPrefixInv.{u} E₀ t lim env)
    (hslots : ∀ env : Env .anon,
      (∀ ci ∈ envT.consts, ci ∈ env.consts) → UniformEnvInv.{u} t env →
      (∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x) →
      (∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true) →
      (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
      let cS := Core.Ctx.stored ⟨E₀, env, t, lim⟩
      ∃ (rc block recBlock originals flat own family count np bnl off : SV)
        (hStart hEnd : Heap F) (ws : List (TwinRecPart .anon)),
        Core.RCRep cS.t cS.lim hStart rc ∧
        ws ≠ [] ∧
        ((twinRecs ws).map (·.name)).Nodup ∧
        (∀ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w →
          ∃ (slotAddr : ByteAddr) (rnl : Nat) (tyA : KExpr),
            ScopedTwinSlotBridge cS calls rc block recBlock originals flat own family count np bnl off
              hStart hEnd t E₀ A c ws j w slotAddr rnl tyA ∧
            ∃ (npN nmotN nminN niN : Nat) (tyM expectedM auxM argsM levelsM : SV)
              (hM hM' : Heap F),
              ScopedMajorFacts calls tyM (.field (npN : F)) (.field (nmotN : F)) (.field (nminN : F))
                (.field (niN : F)) expectedM auxM argsM levelsM hM hM' ∧
              w.rP = npN + nmotN + nminN ∧
              w.mI = npN + nmotN + nminN + niN ∧
              npN + nmotN + nminN + niN < 549755813888 ∧
              cS.tmk 0 Core.FireAux.Γ₀ 0 hM (Core.posOf w.cvW.levelParams tyA) tyM) ∧
        (∀ x, ConstAddrOf A c x →
          ∃ (j : Nat) (w : TwinRecPart .anon), ws[j]? = some w ∧ w.cvW.name = keyOf t x)) :
    UniformTwinStep.{u} t envT E₀ A c rb crb := by
  refine ordinaryTwinStep_of_perm (calls := calls) fun env hext hinv hrefs hrbStored hfresh => ?_
  let cS := Core.Ctx.stored ⟨E₀, env, t, lim⟩
  have hsc : Core.ScopedCoreFacts cS := (hpref env hext hinv).scopedCoreFacts
  have hgood : Core.CoreGood cS calls := ⟨hnoCol, hbd, fun _ _ => trivial⟩
  obtain ⟨rc, block, recBlock, originals, flat, own, family, count, np, bnl, off,
    hStart, hEnd, ws, hrc, hne, hnd, hslotBs, hcover⟩ :=
    hslots env hext hinv hrefs hrbStored hfresh
  refine ⟨cS, rc, block, recBlock, originals, flat, own, family, count, np, bnl, off,
    hStart, hEnd, ws, rfl, hrc, hsc.1, hsc.2, hgood, hne, hnd, ?_, hcover⟩
  intro j w hj
  obtain ⟨slotAddr, rnl, tyA, hB, hmajBind⟩ := hslotBs j w hj
  exact ⟨slotAddr, rnl, tyA,
    ordinaryTwinSlotObsPerm_of_bridge_ogc hsc.1 hsc.2 hgood hB hmajBind⟩

/-- **Unconditional `ordinaryTwinStored`** (`UniformUnitStep` when `fam B = none`) directly from
`OrdinaryFacts.storedFams` via `OrdinaryGraphs.ordinaryTwinStored_of_storedFams`. -/
theorem ordinaryTwinStored_uncond
    {t : RoleTable} {G : Nat → Prop} {R E₀ : Ixon.Env} {envT : Env .anon}
    {A B : _root_.Address} {c cb : Ixon.Constant}
    (hF : OrdinaryFacts.{u} t G R envT)
    (hRB : recordOf R B = some cb)
    (hroute : Route.blockRoute R B = some true)
    (hBstored : ∀ x, ConstAddrOf B cb x → StoredAt t envT x)
    (htwin : ∀ famOf rb crb, StoredOrdinaryFamilies t R envT famOf →
      famOf B = some rb → recordOf R rb = some crb →
      UniformTwinStep.{u} t envT E₀ A c rb crb) :
    UniformUnitStep.{u} t envT E₀ A c := by
  obtain ⟨famOf, hsf⟩ := hF.storedFams
  exact ordinaryTwinStored_of_storedFams hsf hRB hroute hBstored
    (fun rb crb hfb hcrb => htwin famOf rb crb hsf hfb hcrb)

end TwinSection4

/-! ## Axiom Audits (`[propext, Classical.choice, Quot.sound]`) -/

#guard_kernel_axioms IxVM_A.Ordinary.ordinary_famInj_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_famFresh_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFamGraph_of_walkTop_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryPayloadFacts_of_run [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupStore'_opsOwn_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupStore'_unitsLast_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.closureStoreOf_usedClosed_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupStore'_levelsParams_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupStore'_famModeled_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupRankEdge_acyclic_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupBridgeFacts_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupGraph_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.wrapRelLean_to_symWrapT_ogc [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.typeWrap_of_wrapRelLean_pos_ogc [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ruleFollows_of_compareRuleCert_ogc [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.twinRuleMatch_with_join_of_ruleFollows_ogc [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryTwinSlotObsPerm_of_bridge_ogc [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryTwinStep_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryTwinStored_uncond [propext, Classical.choice, Quot.sound]

end IxVM_A.Ordinary
