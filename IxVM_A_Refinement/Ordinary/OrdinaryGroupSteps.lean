import IxVM_A_Refinement.Ordinary.OrdinaryComposed
import IxVM_A_Refinement.Ordinary.OrdinaryBindingDischarge
import IxVM_A_Refinement.Ordinary.OrdinaryTypingDischarge
import IxVM_A_Refinement.RoleVal.AxiomRefsLim
import IxVM_A_Refinement.RoleVal.AxiomRecordLim
import IxVM_A_Refinement.RoleVal.GroupWalkOrder
import IxVM_A_Refinement.RoleVal.OpOrderScan
import IxVM_A_Refinement.RoleVal.StandingInForce
import IxVM_A_Refinement.Claim.TopProj
import IxVM_A_Refinement.Binding.StoreLevelsDef
import IxVM_A_Refinement.Binding.StoreLevelsBasis
import IxVM_A_Refinement.Binding.FamilyReconStore
import IxVM_A_Refinement.Binding.FamilyFlatLocal
import IxVM_A_Refinement.FamilyGraph.ProducersCallTree

/-! # Model-free binding group steps (`OrdinaryGroupStep`) over `UniformEnvInv`

Discharges hypothesis 4 (`OrdinaryGroupStep`) of `OrdinaryComposed.ordinary_circuitComposed` over
a refined binding-run predicate `OrdinaryBindingRun'` that carries the incremental per-group store
sequence `ordinaryGroupStore'` (growing from `basisStore` at `g = 6` to `Rs 80 ⊆ E₀` via group
`g`'s closure records and optional role unit at each `6 ≤ g < 80`):

1. **Incremental per-group store sequence & refined `OrdinaryBindingRun'` (hypotheses 1–3)**:
   defines `ordinaryPay` (ordinary-locator payload `ordinaryFamOf calls bAddr t g B = some rb`,
   zero advice records and zero container-recursor witnesses), `ordinaryGroupStore'`, and
   `OrdinaryBindingRun'`; proves `basisRows_of_ordinaryRun` and reuses `OrdinaryBindingDischarge`
   to discharge `ordinaryBindingClaimExport'`, `ordinaryGroupClosures'`, and `ordinaryBasisGroups'`
   unconditionally.
2. **Group closure fold (`ordinary_group_closure_fold`)**:
   folds over each group `6 ≤ g < 80`'s new non-role-unit records in `closureStoreOf t g (Rs g) (Rs (g + 1))`
   via `OrdinaryUnitFold`, preserving `UniformEnvInv`, `ReadingOf` provenance, `ReadingOf.stored`,
   and `OrdinaryFacts.whole` (`BlockStored`) using the exact same `UniformUnitStep`,
   `UniformFamilyStep`, and `UniformTwinStep` interfaces as `OrdinaryTypingSteps`.
3. **Role-unit step (`ordinary_group_role_step`) & store raise to `g + 1`**:
   handles all three group shapes after the closure fold — no new role unit (unconditional store
   congruence), operation role unit (definition install via `DeclRunJ` / `uniformEnvInv_of_plainStep`),
   and standard axiom role unit (fresh axiom install via `DeclRunJ` / `uniformEnvInv_of_plainStep`
   or already-stored role) — preserving `OrdinaryBnd.{u} t (· < g + 1) (Rs (g + 1)) env'`.
4. **Top-level assembly (`ordinaryGroupStep_of_unitSteps` & `ordinary_circuitComposed_of_steps`)**:
   discharges `OrdinaryGroupStep.{u} OrdinaryBindingRun' calls` and specializes
   `OrdinaryComposed.ordinary_circuitComposed` directly so only the shared step obligations remain.
-/

universe u

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open IxVM.Refinement.TableInhabit (basisEnv basisRoleOrder)
open IxVM.Refinement.StoreInhabit (basisStore basisRows)
open Ix.Kernel Ix.Kernel.Semantics Ix.Kernel.Model

/-! ## Section 1: Incremental per-group store sequence, `OrdinaryBindingRun'`, and hypotheses 1–3 -/

/-- The fifteen operation roles (matching `IxVM.Refinement.RoleOps.opRoles`). -/
def ordinaryOpRoles : List Ix.Kernel.Role :=
  [.natPred, .natAdd, .natSub, .natMul, .natPow, .natBeq, .natBle, .natDiv, .natMod, .natGcd,
    .natLand, .natLor, .natXor, .natShiftLeft, .natShiftRight]

/-- `R` holds no more than `R'`, with the same entries. -/
def GroupStoreLe (R R' : Ixon.Env) : Prop :=
  (∀ a lc, R.consts.get? a = some lc → R'.consts.get? a = some lc) ∧
  ∀ a b, R.blobs.get? a = some b → R'.blobs.get? a = some b

/-- `R'` is `R₁` plus the single record at `a`, with identical blobs. -/
def GroupAddsAt (R₁ R' : Ixon.Env) (a : _root_.Address) : Prop :=
  (∀ x lc, R₁.consts.get? x = some lc → R'.consts.get? x = some lc) ∧
  (∀ x lc, R'.consts.get? x = some lc → R₁.consts.get? x = some lc ∨ x = a) ∧
  ∀ x b, R'.blobs.get? x = some b ↔ R₁.blobs.get? x = some b

/-- A record present in `R'` and absent in `R`. -/
def GroupNew (R R' : Ixon.Env) (a : _root_.Address) : Prop :=
  (recordOf R' a).isSome = true ∧ recordOf R a = none

/-- The record bound to an operation or standard axiom of group `g`. -/
def GroupRoleUnitAt (t : Ix.Kernel.RoleTable) (g : Nat) (a : _root_.Address) : Prop :=
  ∃ r ∈ roleGroup g, t.addressOf? r = some a ∧ (r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms)

/-- Ordinary-locator binding payload: at group `g`, block `B` selects only its authenticated
ordinary recursor block `rb`, with zero advice records and zero container-recursor witnesses. -/
def ordinaryPay (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (g : Nat) (B a : _root_.Address) : Prop :=
  ordinaryFamOf calls bAddr t g B = some a

/-- A role-bound address already stored before group `g`: a covered walked role
(`Claim.CoveredAt`), a walked anchor, standard axiom or quotient role in force at
`RoleVal.groupValLimit g`, or an operation of an earlier group (`groupOf r < g`). -/
def OrdinaryAlreadyStoredRole (t : Ix.Kernel.RoleTable) (g : Nat) (x : _root_.Address) : Prop :=
  Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x ∨
  (∃ r : Ix.Kernel.Role, t.addressOf? r = some x ∧
    Ix.SpecDigest.groupOf r < RoleVal.groupValLimit g ∧
    (RoleVal.anchorWalked r = true ∨ r ∈ standardAxioms ∨ RoleVal.isQuotRole r = true)) ∨
  (∃ r : Ix.Kernel.Role, t.addressOf? r = some x ∧
    RoleVal.roleSpecKindNat r = 2 ∧ Ix.SpecDigest.groupOf r < g)

theorem OrdinaryAlreadyStoredRole.of_covered {t : Ix.Kernel.RoleTable} {g : Nat}
    {x : _root_.Address} (h : Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x) :
    OrdinaryAlreadyStoredRole t g x :=
  Or.inl h

theorem OrdinaryAlreadyStoredRole.not_covered {t : Ix.Kernel.RoleTable} {g : Nat}
    {x : _root_.Address} (h : ¬ OrdinaryAlreadyStoredRole t g x) :
    ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x :=
  fun hc => h (Or.inl hc)

/-- Addresses reached by group `g`'s walk over `E₀` (matching `Binding.GroupReach`). -/
inductive OrdinaryGroupReach (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (g : Nat) :
    _root_.Address → Prop where
  | root {r : Ix.Kernel.Role} {a : _root_.Address} : r ∈ roleGroup g →
      (RoleVal.roleWalksBound r = true ∨ RoleVal.anchorWalked r = true) →
      t.addressOf? r = some a → OrdinaryGroupReach t E₀ g a
  | axiomRef {r : Ix.Kernel.Role} {a x : _root_.Address} : r ∈ roleGroup g →
      r ∈ standardAxioms → t.addressOf? r = some a → UsedRef E₀ a x →
      ¬ OrdinaryAlreadyStoredRole t g x → OrdinaryGroupReach t E₀ g x
  | ref {a x : _root_.Address} : OrdinaryGroupReach t E₀ g a → UsedRef E₀ a x →
      ¬ OrdinaryAlreadyStoredRole t g x → OrdinaryGroupReach t E₀ g x
  | owner {a : _root_.Address} {c : Ixon.Constant} : OrdinaryGroupReach t E₀ g a →
      recordOf E₀ a = some c → IsProj c →
      OrdinaryGroupReach t E₀ g (Ix.Cert.ownerOf a c)
  | evidenceRef {r : Ix.Kernel.Role} {arr : Array (Ix.Kernel.Evidence _root_.Address)}
      {thm x : _root_.Address} : r ∈ roleGroup g → (r, arr) ∈ t.evidence.toList →
      Ix.Kernel.Evidence.proof thm ∈ arr.toList → UsedRef E₀ thm x → t.addressOf? r ≠ some x →
      ¬ OrdinaryAlreadyStoredRole t g x → OrdinaryGroupReach t E₀ g x
  | eqnsProof {r : Ix.Kernel.Role} {arr : Array (Ix.Kernel.Evidence _root_.Address)}
      {thm : _root_.Address} : r ∈ roleGroup g → RoleVal.roleSpecKindNat r = 5 →
      (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
      OrdinaryGroupReach t E₀ g thm
  | eqnsAnchor {r ar : Ix.Kernel.Role} {a : _root_.Address} : r ∈ roleGroup g →
      RoleVal.roleSpecKindNat r = 5 → ar ∈ RoleVal.eqnsAnchorsOf r →
      t.addressOf? ar = some a → OrdinaryGroupReach t E₀ g a

/-- Family-check payload relation at group `g`. -/
abbrev OrdinaryPayloadRel : Type := Nat → _root_.Address → _root_.Address → Prop

/-- Addresses reached through the group's family-check payload `Pay` (matching `Binding.PayReach`). -/
inductive OrdinaryPayReach (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (Pay : OrdinaryPayloadRel)
    (g : Nat) : _root_.Address → Prop where
  | payload {B a : _root_.Address} : OrdinaryGroupReach t E₀ g B → Pay g B a →
      OrdinaryPayReach t E₀ Pay g a
  | payloadOf {B a : _root_.Address} : OrdinaryPayReach t E₀ Pay g B → Pay g B a →
      OrdinaryPayReach t E₀ Pay g a
  | ref {a x : _root_.Address} : OrdinaryPayReach t E₀ Pay g a → UsedRef E₀ a x →
      ¬ OrdinaryAlreadyStoredRole t g x → OrdinaryPayReach t E₀ Pay g x
  | owner {a : _root_.Address} {c : Ixon.Constant} : OrdinaryPayReach t E₀ Pay g a →
      recordOf E₀ a = some c → IsProj c →
      OrdinaryPayReach t E₀ Pay g (Ix.Cert.ownerOf a c)

/-- Addresses added by group `g`'s walk: reached addresses, constant addresses of reached blocks,
and standard-axiom addresses of group `g`. -/
def OrdinaryWalkAdds (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (g : Nat)
    (a : _root_.Address) : Prop :=
  OrdinaryGroupReach t E₀ g a ∨
  (∃ B c, OrdinaryGroupReach t E₀ g B ∧ recordOf E₀ B = some c ∧ IsBlock c ∧
    ConstAddrOf B c a) ∨
  ∃ r ∈ roleGroup g, r ∈ standardAxioms ∧ t.addressOf? r = some a

/-- Addresses added by group `g`'s payload `Pay`. -/
def OrdinaryPayAdds (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (Pay : OrdinaryPayloadRel)
    (g : Nat) (a : _root_.Address) : Prop :=
  OrdinaryPayReach t E₀ Pay g a ∨
  ∃ B c, OrdinaryPayReach t E₀ Pay g B ∧ recordOf E₀ B = some c ∧ IsBlock c ∧
    ConstAddrOf B c a

/-- Addresses added by group `g`: what its walk adds or what its ordinary-locator payload adds. -/
def OrdinaryGroupAdds (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (g : Nat) (a : _root_.Address) : Prop :=
  OrdinaryWalkAdds t E₀ g a ∨ OrdinaryPayAdds t E₀ (ordinaryPay calls bAddr t) g a

/-- Addresses held in the incremental store before group `g`. -/
def OrdinaryStoredBelow (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (g : Nat) (a : _root_.Address) : Prop :=
  (basisStore.consts.get? a).isSome = true ∨
  ∃ k, 6 ≤ k ∧ k < g ∧ OrdinaryGroupAdds calls bAddr t E₀ k a

/-- Incremental per-group store sequence for `OrdinaryBindingRun'`: `basisStore` for groups
`0..6`, and the run's records at `OrdinaryStoredBelow` (with all blobs of `E₀`) for groups
`7..80`. -/
noncomputable def ordinaryGroupStore' (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (g : Nat) : Ixon.Env :=
  if g ≤ 6 then basisStore
  else ordinaryRecordsAt E₀ (OrdinaryStoredBelow calls bAddr t E₀ g)

/-- The run's store `E₀` holds every committed basis row as `basisStore` does. -/
def OrdinaryBasisRowsLoaded (E₀ : Ixon.Env) : Prop :=
  ∀ a lc, basisStore.consts.get? a = some lc → E₀.consts.get? a = some lc

/-- Refined binding-run predicate carrying the incremental per-group store sequence
`ordinaryGroupStore'` (`Rs g`), `OrdinaryBasisRowsLoaded E₀`, and `CallObservedIn calls`. -/
structure OrdinaryBindingRun' (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (Rs : Nat → Ixon.Env) : Prop where
  bounded : Bounded calls
  callObs : CallObservedIn calls
  famModeled : Typing.FamCallsModeled calls
  admitted : ∃ tb : ByteArray, Hashed calls tb ∧
    Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨bAddr, tb⟩ = .ok t ∧
    E₀ = Claim.runEnv ⟨bAddr, tb⟩ (t := t) calls
  allBound : AllBound t
  preludePinned : PreludePinned t
  collisionFree : OrdinaryCollisionFree calls E₀
  basisLoaded : OrdinaryBasisRowsLoaded E₀
  validated : ∀ g, g < 80 → ∀ r ∈ RoleVal.groupRoles g, RoleVal.ValidateRoleIn calls bAddr t g r
  rsDef : ∀ g, Rs g = ordinaryGroupStore' calls bAddr t E₀ g
  closures : ∀ g, 6 ≤ g → g < 80 → ∃ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs
  gates : ∀ g, 6 ≤ g → g < 80 → ∀ B rb,
    ordinaryFamOf calls bAddr t g B = some rb → OrdinaryGateAt calls t E₀ B rb

/-! ### Proving `OrdinaryBasisRowsLoaded E₀` and store properties for `ordinaryGroupStore'` -/

private def projBlockOf? (c : Ixon.Constant) : Option _root_.Address :=
  match c.info with
  | .dPrj p => some p.block
  | .iPrj p => some p.block
  | .cPrj p => some p.block
  | .rPrj p => some p.block
  | _ => none

private theorem bound_loaded_of_get_ci {t : Ix.Kernel.RoleTable} {bAddr : _root_.Address}
    {ro : Ix.Kernel.Role} {x_tbl v1 p39 : SourceValue F} {h m2 m32 : Heap F}
    {cs12 cs45 calls : List (Call F)}
    (htbl : Claim.TableFullRep t bAddr h x_tbl)
    (ev14 : ObsFn Core.W "KernelRoles::role_bound_addr" [x_tbl, .field (Core.roleNum ro)] h v1 m2 cs12)
    (ev47 : ObsFn Core.W "Ingress::get_ci" [v1] m2 p39 m32 cs45)
    (hsub : ∀ cl ∈ cs45, cl ∈ calls) :
    ∃ (a : _root_.Address) (rawBytes : ByteArray) (c : Ixon.Constant),
      t.addressOf? ro = some a ∧ rawBytes.size < 4294967296 ∧ Hashed calls rawBytes ∧
      _root_.Address.blake3Pure rawBytes = a ∧ Ixon.deConstantExact rawBytes = .ok c ∧
      ∀ blk, projBlockOf? c = some blk → ∃ cb ms, Claim.BlockLoad calls blk cb ms := by
  obtain ⟨-, a, ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htbl.toTableRep ev14
  obtain ⟨ab, hab, rfl⟩ := ha_m2
  obtain ⟨rawBytes, c, hsz, hh, hblk, hx, -, hd⟩ := Claim.get_ci_head hab ev47
  refine ⟨_, rawBytes, c, had, hsz, Core.hashed_mono hsub hh, hblk, hx, fun blk hp => ?_⟩
  unfold projBlockOf? at hp
  cases hi : c.info with
  | dPrj p =>
    rw [hi] at hp; cases hp
    obtain ⟨cb, ms, _, hbl, -⟩ := hd.dPrj p.idx p.block hi
    exact ⟨cb, ms, hbl.mono hsub⟩
  | iPrj p =>
    rw [hi] at hp; cases hp
    obtain ⟨cb, ms, _, hbl, -⟩ := hd.iPrj p.idx p.block hi
    exact ⟨cb, ms, hbl.mono hsub⟩
  | cPrj p =>
    rw [hi] at hp; cases hp
    obtain ⟨cb, ms, _, hbl, -⟩ := hd.cPrj p.idx p.cidx p.block hi
    exact ⟨cb, ms, hbl.mono hsub⟩
  | rPrj p =>
    rw [hi] at hp; cases hp
    obtain ⟨cb, ms, _, hbl, -⟩ := hd.rPrj p.idx p.block hi
    exact ⟨cb, ms, hbl.mono hsub⟩
  | defn _ | axio _ | quot _ | recr _ | muts _ => rw [hi] at hp; cases hp

private theorem validateRoleIn_bound_loaded {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {g : Nat} {ro : Ix.Kernel.Role}
    (hv : RoleVal.ValidateRoleIn calls bAddr t g ro) :
    ∃ (a : _root_.Address) (rawBytes : ByteArray) (c : Ixon.Constant),
      t.addressOf? ro = some a ∧ rawBytes.size < 4294967296 ∧ Hashed calls rawBytes ∧
      _root_.Address.blake3Pure rawBytes = a ∧ Ixon.deConstantExact rawBytes = .ok c ∧
      ∀ blk, projBlockOf? c = some blk → ∃ cb ms, Claim.BlockLoad calls blk cb ms := by
  obtain ⟨_, _, _, _, _, _, _, htbl, ev, hsub⟩ := hv
  match Obs.«KernelRoles::validate_role».obs ev with
  | .n0 (ev14 := ev14) (ev47 := ev47) (hc183 := hc) ..
  | .n1 (ev14 := ev14) (ev47 := ev47) (hc227 := hc) ..
  | .n2 (ev14 := ev14) (ev47 := ev47) (hc279 := hc) ..
  | .n3 (ev14 := ev14) (ev47 := ev47) (hc323 := hc) ..
  | .n4 (ev14 := ev14) (ev47 := ev47) (hc367 := hc) ..
  | .n5 (ev14 := ev14) (ev47 := ev47) (hc419 := hc) ..
  | .n6 (ev14 := ev14) (ev47 := ev47) (hc_bckspavr := hc) .. =>
    exact bound_loaded_of_get_ci htbl ev14 ev47 (fun cl hm => hsub cl (by rw [hc]; simp [hm]))

set_option maxRecDepth 100000 in
private theorem basisRows_bound_or_block :
    basisRows.all (fun e =>
      basisRoleOrder.any (fun r => RoleVal.committedDefaultRoleTable.addressOf? r == some e.1) ||
      basisRoleOrder.any (fun r => basisRows.any (fun e' =>
        RoleVal.committedDefaultRoleTable.addressOf? r == some e'.1 &&
          projBlockOf? e'.2 == some e.1))) = true := by
  decide +kernel

private theorem basisRows_prelude : ∀ r ∈ basisRoleOrder, r ∈ IxVM.Consistency.preludeRoles := by
  decide

private theorem addressOf_basis_g {t : Ix.Kernel.RoleTable} (hpre : PreludePinned t)
    {r : Ix.Kernel.Role} (hr : r ∈ basisRoleOrder) :
    t.addressOf? r = RoleVal.committedDefaultRoleTable.addressOf? r := by
  obtain ⟨b₀, t₀, hdef, hadm, hpin⟩ := hpre
  have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
    RoleVal.admitBinding_committedDefault hdef hadm
  rw [hpin r (basisRows_prelude r hr), ht₀]

private theorem deConstant_of_exact_g {bytes : ByteArray} {c : Ixon.Constant}
    (h : Ixon.deConstantExact bytes = .ok c) : Ixon.deConstant bytes = .ok c := by
  unfold Ixon.deConstantExact Ixon.runGetExact at h
  unfold Ixon.deConstant Ixon.runGet
  cases hr : Ixon.getConstant.run { idx := 0, bytes } with
  | error e s => rw [hr] at h; cases h
  | ok a s =>
    rw [hr] at h
    by_cases hidx : s.idx = bytes.size
    · simp only [hidx, ↓reduceIte] at h; exact h
    · simp only [hidx, ↓reduceIte] at h; cases h

private theorem buildAllConsts_get?_mkLazy_g (calls : List (Call F)) {a : _root_.Address}
    {lc : Ixon.LazyConstant} (h : (Claim.buildAllConsts calls).get? a = some lc) :
    ∃ (bytes : ByteArray) (c : Ixon.Constant), lc = Claim.mkLazy bytes c ∧
      Hashed calls bytes ∧ _root_.Address.blake3Pure bytes = a ∧ Claim.IsCanonicalConst bytes c := by
  induction calls with
  | nil =>
    simp only [Claim.buildAllConsts, Std.HashMap.get?_eq_getElem?,
      Std.HashMap.getElem?_empty] at h
    cases h
  | cons cl cls ih =>
    simp only [Claim.buildAllConsts] at h
    split at h
    · rename_i hex
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i heq
        injection h with hlc
        subst hlc
        obtain ⟨hch, hcan⟩ := Classical.choose_spec (Classical.choose_spec hex)
        exact ⟨_, _, rfl, ⟨cl, List.mem_cons_self, hch⟩, beq_iff_eq.mp heq, hcan⟩
      · rw [← Std.HashMap.get?_eq_getElem?] at h
        obtain ⟨bytes, c, hlc, hh, ha, hcan⟩ := ih h
        exact ⟨bytes, c, hlc, Core.hashed_mono (fun _ hm => List.mem_cons_of_mem _ hm) hh, ha, hcan⟩
    · obtain ⟨bytes, c, hlc, hh, ha, hcan⟩ := ih h
      exact ⟨bytes, c, hlc, Core.hashed_mono (fun _ hm => List.mem_cons_of_mem _ hm) hh, ha, hcan⟩

private theorem basisRows_of_ordinaryRun {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {b : Ix.Kernel.Admission.Binding}
    (hC : OrdinaryCollisionFree calls (Claim.runEnv b (t := t) calls))
    (hpin : PreludePinned t)
    (hval : ∀ g, g < 80 → ∀ r ∈ RoleVal.groupRoles g, RoleVal.ValidateRoleIn calls bAddr t g r) :
    OrdinaryBasisRowsLoaded (Claim.runEnv b (t := t) calls) := by
  have hrow_eq : ∀ {a : _root_.Address} {c : Ixon.Constant}, (a, c) ∈ basisRows →
      ∀ {bytes : ByteArray} {c' : Ixon.Constant}, Hashed calls bytes →
      _root_.Address.blake3Pure bytes = a → Ixon.deConstantExact bytes = .ok c' →
      bytes = Ixon.serConstant c ∧ c' = c := by
    intro a c hrow bytes c' hh hbl hx
    obtain ⟨hcr, hdec⟩ :=
      ClosedFacts.committedPrelude_rows (a, c) (StoreInhabit.basisRows_sub (a, c) hrow)
    have hb : bytes = Ixon.serConstant c := hC.committed (a, Ixon.serConstant c) hcr bytes hh hbl
    refine ⟨hb, ?_⟩
    rw [hb, hdec] at hx
    exact (Except.ok.inj hx).symm
  have hloaded : ∀ a c, (a, c) ∈ basisRows →
      ∃ (bytes : ByteArray) (c' : Ixon.Constant), Hashed calls bytes ∧
        _root_.Address.blake3Pure bytes = a ∧ Claim.IsCanonicalConst bytes c' := by
    intro a c hrow
    have hd := List.all_eq_true.mp basisRows_bound_or_block (a, c) hrow
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
    rcases hd with ⟨r, hr, hra⟩ | ⟨r, hr, e', he', hra, hpb⟩
    · have hta : t.addressOf? r = some a := (addressOf_basis_g hpin hr).trans hra
      obtain ⟨a', raw, c', had, hsz, hh, hbl, hx, -⟩ :=
        validateRoleIn_bound_loaded (hval _ (RoleVal.groupOf_lt_80 r) r (RoleVal.mem_groupRoles_groupOf r))
      have e : a' = a := Option.some.inj (had.symm.trans hta)
      subst e
      exact ⟨raw, c', hh, hbl, hsz, deConstant_of_exact_g hx, hx⟩
    · have hta : t.addressOf? r = some e'.1 := (addressOf_basis_g hpin hr).trans hra
      obtain ⟨a', raw, c', had, hsz, hh, hbl, hx, hproj⟩ :=
        validateRoleIn_bound_loaded (hval _ (RoleVal.groupOf_lt_80 r) r (RoleVal.mem_groupRoles_groupOf r))
      have e : a' = e'.1 := Option.some.inj (had.symm.trans hta)
      subst e
      obtain ⟨-, hc'⟩ := hrow_eq he' hh hbl hx
      subst hc'
      obtain ⟨cb, ms, bytesB, hszB, hhB, hblB, hxB, -⟩ := hproj a hpb
      exact ⟨bytesB, cb, hhB, hblB, hszB, deConstant_of_exact_g hxB, hxB⟩
  intro a lc hget
  obtain ⟨c, hrow, rfl⟩ := StoreInhabit.store_get?_inv hget
  obtain ⟨bytes, c', hh, hbl, hcan⟩ := hloaded a c hrow
  have hcont := Claim.buildAllConsts_contains_of_hashed calls hh hcan
  rw [hbl, Std.HashMap.contains_eq_isSome_getElem?] at hcont
  obtain ⟨lc', hlc'⟩ := Option.isSome_iff_exists.mp hcont
  rw [← Std.HashMap.get?_eq_getElem?] at hlc'
  obtain ⟨b0, c0, rfl, hh0, hbl0, -, -, hx0⟩ := buildAllConsts_get?_mkLazy_g calls hlc'
  obtain ⟨rfl, rfl⟩ := hrow_eq hrow hh0 hbl0 hx0
  exact hlc'

private theorem ordinaryRecordsAt_consts_g {E : Ixon.Env} {S : _root_.Address → Prop}
    {a : _root_.Address} {lc : Ixon.LazyConstant} :
    (ordinaryRecordsAt E S).consts.get? a = some lc ↔ S a ∧ E.consts.get? a = some lc := by
  show (E.consts.filter fun x _ => @decide (S x) (Classical.propDecidable (S x))).get? a =
    some lc ↔ _
  rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_filter', Std.HashMap.get?_eq_getElem?]
  cases hE : E.consts[a]? with
  | none => simp
  | some v =>
    by_cases hs : S a
    · simp [Option.filter, hs]
    · simp [Option.filter, hs]

private theorem ordinaryGroupStore'_six (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) :
    ordinaryGroupStore' calls bAddr t E₀ 6 = basisStore := by
  unfold ordinaryGroupStore'
  exact ite_eq_left (Nat.le_refl 6)

private theorem ordinaryGroupStore'_above {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {g : Nat} (hg : 6 < g) :
    ordinaryGroupStore' calls bAddr t E₀ g =
      ordinaryRecordsAt E₀ (OrdinaryStoredBelow calls bAddr t E₀ g) := by
  unfold ordinaryGroupStore'
  exact ite_eq_right (Nat.not_le_of_lt hg)

private theorem ordinaryGroupStore'_consts {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 ≤ g) {a : _root_.Address} {lc : Ixon.LazyConstant} :
    (ordinaryGroupStore' calls bAddr t E₀ g).consts.get? a = some lc ↔
      OrdinaryStoredBelow calls bAddr t E₀ g a ∧ E₀.consts.get? a = some lc := by
  by_cases h6 : g = 6
  · subst h6
    rw [ordinaryGroupStore'_six]
    constructor
    · intro h
      refine ⟨Or.inl (by rw [h]; rfl), hb a lc h⟩
    · rintro ⟨hs, hE⟩
      rcases hs with hs | ⟨k, hk6, hk, -⟩
      · obtain ⟨lc', hlc'⟩ := Option.isSome_iff_exists.mp hs
        have hE' := hb a lc' hlc'
        rw [hE] at hE'
        rw [hlc']
        exact hE'.symm
      · omega
  · rw [ordinaryGroupStore'_above (by omega)]
    exact ordinaryRecordsAt_consts_g

private theorem ordinaryGroupStore'_mono {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 ≤ g) :
    GroupStoreLe (ordinaryGroupStore' calls bAddr t E₀ g)
      (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) := by
  constructor
  · intro a lc h
    obtain ⟨hs, hE⟩ := (ordinaryGroupStore'_consts hb hg).mp h
    refine (ordinaryGroupStore'_consts hb (Nat.le_succ_of_le hg)).mpr ⟨?_, hE⟩
    rcases hs with h1 | ⟨k, hk6, hk, hadd⟩
    · exact Or.inl h1
    · exact Or.inr ⟨k, hk6, by omega, hadd⟩
  · intro a b h
    by_cases h6 : g = 6
    · subst h6
      rw [ordinaryGroupStore'_six] at h
      have h' : basisStore.blobs.get? a = none :=
        TableInhabit.emptyStore_blobs a
      rw [h'] at h
      cases h
    · rw [ordinaryGroupStore'_above (by omega)] at h
      rw [ordinaryGroupStore'_above (by omega)]
      exact h

private theorem ordinaryGroupStore'_loaded {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 < g) :
    GroupStoreLe (ordinaryGroupStore' calls bAddr t E₀ g) E₀ := by
  refine ⟨fun a lc h => ((ordinaryGroupStore'_consts hb (Nat.le_of_lt hg)).mp h).2, fun a b h => ?_⟩
  rw [ordinaryGroupStore'_above hg] at h
  exact h

private theorem ordinaryGroupStore'_hashed {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 < g) : EnvSelfHashed (ordinaryGroupStore' calls bAddr t E₀ g) := by
  have hle := ordinaryGroupStore'_loaded (calls := calls) (bAddr := bAddr) (t := t) hb hg
  exact ⟨fun a lc h => (hS.loaded.1 a lc (hle.1 a lc h)).2,
         fun a b h => (hS.loaded.2 a b (hle.2 a b h)).2⟩

private theorem ordinaryGroupStore'_committed {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hC : OrdinaryCollisionFree calls E₀) (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 < g) : AgreesCommitted (ordinaryGroupStore' calls bAddr t E₀ g) := by
  have hle := ordinaryGroupStore'_loaded (calls := calls) (bAddr := bAddr) (t := t) hb hg
  intro p hp lc h
  obtain ⟨hh, hbl⟩ := hC.runStore.loaded.1 p.1 lc (hle.1 p.1 lc h)
  exact hC.committed p hp lc.rawBytes hh hbl

private theorem ordinaryGroupStore'_zeroFree {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hC : OrdinaryCollisionFree calls E₀) (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 < g) :
    (ordinaryGroupStore' calls bAddr t E₀ g).consts.get? Ix.HostAdmission.Merkle.padding = none ∧
    (ordinaryGroupStore' calls bAddr t E₀ g).blobs.get? Ix.HostAdmission.Merkle.padding = none := by
  have hle := ordinaryGroupStore'_loaded (calls := calls) (bAddr := bAddr) (t := t) hb hg
  constructor
  · cases h : (ordinaryGroupStore' calls bAddr t E₀ g).consts.get? Ix.HostAdmission.Merkle.padding with
    | none => rfl
    | some lc =>
      obtain ⟨hh, hbl⟩ := hC.runStore.loaded.1 _ lc (hle.1 _ lc h)
      exact absurd hbl (hC.noPadding _ hh)
  · cases h : (ordinaryGroupStore' calls bAddr t E₀ g).blobs.get? Ix.HostAdmission.Merkle.padding with
    | none => rfl
    | some b =>
      obtain ⟨hh, hbl⟩ := hC.runStore.loaded.2 _ b (hle.2 _ b h)
      exact absurd hbl (hC.noPadding _ hh)

/-- **Hypothesis 1 of `OrdinaryComposed.ordinary_circuitComposed`** for `OrdinaryBindingRun'`:
reuses `ordinaryBindingClaimExport` and equips the run with the incremental store sequence
`ordinaryGroupStore'` and `OrdinaryBasisRowsLoaded E₀`. -/
theorem ordinaryBindingClaimExport' :
    SourceSoundBounded (OrdinaryBindingExport OrdinaryBindingRun') := by
  intro d value heap calls ev hb bytes spec a hde hdig V
  rcases ordinaryBindingClaimExport d value heap calls ev hb bytes spec a hde hdig V with
    hcol | ⟨tb, t, htb, hadmt, hall, E₀, _, hload, _, _, hrun⟩
  · exact Or.inl hcol
  · obtain ⟨tb', _, _, hE0⟩ := hrun.admitted
    have hbasis : OrdinaryBasisRowsLoaded E₀ := by
      rw [hE0]
      exact basisRows_of_ordinaryRun (b := ⟨a, tb'⟩) (t := t) (bAddr := a)
        (hE0 ▸ hrun.collisionFree) hrun.preludePinned hrun.validated
    let Rs := ordinaryGroupStore' calls a t E₀
    have hle80 : GroupStoreLe (Rs 80) E₀ := ordinaryGroupStore'_loaded hbasis (by omega)
    refine Or.inr ⟨tb, t, htb, hadmt, hall, E₀, Rs, hload, hle80.1, hle80.2, ?_⟩
    exact
      { bounded := hrun.bounded
        callObs := fun _ hcl => ev.call_observed hcl
        famModeled := Typing.FamCallsModeled.of_verifyClaim ev
        admitted := hrun.admitted
        allBound := hrun.allBound
        preludePinned := hrun.preludePinned
        collisionFree := hrun.collisionFree
        basisLoaded := hbasis
        validated := hrun.validated
        rsDef := fun _ => rfl
        closures := hrun.closures
        gates := hrun.gates }

/-- **Hypothesis 2 of `OrdinaryComposed.ordinary_circuitComposed`** for `OrdinaryBindingRun'`. -/
theorem ordinaryGroupClosures' (calls : List (Call F)) :
    OrdinaryClosureChain OrdinaryBindingRun' calls :=
  fun _ _ _ _ hrun g hg6 hg => hrun.closures g hg6 hg

/-- **Hypothesis 3 of `OrdinaryComposed.ordinary_circuitComposed`** for `OrdinaryBindingRun'`. -/
theorem ordinaryBasisGroups' (calls : List (Call F)) :
    OrdinaryBasisBase.{u} OrdinaryBindingRun' calls := by
  intro bAddr t E₀ Rs hrun hall
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have h6 : Rs 6 = basisStore := by
    rw [hrun.rsDef 6]
    exact ordinaryGroupStore'_six calls bAddr t E₀
  exact ⟨basisEnv, ordinaryBnd_basis_at ht hrun.preludePinned hall
    (fun a => by rw [h6]) (fun a => by rw [h6])⟩

/-! ## Section 1b: Group walk closure, `OrdinaryPayloadFacts`, and `ordinaryGroupStore'` clauses -/

theorem ordinaryGroupStore'_recordOf {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 ≤ g) {a : _root_.Address} {c : Ixon.Constant} :
    recordOf (ordinaryGroupStore' calls bAddr t E₀ g) a = some c ↔
      OrdinaryStoredBelow calls bAddr t E₀ g a ∧ recordOf E₀ a = some c := by
  unfold recordOf
  constructor
  · intro hr
    cases hR : (ordinaryGroupStore' calls bAddr t E₀ g).consts.get? a with
    | none => rw [hR] at hr; cases hr
    | some lc =>
      obtain ⟨hs, hE⟩ := (ordinaryGroupStore'_consts hb hg).mp hR
      rw [hR] at hr
      rw [hE]
      exact ⟨hs, hr⟩
  · rintro ⟨hs, hr⟩
    cases hE : E₀.consts.get? a with
    | none => rw [hE] at hr; cases hr
    | some lc =>
      rw [(ordinaryGroupStore'_consts hb hg).mpr ⟨hs, hE⟩]
      rw [hE] at hr
      exact hr

theorem ordinaryGroupStore'_recordOf_of_stdAxiom {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg6 : 6 ≤ g) {r : Ix.Kernel.Role} {a : _root_.Address}
    (hr : r ∈ roleGroup g) (hstd : r ∈ standardAxioms) (ha : t.addressOf? r = some a) :
    recordOf (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a = recordOf E₀ a ∧
      (ordinaryGroupStore' calls bAddr t E₀ (g + 1)).blobs = E₀.blobs := by
  have hbel : OrdinaryStoredBelow calls bAddr t E₀ (g + 1) a :=
    Or.inr ⟨g, hg6, Nat.lt_succ_self g, Or.inl (Or.inr (Or.inr ⟨r, hr, hstd, ha⟩))⟩
  refine ⟨?_, by rw [ordinaryGroupStore'_above (by omega)]; rfl⟩
  cases hE : recordOf E₀ a with
  | some c => exact (ordinaryGroupStore'_recordOf hb (by omega)).mpr ⟨hbel, hE⟩
  | none =>
    cases hR : recordOf (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a with
    | none => rfl
    | some c =>
      have hE' := ((ordinaryGroupStore'_recordOf hb (by omega)).mp hR).2
      rw [hE] at hE'; cases hE'

theorem ordinaryGroupStore'_recordOf_of_walkedRole {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg6 : 6 ≤ g) {r : Ix.Kernel.Role} {a : _root_.Address}
    (hr : r ∈ roleGroup g) (hwk : RoleVal.roleWalksBound r = true ∨ RoleVal.anchorWalked r = true)
    (ha : t.addressOf? r = some a) :
    recordOf (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a = recordOf E₀ a ∧
      (ordinaryGroupStore' calls bAddr t E₀ (g + 1)).blobs = E₀.blobs := by
  have hbel : OrdinaryStoredBelow calls bAddr t E₀ (g + 1) a :=
    Or.inr ⟨g, hg6, Nat.lt_succ_self g, Or.inl (Or.inl (OrdinaryGroupReach.root hr hwk ha))⟩
  refine ⟨?_, by rw [ordinaryGroupStore'_above (by omega)]; rfl⟩
  cases hE : recordOf E₀ a with
  | some c => exact (ordinaryGroupStore'_recordOf hb (by omega)).mpr ⟨hbel, hE⟩
  | none =>
    cases hR : recordOf (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a with
    | none => rfl
    | some c =>
      have hE' := ((ordinaryGroupStore'_recordOf hb (by omega)).mp hR).2
      rw [hE] at hE'; cases hE'

theorem ordinaryGroupStore'_new_iff {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} (hb : OrdinaryBasisRowsLoaded E₀)
    {g : Nat} (hg : 6 ≤ g) {a : _root_.Address}
    (hnew : GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
      (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a) :
    ∃ c, recordOf E₀ a = some c ∧
      OrdinaryGroupAdds calls bAddr t E₀ g a ∧
      ¬ OrdinaryStoredBelow calls bAddr t E₀ g a := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hnew.1
  obtain ⟨hbel1, hE⟩ := (ordinaryGroupStore'_recordOf hb (Nat.le_succ_of_le hg)).mp hc
  have hnot0 : ¬ OrdinaryStoredBelow calls bAddr t E₀ g a := by
    intro h0
    have hR0 : recordOf (ordinaryGroupStore' calls bAddr t E₀ g) a = some c :=
      (ordinaryGroupStore'_recordOf hb hg).mpr ⟨h0, hE⟩
    rw [hnew.2] at hR0
    cases hR0
  rcases hbel1 with hbas | ⟨k, hk6, hk, hadd⟩
  · exact absurd (Or.inl hbas) hnot0
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    · exact absurd (Or.inr ⟨k, hk6, hlt, hadd⟩) hnot0
    · exact ⟨c, hE, hadd, hnot0⟩

theorem ordinaryStoredBelow_succ {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {g : Nat} {a : _root_.Address}
    (h : OrdinaryStoredBelow calls bAddr t E₀ g a) :
    OrdinaryStoredBelow calls bAddr t E₀ (g + 1) a := by
  rcases h with h | ⟨k, hk6, hk, hadd⟩
  · exact Or.inl h
  · exact Or.inr ⟨k, hk6, by omega, hadd⟩

theorem ordinaryStoredBelow_of_adds {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {g : Nat} (hg : 6 ≤ g) {a : _root_.Address}
    (h : OrdinaryGroupAdds calls bAddr t E₀ g a) :
    OrdinaryStoredBelow calls bAddr t E₀ (g + 1) a :=
  Or.inr ⟨g, hg, Nat.lt_succ_self g, h⟩

/-- A closed list of records walked under the role context at group `g`'s validation limit,
holding all roots of `OrdinaryGroupReach t E₀ g`. -/
structure OrdinaryGroupWalked (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (g : Nat)
    (recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))) : Prop where
  closed : Claim.TopRecsClosed recs
  roots : ∀ r ∈ roleGroup g,
    (RoleVal.roleWalksBound r = true ∨ RoleVal.anchorWalked r = true) →
    ∀ a, t.addressOf? r = some a → ∃ x ∈ recs, x.addr = a
  axiomRefs : ∀ r ∈ roleGroup g, r ∈ standardAxioms → ∀ a, t.addressOf? r = some a →
    ∀ x, UsedRef E₀ a x → ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x →
      ∃ y ∈ recs, y.addr = x
  evidenceRefs : ∀ r ∈ roleGroup g, ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address))
    (thm x : _root_.Address), (r, arr) ∈ t.evidence.toList →
    Ix.Kernel.Evidence.proof thm ∈ arr.toList → UsedRef E₀ thm x → t.addressOf? r ≠ some x →
    ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x → ∃ y ∈ recs, y.addr = x
  eqnsProofs : ∀ r ∈ roleGroup g, RoleVal.roleSpecKindNat r = 5 →
    ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm : _root_.Address),
      (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
      ∃ y ∈ recs, y.addr = thm
  eqnsAnchors : ∀ r ∈ roleGroup g, RoleVal.roleSpecKindNat r = 5 →
    ∀ ar ∈ RoleVal.eqnsAnchorsOf r, ∀ a, t.addressOf? ar = some a →
      ∃ y ∈ recs, y.addr = a

theorem topRec_recordOf_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {lim : Option Nat}
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (r : Claim.TopRec calls bAddr t lim) : recordOf E₀ r.addr = some r.c := by
  rw [← r.hblake]
  exact Claim.recordOf_of_hashed hH r.hhashed r.hsz r.hdeExact

theorem topRec_block_members_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (r : Claim.TopRec calls bAddr t lim) {ms : Array Ixon.MutConst}
    (hms : r.c.info = .muts ms) {i : Nat} {m : Ixon.MutConst} (hm : ms[i]? = some m) :
    recordOf E₀ (memberAddr r.addr i m) = some (memberProjection r.addr i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr r.addr i j) = some (constructorProjection r.addr i j) := by
  have hrec := topRec_recordOf_og hH r
  rcases r.hchecked with ⟨ms', hms', hchk⟩ | hdir
  · have ems : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
    subst ems
    have hi : i < ms'.size := (Array.getElem?_eq_some_iff.mp hm).1
    exact Claim.member_records hS hH hrec hms' hm (hchk i hi)
  · exact (Claim.checked_not_block hS hrec hms hdir).elim

theorem topRec_proj_member_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {lim : Option Nat}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (r : Claim.TopRec calls bAddr t lim) (hp : IsProj r.c) :
    ∃ cb, recordOf E₀ (Ix.Cert.ownerOf r.addr r.c) = some cb ∧
      ConstAddrOf (Ix.Cert.ownerOf r.addr r.c) cb r.addr := by
  have hrec := topRec_recordOf_og hH r
  rcases r.hchecked with ⟨ms, hms, -⟩ | hdir
  · exact (proj_not_block hp ⟨ms, hms⟩).elim
  · exact Claim.proj_member_of_checked hS hH hrec hp hdir

private theorem topRecs_cover_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {α : Type} {lim : Option Nat}
    (P : α → _root_.Address → Prop) :
    ∀ (es : List α), (∀ e ∈ es, ∃ recs : List (Claim.TopRec calls bAddr t lim),
      Claim.TopRecsClosed recs ∧ ∀ x, P e x → ∃ y ∈ recs, y.addr = x) →
    ∃ recs : List (Claim.TopRec calls bAddr t lim), Claim.TopRecsClosed recs ∧
      ∀ e ∈ es, ∀ x, P e x → ∃ y ∈ recs, y.addr = x
  | [], _ => ⟨[], by simp [Claim.TopRecsClosed], fun _ h => by cases h⟩
  | e :: es, h => by
    obtain ⟨r₁, hc₁, h₁⟩ := h e List.mem_cons_self
    obtain ⟨r₂, hc₂, h₂⟩ := topRecs_cover_og P es (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    refine ⟨r₁ ++ r₂, hc₁.append hc₂, fun e' he' x hx => ?_⟩
    rcases List.mem_cons.mp he' with rfl | h'
    · obtain ⟨y, hy, hya⟩ := h₁ x hx
      exact ⟨y, List.mem_append_left _ hy, hya⟩
    · obtain ⟨y, hy, hya⟩ := h₂ e' h' x hx
      exact ⟨y, List.mem_append_right _ hy, hya⟩

set_option maxRecDepth 100000 in
private theorem specKind_of_roleHasEquations_og {ro : Ix.Kernel.Role}
    (he : RoleVal.roleHasEquations ro = true) :
    RoleVal.roleSpecKindNat ro = 2 ∨ RoleVal.roleSpecKindNat ro = 5 := by
  cases ro <;> first | exact absurd he (by decide) | decide

set_option maxRecDepth 100000 in
private theorem roleGroup_eq_groupRoles_og :
    ∀ g, g < 80 → roleGroup g = RoleVal.groupRoles g := by
  decide +kernel

private theorem roleWalked_exists_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hH : LoadedReads.HashedRecordsStored calls E₀) {g : Nat} {r : Ix.Kernel.Role}
    (hv : RoleVal.ValidateRoleIn calls bAddr t g r) :
    ∃ recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
      Claim.TopRecsClosed recs ∧
      ((RoleVal.roleWalksBound r = true ∨ RoleVal.anchorWalked r = true) →
        ∀ a, t.addressOf? r = some a → ∃ x ∈ recs, x.addr = a) ∧
      (r ∈ standardAxioms → ∀ a, t.addressOf? r = some a → ∀ x, UsedRef E₀ a x →
        ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x → ∃ y ∈ recs, y.addr = x) ∧
      (∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm x : _root_.Address),
        (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
        UsedRef E₀ thm x → t.addressOf? r ≠ some x →
        ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x → ∃ y ∈ recs, y.addr = x) ∧
      (RoleVal.roleSpecKindNat r = 5 →
        ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm : _root_.Address),
          (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
          ∃ y ∈ recs, y.addr = thm) ∧
      (RoleVal.roleSpecKindNat r = 5 →
        ∀ ar ∈ RoleVal.eqnsAnchorsOf r, ∀ a, t.addressOf? ar = some a →
          ∃ y ∈ recs, y.addr = a) := by
  have hwf : t.wf = true := by
    obtain ⟨_, _, _, _, _, _, _, htbl, _, _⟩ := hv
    exact htbl.1
  have h1 : ∃ recs₁ : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
      Claim.TopRecsClosed recs₁ ∧
      ((RoleVal.roleWalksBound r = true ∨ RoleVal.anchorWalked r = true) →
        ∀ a, t.addressOf? r = some a → ∃ x ∈ recs₁, x.addr = a) := by
    by_cases hw : RoleVal.roleWalksBound r = true ∨ RoleVal.anchorWalked r = true
    · obtain ⟨a, recs, had, hcl, hmem⟩ := hv.lim_walks hw
      refine ⟨recs, hcl, fun _ a' ha' => ?_⟩
      have e : a' = a := Option.some.inj (ha'.symm.trans had)
      rw [e]
      exact List.mem_map.mp hmem
    · exact ⟨[], by simp [Claim.TopRecsClosed], fun h => absurd h hw⟩
  have h2 : ∃ recs₂ : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
      Claim.TopRecsClosed recs₂ ∧
      (r ∈ standardAxioms → ∀ a, t.addressOf? r = some a → ∀ x, UsedRef E₀ a x →
        ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x → ∃ y ∈ recs₂, y.addr = x) := by
    by_cases hs : r ∈ standardAxioms
    · obtain ⟨a, rawBytes, c, recs, had, hsz, hh, hblk, hde, hdeE, hcl, hrefs⟩ :=
        hv.axiom_refs ((RoleVal.specKind_three_iff r).mpr hs)
      refine ⟨recs, hcl, fun _ a' ha' x hu hnc => ?_⟩
      have e : a' = a := Option.some.inj (ha'.symm.trans had)
      rw [e] at hu
      have hrec : recordOf E₀ a = some c := by
        rw [← hblk]
        exact Claim.recordOf_of_hashed hH hh hsz hdeE
      obtain ⟨c', i, hc', hi, hx⟩ := hu
      have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
      rw [ec] at hi hx
      obtain ⟨hlt, hxe⟩ := Array.getElem?_eq_some_iff.mp hx
      have hlt' : i < c.refs.toList.length := by simpa using hlt
      have hused : i ∈ Core.BaseSeams.usedRefIdxs c := by
        rw [Assembly.usedRefIdxs_eq]; exact hi
      obtain ⟨-, hrest⟩ := hrefs i hlt' hused
      have hxl : c.refs.toList[i]'hlt' = x := by simpa using hxe
      rw [hxl] at hrest
      rcases hrest with ⟨-, hin⟩ | hcov
      · exact List.mem_map.mp hin
      · exact absurd hcov hnc
    · exact ⟨[], by simp [Claim.TopRecsClosed], fun h => absurd h hs⟩
  have h3 : ∃ recs₃ : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
      Claim.TopRecsClosed recs₃ ∧
      (∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm x : _root_.Address),
        (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
        UsedRef E₀ thm x → t.addressOf? r ≠ some x →
        ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x → ∃ y ∈ recs₃, y.addr = x) ∧
      (RoleVal.roleSpecKindNat r = 5 →
        ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm : _root_.Address),
          (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
          ∃ y ∈ recs₃, y.addr = thm) := by
    by_cases hex : ∃ arr₀, (r, arr₀) ∈ t.evidence.toList
    swap
    · exact ⟨[], by simp [Claim.TopRecsClosed],
        fun arr _ _ hm => absurd ⟨arr, hm⟩ hex,
        fun _ arr _ hm => absurd ⟨arr, hm⟩ hex⟩
    obtain ⟨arr₀, hm₀⟩ := hex
    rcases specKind_of_roleHasEquations_og (RoleVal.evidence_roleHasEquations_of_wf hwf hm₀) with
        h2k | h5k
    · have hwb2 : RoleVal.roleWalksBound r = true := by
        have : ∀ ro : Ix.Kernel.Role, RoleVal.roleSpecKindNat ro = 2 → RoleVal.roleWalksBound ro = true := by
          intro ro; cases ro <;> decide
        exact this r h2k
      obtain ⟨a, _, had, -, -⟩ := hv.lim_walks (Or.inl hwb2)
      obtain ⟨recs, hcl, hcov⟩ := topRecs_cover_og (calls := calls) (bAddr := bAddr) (t := t)
        (lim := some (RoleVal.groupValLimit g))
        (fun (e : Ix.Kernel.Evidence _root_.Address) (x : _root_.Address) =>
          ∃ thm, e = .proof thm ∧ UsedRef E₀ thm x ∧ x ≠ a ∧
            ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x) arr₀.toList (by
        intro e he
        cases e with
        | defeq =>
          refine ⟨[], by simp [Claim.TopRecsClosed], fun _ hx => ?_⟩
          obtain ⟨_, h, _⟩ := hx; cases h
        | proof thm =>
          obtain ⟨rawBytes, c, hsz, hh, hbl, hde, -, hw⟩ :=
            hv.op_certificate_walks h2k had hm₀ he
          have hrec : recordOf E₀ thm = some c := by
            rw [← hbl]
            exact Claim.recordOf_of_hashed hH hh hsz hde
          obtain ⟨recs, hcl, hj⟩ := topRecs_cover_og (calls := calls) (bAddr := bAddr) (t := t)
            (lim := some (RoleVal.groupValLimit g))
            (fun (j : Nat) (x : _root_.Address) => ∃ hj : j < c.refs.toList.length,
              j ∈ Core.BaseSeams.usedRefIdxs c ∧ c.refs.toList[j] = x ∧ x ≠ a ∧
                ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x)
            (List.range c.refs.toList.length) (by
            intro j _
            by_cases hP : ∃ hj : j < c.refs.toList.length, j ∈ Core.BaseSeams.usedRefIdxs c ∧
                c.refs.toList[j] ≠ a ∧
                ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) c.refs.toList[j]
            · obtain ⟨hjl, hju, hjne, hjnc⟩ := hP
              rcases (hw j hjl hju hjne).2 with hcov' | ⟨recs, hcl, hmem⟩
              · exact absurd hcov' hjnc
              · refine ⟨recs, hcl, fun x hx => ?_⟩
                obtain ⟨_, _, hxe, _, _⟩ := hx
                obtain ⟨y, hy, hya⟩ := List.mem_map.mp hmem
                exact ⟨y, hy, hya.trans hxe⟩
            · refine ⟨[], by simp [Claim.TopRecsClosed], fun x hx => ?_⟩
              obtain ⟨hjl, hju, hxe, hxa, hnc⟩ := hx
              exact (hP ⟨hjl, hju, by rw [hxe]; exact hxa, by rw [hxe]; exact hnc⟩).elim)
          refine ⟨recs, hcl, fun x hx => ?_⟩
          obtain ⟨thm', heq, hu, hxa, hnc⟩ := hx
          have e : thm' = thm := (Ix.Kernel.Evidence.proof.inj heq).symm
          rw [e] at hu
          obtain ⟨c', i, hc', hi, hx⟩ := hu
          have ec : c' = c := Option.some.inj (hc'.symm.trans hrec)
          rw [ec] at hi hx
          obtain ⟨hlt, hxe⟩ := Array.getElem?_eq_some_iff.mp hx
          have hlt' : i < c.refs.toList.length := by simpa using hlt
          exact hj i (List.mem_range.mpr hlt') x
            ⟨hlt', by rw [Assembly.usedRefIdxs_eq]; exact hi, by simpa using hxe, hxa, hnc⟩)
      refine ⟨recs, hcl, fun arr thm x hm hthm hu hne hnc => ?_, fun h5 => absurd h5 (by omega)⟩
      have e := RoleVal.evidence_eq_of_wf hwf hm hm₀
      rw [e] at hthm
      have hxa : x ≠ a := fun hx => hne (by rw [hx]; exact had)
      exact hcov _ hthm x ⟨thm, rfl, hu, hxa, hnc⟩
    · obtain ⟨recs, hcl, hcov⟩ := topRecs_cover_og (calls := calls) (bAddr := bAddr) (t := t)
        (lim := some (RoleVal.groupValLimit g))
        (fun (e : Ix.Kernel.Evidence _root_.Address) (x : _root_.Address) => e = .proof x)
        arr₀.toList (by
        intro e he
        cases e with
        | defeq => refine ⟨[], by simp [Claim.TopRecsClosed], fun _ hx => by cases hx⟩
        | proof thm =>
          obtain ⟨recs, hcl, hmem⟩ := hv.eqns_evidence_walks h5k hm₀ he
          refine ⟨recs, hcl, fun x hx => ?_⟩
          have e : thm = x := Ix.Kernel.Evidence.proof.inj hx
          rw [e] at hmem
          exact List.mem_map.mp hmem)
      refine ⟨recs, hcl, fun arr thm x hm hthm hu hne hnc => ?_, fun _ arr thm hm hthm => ?_⟩
      · have e := RoleVal.evidence_eq_of_wf hwf hm hm₀
        rw [e] at hthm
        obtain ⟨y, hy, hya⟩ := hcov _ hthm thm rfl
        obtain ⟨c', i, hc', hi, hx⟩ := hu
        have hrec := topRec_recordOf_og hH y
        rw [hya] at hrec
        have ec : c' = y.c := Option.some.inj (hc'.symm.trans hrec)
        rw [ec] at hi hx
        obtain ⟨-, hrest⟩ := (hcl y hy).2 i (by rw [Assembly.usedRefIdxs_eq]; exact hi) x hx
        rcases hrest with ⟨-, r', hr', e', -⟩ | hcov'
        · exact ⟨r', hr', e'⟩
        · exact absurd hcov' hnc
      · have e := RoleVal.evidence_eq_of_wf hwf hm hm₀
        rw [e] at hthm
        exact hcov _ hthm thm rfl
  have h4 : ∃ recs₄ : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
      Claim.TopRecsClosed recs₄ ∧
      (RoleVal.roleSpecKindNat r = 5 →
        ∀ ar ∈ RoleVal.eqnsAnchorsOf r, ∀ a, t.addressOf? ar = some a →
          ∃ y ∈ recs₄, y.addr = a) := by
    by_cases h5 : RoleVal.roleSpecKindNat r = 5
    · obtain ⟨recs, hcl, hcov⟩ := topRecs_cover_og (calls := calls) (bAddr := bAddr) (t := t)
        (lim := some (RoleVal.groupValLimit g))
        (fun (ar : Ix.Kernel.Role) (a : _root_.Address) =>
          ar ∈ RoleVal.eqnsAnchorsOf r ∧ t.addressOf? ar = some a)
        (RoleVal.eqnsAnchorsOf r) (by
        intro ar har
        obtain ⟨a, recs, had, hcl, hmem⟩ := hv.eqns_anchors_walks h5 har
        refine ⟨recs, hcl, fun a' ha' => ?_⟩
        have e : a' = a := Option.some.inj (ha'.2.symm.trans had)
        rw [e]
        exact List.mem_map.mp hmem)
      exact ⟨recs, hcl, fun _ ar har a ha => hcov ar har a ⟨har, ha⟩⟩
    · exact ⟨[], by simp [Claim.TopRecsClosed], fun h => absurd h h5⟩
  obtain ⟨recs₁, hc₁, hw₁⟩ := h1
  obtain ⟨recs₂, hc₂, hw₂⟩ := h2
  obtain ⟨recs₃, hc₃, hw₃, hp₃⟩ := h3
  obtain ⟨recs₄, hc₄, hw₄⟩ := h4
  refine ⟨recs₁ ++ recs₂ ++ recs₃ ++ recs₄, ((hc₁.append hc₂).append hc₃).append hc₄,
    fun hw a ha => ?_, fun hs a ha x hu hnc => ?_,
    fun arr thm x hm hthm hu hne hnc => ?_,
    fun h5 arr thm hm hthm => ?_, fun h5 ar har a ha => ?_⟩
  · obtain ⟨x, hx, e⟩ := hw₁ hw a ha
    exact ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)), e⟩
  · obtain ⟨y, hy, e⟩ := hw₂ hs a ha x hu hnc
    exact ⟨y, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hy)), e⟩
  · obtain ⟨y, hy, e⟩ := hw₃ arr thm x hm hthm hu hne hnc
    exact ⟨y, List.mem_append_left _ (List.mem_append_right _ hy), e⟩
  · obtain ⟨y, hy, e⟩ := hp₃ h5 arr thm hm hthm
    exact ⟨y, List.mem_append_left _ (List.mem_append_right _ hy), e⟩
  · obtain ⟨y, hy, e⟩ := hw₄ h5 ar har a ha
    exact ⟨y, List.mem_append_right _ hy, e⟩

theorem ordinaryGroupWalked_exists {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hH : LoadedReads.HashedRecordsStored calls E₀) {g : Nat} (hg : g < 80)
    (hval : ∀ r ∈ RoleVal.groupRoles g, RoleVal.ValidateRoleIn calls bAddr t g r) :
    ∃ recs, OrdinaryGroupWalked calls bAddr t E₀ g recs := by
  have hval' : ∀ r ∈ roleGroup g, RoleVal.ValidateRoleIn calls bAddr t g r := by
    rw [roleGroup_eq_groupRoles_og g hg]; exact hval
  have haux : ∀ rs : List Ix.Kernel.Role, (∀ r ∈ rs, r ∈ roleGroup g) →
      ∃ recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))),
        Claim.TopRecsClosed recs ∧
        (∀ r ∈ rs, (RoleVal.roleWalksBound r = true ∨ RoleVal.anchorWalked r = true) →
          ∀ a, t.addressOf? r = some a → ∃ x ∈ recs, x.addr = a) ∧
        (∀ r ∈ rs, r ∈ standardAxioms → ∀ a, t.addressOf? r = some a → ∀ x, UsedRef E₀ a x →
          ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x → ∃ y ∈ recs, y.addr = x) ∧
        (∀ r ∈ rs, ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm x : _root_.Address),
          (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
          UsedRef E₀ thm x → t.addressOf? r ≠ some x →
          ¬ Claim.CoveredAt t (some (RoleVal.groupValLimit g)) x → ∃ y ∈ recs, y.addr = x) ∧
        (∀ r ∈ rs, RoleVal.roleSpecKindNat r = 5 →
          ∀ (arr : Array (Ix.Kernel.Evidence _root_.Address)) (thm : _root_.Address),
            (r, arr) ∈ t.evidence.toList → Ix.Kernel.Evidence.proof thm ∈ arr.toList →
            ∃ y ∈ recs, y.addr = thm) ∧
        (∀ r ∈ rs, RoleVal.roleSpecKindNat r = 5 →
          ∀ ar ∈ RoleVal.eqnsAnchorsOf r, ∀ a, t.addressOf? ar = some a →
            ∃ y ∈ recs, y.addr = a) := by
    intro rs
    induction rs with
    | nil =>
      intro _
      exact ⟨[], by simp [Claim.TopRecsClosed], (fun _ h => by cases h),
        (fun _ h => by cases h), (fun _ h => by cases h),
        (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | cons r rs ih =>
      intro hsub
      obtain ⟨recs, hcl, hw, hs, he, hep, hea⟩ :=
        ih (fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr'))
      obtain ⟨recs', hcl', hw', hs', he', hep', hea'⟩ :=
        roleWalked_exists_og (E₀ := E₀) hH (hval' r (hsub r List.mem_cons_self))
      refine ⟨recs' ++ recs, hcl'.append hcl, fun r₁ hr₁ hwk a ha => ?_,
        fun r₁ hr₁ hst a ha x hu hnc => ?_, fun r₁ hr₁ arr thm x hm hthm hu hne hnc => ?_,
        fun r₁ hr₁ h5 arr thm hm hthm => ?_, fun r₁ hr₁ h5 ar har a ha => ?_⟩
      · rcases List.mem_cons.mp hr₁ with rfl | hr₁
        · obtain ⟨x, hx, e'⟩ := hw' hwk a ha; exact ⟨x, List.mem_append_left _ hx, e'⟩
        · obtain ⟨x, hx, e'⟩ := hw r₁ hr₁ hwk a ha; exact ⟨x, List.mem_append_right _ hx, e'⟩
      · rcases List.mem_cons.mp hr₁ with rfl | hr₁
        · obtain ⟨y, hy, e'⟩ := hs' hst a ha x hu hnc; exact ⟨y, List.mem_append_left _ hy, e'⟩
        · obtain ⟨y, hy, e'⟩ := hs r₁ hr₁ hst a ha x hu hnc; exact ⟨y, List.mem_append_right _ hy, e'⟩
      · rcases List.mem_cons.mp hr₁ with rfl | hr₁
        · obtain ⟨y, hy, e'⟩ := he' arr thm x hm hthm hu hne hnc; exact ⟨y, List.mem_append_left _ hy, e'⟩
        · obtain ⟨y, hy, e'⟩ := he r₁ hr₁ arr thm x hm hthm hu hne hnc; exact ⟨y, List.mem_append_right _ hy, e'⟩
      · rcases List.mem_cons.mp hr₁ with rfl | hr₁
        · obtain ⟨y, hy, e'⟩ := hep' h5 arr thm hm hthm; exact ⟨y, List.mem_append_left _ hy, e'⟩
        · obtain ⟨y, hy, e'⟩ := hep r₁ hr₁ h5 arr thm hm hthm; exact ⟨y, List.mem_append_right _ hy, e'⟩
      · rcases List.mem_cons.mp hr₁ with rfl | hr₁
        · obtain ⟨y, hy, e'⟩ := hea' h5 ar har a ha; exact ⟨y, List.mem_append_left _ hy, e'⟩
        · obtain ⟨y, hy, e'⟩ := hea r₁ hr₁ h5 ar har a ha; exact ⟨y, List.mem_append_right _ hy, e'⟩
  obtain ⟨recs, hcl, hw, hs, he, hep, hea⟩ := haux (roleGroup g) (fun _ h => h)
  exact ⟨recs, ⟨hcl, hw, hs, he, hep, hea⟩⟩

theorem OrdinaryGroupReach.listed {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hH : LoadedReads.HashedRecordsStored calls E₀) {g : Nat}
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    (hw : OrdinaryGroupWalked calls bAddr t E₀ g recs) {a : _root_.Address}
    (h : OrdinaryGroupReach t E₀ g a) : ∃ r ∈ recs, r.addr = a := by
  induction h with
  | root hr hwk had => exact hw.roots _ hr hwk _ had
  | axiomRef hr hs had hu hns =>
    exact hw.axiomRefs _ hr hs _ had _ hu (OrdinaryAlreadyStoredRole.not_covered hns)
  | @ref a x _ hu hns ih =>
    obtain ⟨r, hr, hra⟩ := ih
    obtain ⟨c, i, hc, hi, hx⟩ := hu
    have hrec := topRec_recordOf_og hH r
    rw [hra] at hrec
    have ec : c = r.c := Option.some.inj (hc.symm.trans hrec)
    rw [ec] at hi hx
    obtain ⟨-, hrest⟩ := (hw.closed r hr).2 i (by rw [Assembly.usedRefIdxs_eq]; exact hi) x hx
    rcases hrest with ⟨-, r', hr', e, -⟩ | hcov
    · exact ⟨r', hr', e⟩
    · exact absurd hcov (OrdinaryAlreadyStoredRole.not_covered hns)
  | @owner a c _ hc hp ih =>
    obtain ⟨r, hr, hra⟩ := ih
    have hrec := topRec_recordOf_og hH r
    rw [hra] at hrec
    have ec : c = r.c := Option.some.inj (hc.symm.trans hrec)
    rw [ec] at hp ⊢
    obtain ⟨r', hr', e, -⟩ := (hw.closed r hr).1 hp
    rw [hra] at e
    exact ⟨r', hr', e⟩
  | evidenceRef hr hm hthm hu hne hns =>
    exact hw.evidenceRefs _ hr _ _ _ hm hthm hu hne (OrdinaryAlreadyStoredRole.not_covered hns)
  | eqnsProof hr h5 hm hthm => exact hw.eqnsProofs _ hr h5 _ _ hm hthm
  | eqnsAnchor hr h5 har had => exact hw.eqnsAnchors _ hr h5 _ har _ had

/-- Every role of a group below 6 is bound to a basis row. -/
def OrdinaryBasisRolesStored (t : Ix.Kernel.RoleTable) : Prop :=
  ∀ r, Ix.SpecDigest.groupOf r < 6 → ∀ a, t.addressOf? r = some a →
    (basisStore.consts.get? a).isSome = true

set_option maxRecDepth 100000 in
private theorem groupLtSix_basisRole_og :
    ∀ r : Ix.Kernel.Role, Ix.SpecDigest.groupOf r < 6 → r ∈ basisRoleOrder := by
  intro r; cases r <;> decide

set_option maxRecDepth 100000 in
private theorem basisRoles_in_basisRows_og :
    basisRoleOrder.all (fun r =>
      basisRows.any (fun e => RoleVal.committedDefaultRoleTable.addressOf? r == some e.1)) = true := by
  decide +kernel

theorem ordinaryBasisRolesStored_of_preludePinned {t : Ix.Kernel.RoleTable}
    (hpre : PreludePinned t) : OrdinaryBasisRolesStored t := by
  intro r hlt a ha
  have hr : r ∈ basisRoleOrder := groupLtSix_basisRole_og r hlt
  have hdef := List.all_eq_true.mp basisRoles_in_basisRows_og r hr
  simp only [List.any_eq_true, beq_iff_eq] at hdef
  obtain ⟨e, he, hra⟩ := hdef
  have hta : t.addressOf? r = some e.1 := (addressOf_basis_g hpre hr).trans hra
  have hae : a = e.1 := Option.some.inj (ha.symm.trans hta)
  subst hae
  have hrec := StoreInhabit.store_record_of_mem he
  unfold recordOf at hrec
  cases hg : basisStore.consts.get? e.1 with
  | none => rw [hg] at hrec; cases hrec
  | some lc => simp

/-- Every standard axiom role is bound to a safe axiom record in `E₀`. -/
def OrdinaryAxiomRolesDeclared (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) : Prop :=
  ∀ r ∈ standardAxioms, ∀ a, t.addressOf? r = some a →
    ∃ c ax, recordOf E₀ a = some c ∧ c.info = .axio ax ∧ ax.isUnsafe = false

theorem ordinaryAxiomRolesDeclared_of_validated {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hval : ∀ g, g < 80 → ∀ r ∈ RoleVal.groupRoles g, RoleVal.ValidateRoleIn calls bAddr t g r) :
    OrdinaryAxiomRolesDeclared t E₀ := by
  intro r hs a ha
  have hv := hval _ (RoleVal.groupOf_lt_80 r) r (RoleVal.mem_groupRoles_groupOf r)
  obtain ⟨a', raw, c, ax, had, hsz, hh, hbl, _, hdeE, hinfo, hsafe⟩ :=
    hv.axiom_record ((RoleVal.specKind_three_iff r).mpr hs)
  have ea : a' = a := Option.some.inj (had.symm.trans ha)
  subst ea
  have hrec : recordOf E₀ a' = some c := by
    rw [← hbl]
    exact Claim.recordOf_of_hashed hH hh hsz hdeE
  exact ⟨c, ax, hrec, hinfo, hsafe⟩

set_option maxRecDepth 100000 in
private theorem anchorWalked_group_ge_six_og (r : Ix.Kernel.Role) :
    RoleVal.anchorWalked r = true → 6 ≤ Ix.SpecDigest.groupOf r := by
  rw [RoleVal.anchorWalked_iff]
  cases r <;> decide

set_option maxRecDepth 100000 in
private theorem standardAxioms_group_ge_six_og :
    ∀ r ∈ standardAxioms, 6 ≤ Ix.SpecDigest.groupOf r := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem isQuotRole_group_lt_six_og (r : Ix.Kernel.Role) :
    RoleVal.isQuotRole r = true → Ix.SpecDigest.groupOf r < 6 := by
  cases r <;> decide

set_option maxRecDepth 100000 in
private theorem specKind_two_walks_and_ge_six_og (r : Ix.Kernel.Role) :
    RoleVal.roleSpecKindNat r = 2 →
      RoleVal.roleWalksBound r = true ∧ 6 ≤ Ix.SpecDigest.groupOf r := by
  cases r <;> decide

set_option maxRecDepth 100000 in
private theorem roleVal_groupValLimit_le_og (g : Nat) : RoleVal.groupValLimit g ≤ g := by
  unfold RoleVal.groupValLimit
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem ordinaryStoredBelow_of_alreadyStored {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hbr : OrdinaryBasisRolesStored t) {g : Nat} {x : _root_.Address}
    (hst : OrdinaryAlreadyStoredRole t g x) :
    OrdinaryStoredBelow calls bAddr t E₀ g x := by
  rcases hst with ⟨r, had, ⟨hw, hlt⟩ | ⟨hnone, -⟩⟩ | ⟨r, had, hlt, hkind⟩ | ⟨r, had, hk2, hlt⟩
  · have hlt' : Ix.SpecDigest.groupOf r < g :=
      Nat.lt_of_lt_of_le (hlt (RoleVal.groupValLimit g) rfl) (roleVal_groupValLimit_le_og g)
    by_cases h6 : Ix.SpecDigest.groupOf r < 6
    · exact Or.inl (hbr r h6 x had)
    · have hwb : RoleVal.roleWalksBound r = true := by
        rw [← Claim.walkedRole_eq_roleWalksBound]; exact hw
      exact Or.inr ⟨Ix.SpecDigest.groupOf r, Nat.le_of_not_lt h6, hlt',
        Or.inl (Or.inl (OrdinaryGroupReach.root (role_mem_roleGroup r) (Or.inl hwb) had))⟩
  · cases hnone
  · have hlt' : Ix.SpecDigest.groupOf r < g := Nat.lt_of_lt_of_le hlt (roleVal_groupValLimit_le_og g)
    rcases hkind with hwk | hs | hq
    · exact Or.inr ⟨Ix.SpecDigest.groupOf r, anchorWalked_group_ge_six_og r hwk, hlt',
        Or.inl (Or.inl (OrdinaryGroupReach.root (role_mem_roleGroup r) (Or.inr hwk) had))⟩
    · exact Or.inr ⟨Ix.SpecDigest.groupOf r, standardAxioms_group_ge_six_og r hs, hlt',
        Or.inl (Or.inr (Or.inr ⟨r, role_mem_roleGroup r, hs, had⟩))⟩
    · exact Or.inl (hbr r (isQuotRole_group_lt_six_og r hq) x had)
  · obtain ⟨hwb, h6⟩ := specKind_two_walks_and_ge_six_og r hk2
    exact Or.inr ⟨Ix.SpecDigest.groupOf r, h6, hlt,
      Or.inl (Or.inl (OrdinaryGroupReach.root (role_mem_roleGroup r) (Or.inl hwb) had))⟩

/-- Whether a record is an axiom or quotient record (matching `Binding.IsAxiomLike`). -/
abbrev IsAxiomLikeOg (c : Ixon.Constant) : Prop :=
  (∃ ax, c.info = .axio ax) ∨ ∃ q, c.info = .quot q

/-- Facts required of payload-reached records for the store clauses of `ordinaryGroupStore'`
(matching `Binding.PayloadFacts`). -/
structure OrdinaryPayloadFacts (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) : Prop where
  record : ∀ g, 6 ≤ g → g < 80 → ∀ a,
    OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g a → ∃ c, recordOf E₀ a = some c
  blockMembers : ∀ g, 6 ≤ g → g < 80 → ∀ B c ms,
    OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g B →
    recordOf E₀ B = some c → c.info = .muts ms →
    ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr B i m) = some (memberProjection B i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr B i j) = some (constructorProjection B i j)
  projMember : ∀ g, 6 ≤ g → g < 80 → ∀ a c,
    OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g a →
    recordOf E₀ a = some c → IsProj c →
    ∃ cb, recordOf E₀ (Ix.Cert.ownerOf a c) = some cb ∧ ConstAddrOf (Ix.Cert.ownerOf a c) cb a
  logic : ∀ g, 6 ≤ g → g < 80 → ∀ a c,
    OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g a →
    recordOf E₀ a = some c → InLogic c
  notAxiomLike : ∀ g, 6 ≤ g → g < 80 → ∀ a c,
    OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g a →
    GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
      (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a →
    recordOf E₀ a = some c → ¬ IsAxiomLikeOg c

private theorem localMemberGetCI_canonical_og {calls : List (Call F)} {E₀ : Ixon.Env}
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

private theorem checkedRecord_inLogic_og {calls : List (Call F)} {E₀ : Ixon.Env}
    {block locator : SV} {recAddr owner : ByteAddr} {after : Heap F} {crb : Ixon.Constant}
    (hS : LoadedReads.RunStore calls E₀)
    (hrec : recordOf E₀ (Core.ixAddr recAddr) = some crb)
    (hchk : CheckedRecord calls block locator recAddr owner after)
    (hnoColl : ¬ HashConflict calls) :
    InLogic crb := by
  obtain ⟨bytes, c, rs, _, _, _, _, _, _, _, _, _, _,
    hHash, hBlake, hDe, hMuts, _, _, hOnly, _, hSib, _⟩ := hchk
  have hEqC : c = crb := by
    unfold recordOf at hrec
    cases hget : E₀.consts.get? (Core.ixAddr recAddr) with
    | none => rw [hget] at hrec; cases hrec
    | some lc =>
      rw [hget] at hrec
      simp only [Option.bind_some] at hrec
      obtain ⟨hHashLC, hBlakeLC⟩ := hS.loaded.1 (Core.ixAddr recAddr) lc hget
      have hBytesEq : bytes = lc.rawBytes := by
        by_contra hne
        exact hnoColl ⟨bytes, lc.rawBytes, hHash, hHashLC, hne, hBlake.trans hBlakeLC.symm⟩
      rw [← hBytesEq, hDe] at hrec
      exact Option.some.inj hrec
  subst hEqC
  simp only [InLogic, hMuts]
  intro m hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hget : rs[i]? = some m := by simpa [Array.getElem?_toList] using hi
  obtain ⟨r, rfl⟩ := hOnly m hm
  exact (hSib i r hget).1

set_option maxRecDepth 100000 in
private theorem standingRole_cases_og :
    ∀ ro ∈ Typing.standingRoles, (ro ∈ standardAxioms ∧ 6 ≤ Ix.SpecDigest.groupOf ro) ∨
      ro ∈ basisRoleOrder := by
  decide +kernel

private theorem topRec_not_axiomLike_new_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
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
  have hbasStored : ∀ ro' ∈ basisRoleOrder, t.addressOf? ro' = some r.addr →
      OrdinaryStoredBelow calls bAddr t E₀ g r.addr := by
    intro ro' hbas had'
    have hdef := List.all_eq_true.mp basisRoles_in_basisRows_og ro' hbas
    simp only [List.any_eq_true, beq_iff_eq] at hdef
    obtain ⟨e, he, hra⟩ := hdef
    have hta : t.addressOf? ro' = some e.1 := (addressOf_basis_g hpre hbas).trans hra
    have hae : r.addr = e.1 := Option.some.inj (had'.symm.trans hta)
    rw [hae]
    have hre := StoreInhabit.store_record_of_mem he
    unfold recordOf at hre
    cases hgt : basisStore.consts.get? e.1 with
    | none => rw [hgt] at hre; cases hre
    | some _ => exact Or.inl (by rw [hgt]; rfl)
  have hstored : OrdinaryStoredBelow calls bAddr t E₀ g r.addr := by
    rcases hcase with ⟨_, hlt, hst | hin⟩ | ⟨⟨q, hq⟩, hst⟩
    · rcases standingRole_cases_og ro hst with ⟨hsa, h6⟩ | hbas
      · exact Or.inr ⟨Ix.SpecDigest.groupOf ro, h6,
          Nat.lt_of_lt_of_le (hlt _ rfl) (roleVal_groupValLimit_le_og g),
          Or.inl (Or.inr (Or.inr ⟨ro, role_mem_roleGroup ro, hsa, had⟩))⟩
      · exact hbasStored ro hbas had
    · exact (hninert ⟨ro, hin, had⟩).elim
    · rcases standingRole_cases_og ro hst with ⟨hsa, -⟩ | hbas
      · obtain ⟨c', ax, hc', hax', -⟩ := hax ro hsa r.addr had
        have ec : c' = r.c := Option.some.inj (hc'.symm.trans hrec)
        rw [ec, hq] at hax'
        cases hax'
      · exact hbasStored ro hbas had
  have hR0 : recordOf (ordinaryGroupStore' calls bAddr t E₀ g) r.addr = some r.c :=
    (ordinaryGroupStore'_recordOf hb hg6).mpr ⟨hstored, hrec⟩
  rw [hnew.2] at hR0
  cases hR0

/-- Helper: every `r ∈ recs` from a `TopRec` checked at `some (groupValLimit g)` with `InLogic`
and `¬ InertAt` satisfies `InLogic` and `¬ IsAxiomLike` when new. -/
private theorem topRec_inLogic_of_guard_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    {g : Nat} (r : Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))
    (hin : ∃ c', recordOf E₀ r.addr = some c' ∧ InLogic c') : InLogic r.c := by
  obtain ⟨c', hc', hl⟩ := hin
  have e : c' = r.c := Option.some.inj (hc'.symm.trans (topRec_recordOf_og hH r))
  exact e ▸ hl

private theorem topRec_safety_of_checked_og {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    {g : Nat} {r : Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))}
    (hroot : ∀ (c : Ixon.Constant), recordOf E₀ r.addr = some c → InLogic c) :
    InLogic r.c :=
  hroot r.c (topRec_recordOf_og hH r)

private theorem isLogic_of_proj_og {c : Ixon.Constant} (hp : IsProj c) : InLogic c := by
  rcases hp with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [InLogic, h]

private theorem not_axiomLike_of_proj_og {c : Ixon.Constant} (hp : IsProj c) : ¬ IsAxiomLikeOg c := by
  rintro (⟨_, h⟩ | ⟨_, h⟩) <;>
    rcases hp with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h] at h' <;> cases h'

private theorem not_axiomLike_of_muts_og {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (h : c.info = .muts ms) : ¬ IsAxiomLikeOg c := by
  rintro (⟨_, h'⟩ | ⟨_, h'⟩) <;> rw [h] at h' <;> cases h'

private theorem unitKind_not_proj_og {c : Ixon.Constant} (hu : UnitKind c) (hp : IsProj c) :
    False := by
  rcases hu with ⟨d, h⟩ | ⟨rc, h⟩ | hb
  · exact standalone_not_proj (Or.inl ⟨d, h⟩) hp
  · exact standalone_not_proj (Or.inr (Or.inl ⟨rc, h⟩)) hp
  · exact proj_not_block hp hb

private theorem unitKind_not_axiom_og {c : Ixon.Constant} {ax : Ixon.Axiom} (hu : UnitKind c)
    (h : c.info = .axio ax) : False := by
  rcases hu with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> (rw [h] at h'; cases h')

private theorem proj_not_axiom_og {c : Ixon.Constant} {ax : Ixon.Axiom} (hp : IsProj c)
    (h : c.info = .axio ax) : False := by
  rcases hp with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, h'⟩ <;> (rw [h] at h'; cases h')

private theorem ownerOf_of_not_proj_og {a : _root_.Address} {c : Ixon.Constant}
    (h : ¬ IsProj c) : Ix.Cert.ownerOf a c = a := by
  unfold Ix.Cert.ownerOf
  cases hi : c.info with
  | dPrj p => exact absurd (Or.inl ⟨p, hi⟩) h
  | iPrj p => exact absurd (Or.inr (Or.inl ⟨p, hi⟩)) h
  | cPrj p => exact absurd (Or.inr (Or.inr (Or.inl ⟨p, hi⟩))) h
  | rPrj p => exact absurd (Or.inr (Or.inr (Or.inr ⟨p, hi⟩))) h
  | _ => rfl

/-- What `OrdinaryPayAdds` adds is either payload-reached or a projection beside a payload-reached
block (matching `Binding.payAdds_cases`). -/
theorem ordinaryPayAdds_cases {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hP : OrdinaryPayloadFacts calls bAddr t E₀) {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    {a : _root_.Address} (h : OrdinaryPayAdds t E₀ (ordinaryPay calls bAddr t) g a) :
    (OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g a ∧ ∃ c, recordOf E₀ a = some c) ∨
    (∃ B cB, OrdinaryPayReach t E₀ (ordinaryPay calls bAddr t) g B ∧ recordOf E₀ B = some cB ∧
      IsBlock cB ∧ ∃ p, recordOf E₀ a = some p ∧ IsProj p ∧ Ix.Cert.ownerOf a p = B ∧
      p.refs = #[] ∧ ConstAddrOf B cB a) := by
  rcases h with hr | ⟨B, cB, hB, hcB, ⟨ms, hms⟩, hca⟩
  · exact Or.inl ⟨hr, hP.record g hg6 hg a hr⟩
  · refine Or.inr ⟨B, cB, hB, hcB, ⟨ms, hms⟩, ?_⟩
    rcases hca with ⟨-, hst⟩ | ⟨ms', i, m, hms', hm, hx⟩
    · exact (standalone_not_block hst ⟨ms, hms⟩).elim
    · have e : ms' = ms := by rw [hms] at hms'; exact (Ixon.ConstantInfo.muts.inj hms').symm
      rw [e] at hm
      obtain ⟨h1, h2⟩ := hP.blockMembers g hg6 hg B cB ms hB hcB hms i m hm
      rcases hx with hx | ⟨ind, j, hind, hj, hx⟩
      · rw [hx]
        exact ⟨_, h1, memberProjection_isProj _ _ _, ownerOf_memberProjection _ _ _ _,
          by cases m <;> rfl, Or.inr ⟨ms, i, m, hms, hm, Or.inl rfl⟩⟩
      · rw [hx]
        exact ⟨_, h2 ind j hind hj, constructorProjection_isProj _ _ _,
          ownerOf_constructorProjection _ _ _ _, rfl,
          Or.inr ⟨ms, i, m, hms, hm, Or.inr ⟨ind, j, hind, hj, rfl⟩⟩⟩

/-- Case decomposition of `OrdinaryGroupAdds` (matching `Binding.groupAdds_cases`). -/
theorem ordinaryGroupAdds_cases {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hax : OrdinaryAxiomRolesDeclared t E₀) {g : Nat}
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    (hw : OrdinaryGroupWalked calls bAddr t E₀ g recs) {a : _root_.Address}
    (h : OrdinaryGroupAdds calls bAddr t E₀ g a) :
    (OrdinaryGroupReach t E₀ g a ∧ ∃ r ∈ recs, r.addr = a) ∨
    (∃ r ∈ recs, OrdinaryGroupReach t E₀ g r.addr ∧ IsBlock r.c ∧
      ∃ p, recordOf E₀ a = some p ∧ IsProj p ∧ Ix.Cert.ownerOf a p = r.addr ∧ p.refs = #[] ∧
        ConstAddrOf r.addr r.c a) ∨
    (∃ ro ∈ roleGroup g, ro ∈ standardAxioms ∧ t.addressOf? ro = some a ∧
      ∃ c ax, recordOf E₀ a = some c ∧ c.info = .axio ax ∧ ax.isUnsafe = false) ∨
    OrdinaryPayAdds t E₀ (ordinaryPay calls bAddr t) g a := by
  rcases h with (hr | ⟨B, cB, hB, hcB, ⟨ms, hms⟩, hca⟩ | ⟨ro, hro, hs, had⟩) | hpay
  · exact Or.inl ⟨hr, hr.listed hH hw⟩
  · obtain ⟨y, hy, hyB⟩ := hB.listed hH hw
    have hrec := topRec_recordOf_og hH y
    rw [hyB] at hrec
    have ec : cB = y.c := Option.some.inj (hcB.symm.trans hrec)
    rw [ec] at hms hca
    rw [← hyB] at hB hca
    refine Or.inr (Or.inl ⟨y, hy, hB, ⟨ms, hms⟩, ?_⟩)
    rcases hca with ⟨-, hst⟩ | ⟨ms', i, m, hms', hm, hx⟩
    · exact (standalone_not_block hst ⟨ms, hms⟩).elim
    · have e : ms' = ms := by rw [hms] at hms'; exact (Ixon.ConstantInfo.muts.inj hms').symm
      rw [e] at hm
      obtain ⟨h1, h2⟩ := topRec_block_members_og hS hH y hms hm
      rcases hx with hx | ⟨ind, j, hind, hj, hx⟩
      · rw [hx]
        exact ⟨_, h1, memberProjection_isProj _ _ _, ownerOf_memberProjection _ _ _ _,
          by cases m <;> rfl, Or.inr ⟨ms, i, m, hms, hm, Or.inl rfl⟩⟩
      · rw [hx]
        exact ⟨_, h2 ind j hind hj, constructorProjection_isProj _ _ _,
          ownerOf_constructorProjection _ _ _ _, rfl,
          Or.inr ⟨ms, i, m, hms, hm, Or.inr ⟨ind, j, hind, hj, rfl⟩⟩⟩
  · obtain ⟨c, ax, hc, hinfo, hsafe⟩ := hax ro hs a had
    exact Or.inr (Or.inr (Or.inl ⟨ro, hro, hs, had, c, ax, hc, hinfo, hsafe⟩))
  · exact Or.inr (Or.inr (Or.inr hpay))

/-- Every address in `OrdinaryStoredBelow` holds a record in `E₀`. -/
theorem ordinaryStoredBelow_record {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hb : OrdinaryBasisRowsLoaded E₀) (hax : OrdinaryAxiomRolesDeclared t E₀)
    (hP : OrdinaryPayloadFacts calls bAddr t E₀)
    (hws : ∀ k, k < 80 → ∃ recs, OrdinaryGroupWalked calls bAddr t E₀ k recs)
    {g : Nat} (hg : g ≤ 80) {x : _root_.Address}
    (h : OrdinaryStoredBelow calls bAddr t E₀ g x) : ∃ c, recordOf E₀ x = some c := by
  rcases h with hbas | ⟨k, hk6, hk, hadd⟩
  · obtain ⟨lc, hlc⟩ := Option.isSome_iff_exists.mp hbas
    obtain ⟨c, hmem, -⟩ := StoreInhabit.store_get?_inv hlc
    have h6 : recordOf (ordinaryGroupStore' calls bAddr t E₀ 6) x = some c := by
      rw [ordinaryGroupStore'_six]
      exact StoreInhabit.store_record_of_mem hmem
    exact ⟨c, ((ordinaryGroupStore'_recordOf hb (Nat.le_refl 6)).mp h6).2⟩
  · obtain ⟨recs, hw⟩ := hws k (by omega)
    rcases ordinaryGroupAdds_cases hS hH hax hw hadd with
      ⟨-, r, -, hra⟩ | ⟨-, -, -, -, p, hp, -⟩ | ⟨-, -, -, -, c, -, hc, -⟩ | hpay
    · rw [← hra]; exact ⟨r.c, topRec_recordOf_og hH r⟩
    · exact ⟨p, hp⟩
    · exact ⟨c, hc⟩
    · rcases ordinaryPayAdds_cases hP hk6 (by omega) hpay with
        ⟨-, hrec⟩ | ⟨-, -, -, -, -, p, hp, -⟩
      · exact hrec
      · exact ⟨p, hp⟩

/-- Every new projection record in `ordinaryGroupStore' (g + 1)` is at a canonical constant
address of its block, which is also held in `ordinaryGroupStore' (g + 1)`. -/
theorem ordinaryGroupStore'_projMember {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hb : OrdinaryBasisRowsLoaded E₀) (hax : OrdinaryAxiomRolesDeclared t E₀)
    (hP : OrdinaryPayloadFacts calls bAddr t E₀) {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    (hw : OrdinaryGroupWalked calls bAddr t E₀ g recs) :
    ∀ a c, GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
        (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a →
      recordOf (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a = some c → IsProj c →
      ∃ cb, recordOf (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) (Ix.Cert.ownerOf a c) = some cb ∧
        ConstAddrOf (Ix.Cert.ownerOf a c) cb a := by
  intro a c hnew hc hp
  have h6 : 6 ≤ g + 1 := Nat.le_succ_of_le hg6
  obtain ⟨-, -, hadd, -⟩ := ordinaryGroupStore'_new_iff hb hg6 hnew
  have hE : recordOf E₀ a = some c := ((ordinaryGroupStore'_recordOf hb h6).mp hc).2
  have hblock : OrdinaryGroupAdds calls bAddr t E₀ g (Ix.Cert.ownerOf a c) ∧
      ∃ cb, recordOf E₀ (Ix.Cert.ownerOf a c) = some cb ∧
        ConstAddrOf (Ix.Cert.ownerOf a c) cb a := by
    rcases ordinaryGroupAdds_cases hS hH hax hw hadd with
      ⟨hra, r, -, hra'⟩ | ⟨r, -, hrB, -, p, hp', -, hown, -, hca⟩ |
      ⟨-, -, -, -, c₂, ax, hc₂, hinfo, -⟩ | hpay
    · refine ⟨Or.inl (Or.inl (OrdinaryGroupReach.owner hra hE hp)), ?_⟩
      have hrec := topRec_recordOf_og hH r
      rw [hra'] at hrec
      have ec : c = r.c := Option.some.inj (hE.symm.trans hrec)
      have hpr : IsProj r.c := by rw [← ec]; exact hp
      have hpm := topRec_proj_member_og hS hH r hpr
      rw [hra', ← ec] at hpm
      exact hpm
    · have e : p = c := Option.some.inj (hp'.symm.trans hE)
      rw [e] at hown
      rw [hown]
      exact ⟨Or.inl (Or.inl hrB), r.c, topRec_recordOf_og hH r, hca⟩
    · exfalso
      have e : c₂ = c := Option.some.inj (hc₂.symm.trans hE)
      rw [e] at hinfo
      exact proj_not_axiom_og hp hinfo
    · rcases ordinaryPayAdds_cases hP hg6 hg hpay with
        ⟨hra, -⟩ | ⟨B, cB, hB, hcB, -, p, hp', -, hown, -, hca⟩
      · exact ⟨Or.inr (Or.inl (OrdinaryPayReach.owner hra hE hp)),
          hP.projMember g hg6 hg a c hra hE hp⟩
      · have e : p = c := Option.some.inj (hp'.symm.trans hE)
        rw [e] at hown
        rw [hown]
        exact ⟨Or.inr (Or.inl hB), cB, hcB, hca⟩
  obtain ⟨hro, cb, hcb, hca⟩ := hblock
  exact ⟨cb, (ordinaryGroupStore'_recordOf hb h6).mpr ⟨ordinaryStoredBelow_of_adds hg6 hro, hcb⟩, hca⟩

/-- Every used reference of a new record is held in `ordinaryGroupStore' (g + 1)`. -/
theorem ordinaryGroupStore'_used_held {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hb : OrdinaryBasisRowsLoaded E₀) (hbr : OrdinaryBasisRolesStored t)
    (hax : OrdinaryAxiomRolesDeclared t E₀) (hP : OrdinaryPayloadFacts calls bAddr t E₀)
    (hws : ∀ k, k < 80 → ∃ recs, OrdinaryGroupWalked calls bAddr t E₀ k recs)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    (hw : OrdinaryGroupWalked calls bAddr t E₀ g recs) :
    ∀ a x, GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
        (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a →
      UsedRef (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) a x →
      (recordOf (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) x).isSome = true := by
  intro a x hnew hused
  have h6 : 6 ≤ g + 1 := Nat.le_succ_of_le hg6
  obtain ⟨-, -, hadd, -⟩ := ordinaryGroupStore'_new_iff hb hg6 hnew
  obtain ⟨c, i, hc, hi, hx⟩ := hused
  have hE : recordOf E₀ a = some c := ((ordinaryGroupStore'_recordOf hb h6).mp hc).2
  have huE : UsedRef E₀ a x := ⟨c, i, hE, hi, hx⟩
  have hheld : ∀ y, OrdinaryStoredBelow calls bAddr t E₀ (g + 1) y →
      (recordOf (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) y).isSome = true := by
    intro y hy
    obtain ⟨cy, hcy⟩ := ordinaryStoredBelow_record hS hH hb hax hP hws (by omega) hy
    rw [(ordinaryGroupStore'_recordOf hb h6).mpr ⟨hy, hcy⟩]
    rfl
  by_cases hst : OrdinaryAlreadyStoredRole t g x
  · exact hheld x (ordinaryStoredBelow_succ (ordinaryStoredBelow_of_alreadyStored hbr hst))
  · apply hheld x
    apply ordinaryStoredBelow_of_adds hg6
    rcases ordinaryGroupAdds_cases hS hH hax hw hadd with
      ⟨hra, -⟩ | ⟨-, -, -, -, p, hp, -, -, hrefs, -⟩ | ⟨ro, hro, hs, had, -⟩ | hpay
    · exact Or.inl (Or.inl (OrdinaryGroupReach.ref hra huE hst))
    · exfalso
      have e : p = c := Option.some.inj (hp.symm.trans hE)
      rw [e] at hrefs; rw [hrefs] at hx; simp at hx
    · exact Or.inl (Or.inl (OrdinaryGroupReach.axiomRef hro hs had huE hst))
    · rcases ordinaryPayAdds_cases hP hg6 hg hpay with
        ⟨hra, -⟩ | ⟨-, -, -, -, -, p, hp, -, -, hrefs, -⟩
      · exact Or.inr (Or.inl (OrdinaryPayReach.ref hra huE hst))
      · exfalso
        have e : p = c := Option.some.inj (hp.symm.trans hE)
        rw [e] at hrefs; rw [hrefs] at hx; simp at hx

/-- `UsedClosed` step for `ordinaryGroupStore'`. -/
theorem ordinaryGroupStore'_usedClosed {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hb : OrdinaryBasisRowsLoaded E₀) (hbr : OrdinaryBasisRolesStored t)
    (hax : OrdinaryAxiomRolesDeclared t E₀) (hP : OrdinaryPayloadFacts calls bAddr t E₀)
    (hws : ∀ k, k < 80 → ∃ recs, OrdinaryGroupWalked calls bAddr t E₀ k recs)
    {g : Nat} (hg6 : 6 ≤ g) (hg : g < 80)
    {recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g)))}
    (hw : OrdinaryGroupWalked calls bAddr t E₀ g recs)
    (hprev : UsedClosed (ordinaryGroupStore' calls bAddr t E₀ g)) :
    UsedClosed (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) := by
  have h6 : 6 ≤ g + 1 := Nat.le_succ_of_le hg6
  have hmono : ∀ x cx, recordOf (ordinaryGroupStore' calls bAddr t E₀ g) x = some cx →
      recordOf (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) x = some cx := by
    intro x cx h
    obtain ⟨hs, hE⟩ := (ordinaryGroupStore'_recordOf hb hg6).mp h
    exact (ordinaryGroupStore'_recordOf hb h6).mpr ⟨ordinaryStoredBelow_succ hs, hE⟩
  have hmonoS : ∀ x, (recordOf (ordinaryGroupStore' calls bAddr t E₀ g) x).isSome = true →
      (recordOf (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) x).isSome = true := by
    intro x h
    obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp h
    rw [hmono x cx hcx]; rfl
  have hnewOf : ∀ x cx, recordOf (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) x = some cx →
      ¬ OrdinaryStoredBelow calls bAddr t E₀ g x →
      GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
        (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) x ∧
      OrdinaryGroupAdds calls bAddr t E₀ g x := by
    intro x cx hcx hold
    have hnew : GroupNew (ordinaryGroupStore' calls bAddr t E₀ g)
        (ordinaryGroupStore' calls bAddr t E₀ (g + 1)) x := by
      refine ⟨by rw [hcx]; rfl, ?_⟩
      cases hr : recordOf (ordinaryGroupStore' calls bAddr t E₀ g) x with
      | none => rfl
      | some _ => exact absurd ((ordinaryGroupStore'_recordOf hb hg6).mp hr).1 hold
    obtain ⟨-, -, hadd, -⟩ := ordinaryGroupStore'_new_iff hb hg6 hnew
    exact ⟨hnew, hadd⟩
  obtain ⟨hp1, hp2⟩ := hprev
  refine ⟨fun a c hc => ?_, fun B c ms hc hms i m hm => ?_⟩
  · have hE : recordOf E₀ a = some c := ((ordinaryGroupStore'_recordOf hb h6).mp hc).2
    by_cases hold : OrdinaryStoredBelow calls bAddr t E₀ g a
    · obtain ⟨ho, hu⟩ := hp1 a c ((ordinaryGroupStore'_recordOf hb hg6).mpr ⟨hold, hE⟩)
      exact ⟨hmonoS _ ho, fun i hi x hx => hmonoS _ (hu i hi x hx)⟩
    · obtain ⟨hnew, -⟩ := hnewOf a c hc hold
      refine ⟨?_, fun i hi x hx => ?_⟩
      · by_cases hpr : IsProj c
        · obtain ⟨cb, hcb, -⟩ := ordinaryGroupStore'_projMember hS hH hb hax hP hg6 hg hw a c hnew hc hpr
          rw [hcb]; rfl
        · rw [ownerOf_of_not_proj_og hpr, hc]; rfl
      · exact ordinaryGroupStore'_used_held hS hH hb hbr hax hP hws hg6 hg hw a x hnew ⟨c, i, hc, hi, hx⟩
  · have hE : recordOf E₀ B = some c := ((ordinaryGroupStore'_recordOf hb h6).mp hc).2
    by_cases hold : OrdinaryStoredBelow calls bAddr t E₀ g B
    · obtain ⟨h1, h2⟩ := hp2 B c ms ((ordinaryGroupStore'_recordOf hb hg6).mpr ⟨hold, hE⟩) hms i m hm
      exact ⟨hmono _ _ h1, fun ind hind j hj => hmono _ _ (h2 ind hind j hj)⟩
    · obtain ⟨-, hadd⟩ := hnewOf B c hc hold
      rcases ordinaryGroupAdds_cases hS hH hax hw hadd with
        ⟨hrB, r, -, hrB'⟩ | ⟨-, -, -, -, p, hp, hproj, -⟩ |
        ⟨-, -, -, -, c₂, ax, hc₂, hinfo, -⟩ | hpay
      · have hrec := topRec_recordOf_og hH r
        rw [hrB'] at hrec
        have ec : c = r.c := Option.some.inj (hE.symm.trans hrec)
        have hms' : r.c.info = .muts ms := by rw [← ec]; exact hms
        obtain ⟨h1, h2⟩ := topRec_block_members_og hS hH r hms' hm
        rw [hrB'] at h1 h2
        have hca1 : OrdinaryGroupAdds calls bAddr t E₀ g (memberAddr B i m) :=
          Or.inl (Or.inr (Or.inl ⟨B, c, hrB, hE, ⟨ms, hms⟩, Or.inr ⟨ms, i, m, hms, hm, Or.inl rfl⟩⟩))
        refine ⟨(ordinaryGroupStore'_recordOf hb h6).mpr ⟨ordinaryStoredBelow_of_adds hg6 hca1, h1⟩,
          fun ind hind j hj => ?_⟩
        have hca2 : OrdinaryGroupAdds calls bAddr t E₀ g (ctorAddr B i j) :=
          Or.inl (Or.inr (Or.inl ⟨B, c, hrB, hE, ⟨ms, hms⟩,
            Or.inr ⟨ms, i, m, hms, hm, Or.inr ⟨ind, j, hind, hj, rfl⟩⟩⟩))
        exact (ordinaryGroupStore'_recordOf hb h6).mpr ⟨ordinaryStoredBelow_of_adds hg6 hca2, h2 ind j hind hj⟩
      · exfalso
        have e : p = c := Option.some.inj (hp.symm.trans hE)
        rw [e] at hproj; exact proj_not_block hproj ⟨ms, hms⟩
      · exfalso
        have e : c₂ = c := Option.some.inj (hc₂.symm.trans hE)
        rw [e] at hinfo; rw [hinfo] at hms; cases hms
      · rcases ordinaryPayAdds_cases hP hg6 hg hpay with
          ⟨hrB, -⟩ | ⟨-, -, -, -, -, p, hp, hproj, -⟩
        · obtain ⟨h1, h2⟩ := hP.blockMembers g hg6 hg B c ms hrB hE hms i m hm
          have hca1 : OrdinaryGroupAdds calls bAddr t E₀ g (memberAddr B i m) :=
            Or.inr (Or.inr ⟨B, c, hrB, hE, ⟨ms, hms⟩, Or.inr ⟨ms, i, m, hms, hm, Or.inl rfl⟩⟩)
          refine ⟨(ordinaryGroupStore'_recordOf hb h6).mpr ⟨ordinaryStoredBelow_of_adds hg6 hca1, h1⟩,
            fun ind hind j hj => ?_⟩
          have hca2 : OrdinaryGroupAdds calls bAddr t E₀ g (ctorAddr B i j) :=
            Or.inr (Or.inr ⟨B, c, hrB, hE, ⟨ms, hms⟩,
              Or.inr ⟨ms, i, m, hms, hm, Or.inr ⟨ind, j, hind, hj, rfl⟩⟩⟩)
          exact (ordinaryGroupStore'_recordOf hb h6).mpr ⟨ordinaryStoredBelow_of_adds hg6 hca2, h2 ind j hind hj⟩
        · exfalso
          have e : p = c := Option.some.inj (hp.symm.trans hE)
          rw [e] at hproj; exact proj_not_block hproj ⟨ms, hms⟩

/-- Every store `ordinaryGroupStore' calls bAddr t E₀ g` (`6 ≤ g ≤ 80`) is `UsedClosed`. -/
theorem ordinaryGroupStore'_usedClosed_all {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env}
    (hS : LoadedReads.RunStore calls E₀) (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hb : OrdinaryBasisRowsLoaded E₀) (hbr : OrdinaryBasisRolesStored t)
    (hax : OrdinaryAxiomRolesDeclared t E₀) (hP : OrdinaryPayloadFacts calls bAddr t E₀)
    (hws : ∀ k, k < 80 → ∃ recs, OrdinaryGroupWalked calls bAddr t E₀ k recs) :
    ∀ g, 6 ≤ g → g ≤ 80 → UsedClosed (ordinaryGroupStore' calls bAddr t E₀ g) := by
  intro g
  induction g with
  | zero => intro hg; omega
  | succ n ih =>
    intro hg6 hg80
    by_cases h6 : n + 1 = 6
    · rw [h6, ordinaryGroupStore'_six]
      exact StoreInhabit.store_usedClosed
    · obtain ⟨recs, hw⟩ := hws n (by omega)
      exact ordinaryGroupStore'_usedClosed hS hH hb hbr hax hP hws (by omega) (by omega) hw
        (ih (by omega) (by omega))

/-! ## Section 2: Store, lookup, and `OrdinaryFacts.whole` preservation helpers -/

/-- The closure store of group `g`: every record of `R'` except new role-unit records of group `g`,
with all blobs of `R'`. -/
noncomputable def closureStoreOf (t : RoleTable) (g : Nat) (R R' : Ixon.Env) : Ixon.Env :=
  ordinaryRecordsAt R' (fun a => ¬ (GroupRoleUnitAt t g a ∧ GroupNew R R' a))

private theorem recordOf_of_storeLe {R₁ R₂ : Ixon.Env} (hle : GroupStoreLe R₁ R₂)
    {a : _root_.Address} {c : Ixon.Constant} (h : recordOf R₁ a = some c) :
    recordOf R₂ a = some c := by
  unfold recordOf at h ⊢
  cases hg : R₁.consts.get? a with
  | none => rw [hg] at h; cases h
  | some lc => rw [hg] at h; rw [hle.1 a lc hg]; exact h

private theorem closureStoreOf_le_left {t : RoleTable} {g : Nat} {R R' : Ixon.Env}
    (hle : GroupStoreLe R R') : GroupStoreLe R (closureStoreOf t g R R') := by
  constructor
  · intro a lc h
    refine ordinaryRecordsAt_consts_g.mpr ⟨?_, hle.1 a lc h⟩
    rintro ⟨-, hsome, hnone⟩
    have h1 : recordOf R' a = none := by
      unfold recordOf at hnone ⊢
      rw [hle.1 a lc h]
      rw [h] at hnone
      exact hnone
    rw [h1] at hsome
    cases hsome
  · intro a b h
    exact hle.2 a b h

private theorem closureStoreOf_le_right {t : RoleTable} {g : Nat} {R R' : Ixon.Env} :
    GroupStoreLe (closureStoreOf t g R R') R' :=
  ⟨fun _ _ h => (ordinaryRecordsAt_consts_g.mp h).2, fun _ _ h => h⟩

private theorem storesAgree_of_storeLe {R₁ R₂ E : Ixon.Env} (hle : GroupStoreLe R₁ R₂)
    (hagree : StoresAgree R₂ E) : StoresAgree R₁ E :=
  ⟨fun x c c' hE h1 => hagree.1 x c c' hE (recordOf_of_storeLe hle h1),
   fun x b b' hE h1 => hagree.2 x b b' hE (hle.2 x b' h1)⟩

private theorem exprReader_mono_g {t : RoleTable} {blob blob' : _root_.Address → Option ByteArray}
    (hb : ∀ x b, blob x = some b → blob' x = some b)
    {src : Ixon.Constant} {param : Nat → LevelParam}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    {e : Ixon.Expr} {v : Ix.Kernel.Reader.CExpr .anon}
    (h : (exprReader t blob src param self).read e = .ok v) :
    (exprReader t blob' src param self).read e = .ok v :=
  Ix.Cert.RecordTransfer.read_le
    (cx := readCtx t blob) (cx' := readCtx t blob')
    ⟨fun _ _ _ hk => hk, fun a _ b hbl => hb a b hbl⟩
    param self e h

private theorem recReads_mono_g {t : RoleTable} {store store' : Ix.Kernel.Reader.Store}
    {blob blob' : _root_.Address → Option ByteArray}
    (hs : ∀ x c, store x = some c → store' x = some c)
    (hb : ∀ x b, blob x = some b → blob' x = some b)
    {src : Ixon.Constant}
    {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
    {name : Key .anon} {rc : Ixon.Recursor} {ci₀ : ConstantInfo .anon}
    (hrr : RecReads t store blob src self name rc ci₀) :
    RecReads t store' blob' src self name rc ci₀ := by
  have hmem : ∀ {a c B cb ms i m}, MemberAt store a c B cb ms i m →
      MemberAt store' a c B cb ms i m := fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨hs _ _ h1, h2, h3, h4, h5, h6⟩
  have hindK : ∀ {k B i ind}, IndKeyAt t store k B i ind → IndKeyAt t store' k B i ind :=
    fun ⟨a, c, p, cb, ms, h1, h2, h3, h4, h5, h6⟩ =>
      ⟨a, c, p, cb, ms, h1, hs _ _ h2, h3, h4, h5, hmem h6⟩
  obtain ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hrr
  refine ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules, exprReader_mono_g hb h1, h2,
    hindK h3, h4, hindK h5, h6, exprReader_mono_g hb h7, h8, ?_, h10⟩
  exact List.Forall₂.imp (fun _ _ ⟨rhs, r1, r2⟩ => ⟨rhs, exprReader_mono_g hb r1, r2⟩) h9

private theorem readsIn_mono_g {t : RoleTable} {store store' : Ix.Kernel.Reader.Store}
    {blob blob' : _root_.Address → Option ByteArray}
    (hs : ∀ x c, store x = some c → store' x = some c)
    (hb : ∀ x b, blob x = some b → blob' x = some b) {a : _root_.Address}
    {ci₀ : ConstantInfo .anon} (h : ReadsIn t store blob a ci₀) :
    ReadsIn t store' blob' a ci₀ := by
  have hmem : ∀ {a c B cb ms i m}, MemberAt store a c B cb ms i m →
      MemberAt store' a c B cb ms i m := fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨hs _ _ h1, h2, h3, h4, h5, h6⟩
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hs _ _ hc, ?_⟩
  generalize c.info = info at h ⊢
  cases info with
  | defn d =>
    obtain ⟨h1, ty, val, r1, r2, r3⟩ := h
    exact ⟨h1, ty, val, exprReader_mono_g hb r1, exprReader_mono_g hb r2, r3⟩
  | axio ax =>
    obtain ⟨h1, h0, ty, r1, r2⟩ := h
    exact ⟨h1, h0, ty, exprReader_mono_g hb r1, r2⟩
  | quot q =>
    obtain ⟨ty, r1, r2, r3⟩ := h
    exact ⟨ty, exprReader_mono_g hb r1, r2, r3⟩
  | recr rc =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, recReads_mono_g hs hb h2⟩
  | dPrj p =>
    obtain ⟨cb, ms, d, hm, ty, val, r1, r2, r3⟩ := h
    exact ⟨cb, ms, d, hmem hm, ty, val, exprReader_mono_g hb r1, exprReader_mono_g hb r2, r3⟩
  | iPrj p =>
    obtain ⟨cb, ms, ind, hm, ty, caps, r1, r2⟩ := h
    exact ⟨cb, ms, ind, hmem hm, ty, caps, exprReader_mono_g hb r1, r2⟩
  | cPrj p =>
    obtain ⟨cb, ms, ind, ct, h1, h2, h3, h4, h5, h6, h7, h8, ty, r1, r2⟩ := h
    exact ⟨cb, ms, ind, ct, hs _ _ h1, h2, h3, h4, h5, h6, h7, h8, ty, exprReader_mono_g hb r1, r2⟩
  | rPrj p =>
    obtain ⟨cb, ms, rc, hm, hr⟩ := h
    exact ⟨cb, ms, rc, hmem hm, recReads_mono_g hs hb hr⟩
  | muts ms => exact False.elim h

private theorem keptIn_of_storeLe {t : RoleTable} {R₁ R₂ : Ixon.Env}
    (hle : GroupStoreLe R₁ R₂) {a : _root_.Address} {ci : ConstantInfo .anon}
    (h : KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci) :
    KeptIn t (recordOf R₂) (fun x => R₂.blobs.get? x) a ci := by
  obtain ⟨hax, ci₀, hr, hst⟩ := h
  refine ⟨fun c ax hc hinfo => ?_, ci₀,
    readsIn_mono_g (fun _ _ => recordOf_of_storeLe hle) (fun _ _ => hle.2 _ _) hr, hst⟩
  obtain ⟨c₁, hc₁, -⟩ := hr
  have h2 := recordOf_of_storeLe hle hc₁
  rw [h2] at hc
  have e : c₁ = c := Option.some.inj hc
  subst e
  exact hax c₁ ax hc₁ hinfo

private theorem find_of_mem_nodup_g {env : Env .anon} (hnd : (env.consts.map (·.name)).Nodup)
    {ci : ConstantInfo .anon} (h : ci ∈ env.consts) : env.find? ci.name = some ci := by
  obtain ⟨consts⟩ := env
  unfold Env.find?
  dsimp only at hnd h ⊢
  induction consts with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · simp
    · have hne : (a.name == ci.name) = false := by
        cases hb : (a.name == ci.name) with
        | false => rfl
        | true =>
          exact absurd (List.mem_map.mpr ⟨ci, h', (beq_iff_eq.mp hb).symm⟩) hnd.1
      rw [hne]
      exact ih hnd.2 h'

private theorem find_of_ext_g {env env' : Env .anon}
    (hext : ∀ ci ∈ env.consts, ci ∈ env'.consts)
    (hnd' : (env'.consts.map (·.name)).Nodup)
    {k : Key .anon} {ci : ConstantInfo .anon} (hf : env.find? k = some ci) :
    env'.find? k = some ci := by
  have hmem : ci ∈ env'.consts := hext ci (Env.find?_mem hf)
  have hname : ci.name = k := Env.find?_name hf
  rw [← hname]
  exact find_of_mem_nodup_g hnd' hmem

private theorem eq_of_name_eq_g {l : List (ConstantInfo .anon)} (hnd : (l.map (·.name)).Nodup)
    {c₁ c₂ : ConstantInfo .anon} (h1 : c₁ ∈ l) (h2 : c₂ ∈ l) (he : c₁.name = c₂.name) :
    c₁ = c₂ := by
  induction l with
  | nil => cases h1
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨c₂, h2', he.symm⟩) hnd.1
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact absurd (List.mem_map.mpr ⟨c₁, h1', he⟩) hnd.1
      · exact ih hnd.2 h1' h2'

private theorem keyOf_nonAux_g (t : RoleTable) (a : _root_.Address) (k : Key .anon)
    (s : Ix.Kernel.Derived) : keyOf t a ≠ .aux k s := by
  unfold keyOf
  cases t.bound.find? (fun x => x.2 == a) <;> intro he <;> cases he

private theorem projInfo_of_aux_g {ci : ConstantInfo .anon} (haux : ∃ k s, ci.name = .aux k s)
    (hkeep : isModelAux ci = false) : ∃ tbl, ci = .projInfo tbl := by
  obtain ⟨k, s, haux⟩ := haux
  cases ci with
  | projInfo tbl => exact ⟨tbl, rfl⟩
  | _ =>
    unfold isModelAux at hkeep
    rw [haux] at hkeep
    cases hkeep

private theorem storedAt_of_find_g {t : RoleTable} {env : Env .anon} {x : _root_.Address}
    {ci : ConstantInfo .anon} (h : env.find? (keyOf t x) = some ci) : StoredAt t env x :=
  ⟨ci, Env.find?_mem h, Env.find?_name h⟩

private theorem find_isSome_of_storedAt_g {t : RoleTable} {env : Env .anon} {x : _root_.Address}
    (h : StoredAt t env x) : (env.find? (keyOf t x)).isSome = true := by
  obtain ⟨ci, hci, hname⟩ := h
  unfold Env.find?
  exact List.find?_isSome.mpr ⟨ci, hci, by simpa using hname⟩

private theorem find_none_of_not_storedAt_g {t : RoleTable} {env : Env .anon} {x : _root_.Address}
    (h : ¬ StoredAt t env x) : env.find? (keyOf t x) = none := by
  cases hf : env.find? (keyOf t x) with
  | none => rfl
  | some ci => exact absurd (storedAt_of_find_g hf) h

private theorem blockStored_mono {t : RoleTable} {env env' : Env .anon}
    (hext : ∀ ci ∈ env.consts, ci ∈ env'.consts)
    (hnd' : (env'.consts.map (·.name)).Nodup)
    {B : _root_.Address} {ms : Array Ixon.MutConst}
    (hb : BlockStored t env B ms) : BlockStored t env' B ms := by
  intro i m hm
  obtain ⟨h1, h2⟩ := hb i m hm
  refine ⟨?_, fun ind j hind hj => ?_⟩
  · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h1
    rw [find_of_ext_g hext hnd' hci]
    rfl
  · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (h2 ind j hind hj)
    rw [find_of_ext_g hext hnd' hci]
    rfl

private theorem ownerOf_standalone {a : _root_.Address} {c : Ixon.Constant}
    (hs : Standalone c) : Ix.Cert.ownerOf a c = a := by
  rcases hs with ⟨d, h⟩ | ⟨rc, h⟩ | ⟨ax, h⟩ | ⟨q, h⟩ <;>
    simp [Ix.Cert.ownerOf, h]

private theorem readsIn_name_g {t : RoleTable} {store : Ix.Kernel.Reader.Store}
    {blob : _root_.Address → Option ByteArray} {a : _root_.Address} {ci₀ : ConstantInfo .anon}
    (h : ReadsIn t store blob a ci₀) : ci₀.name = keyOf t a := by
  have hdefn : ∀ {mr name d ci₀}, DefnReads mr name d ci₀ → ci₀.name = name := by
    intro mr name d ci₀ hdef
    obtain ⟨ty, val, -, -, hs⟩ := hdef
    generalize d.kind = kind at hs
    cases kind with
    | defn => obtain ⟨_, rfl⟩ := hs; rfl
    | thm => cases hs; rfl
    | opaq => cases hs; rfl
  have hrec : ∀ {src self name rc ci₀}, RecReads t store blob src self name rc ci₀ →
      ci₀.name = name := by
    intro src self name rc ci₀ hrr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ := hrr
    subst e; rfl
  have hquotPin : ∀ k : Ix.QuotKind,
      ((Ix.Kernel.BasisKind.quotK.declsA : List (ConstantInfo .anon))[(quotSlot k).slot]?).map
        (·.name) =
      some ((Ix.Kernel.BasisKind.quotK.decls (md := .anon)).getD (quotSlot k).slot
        (.axiomInfo default)).toConstantVal.name := by
    intro k; cases k <;> rfl
  obtain ⟨c, -, h⟩ := h
  generalize c.info = info at h
  cases info with
  | defn d => exact hdefn h.2
  | axio ax => obtain ⟨-, -, ty, -, e⟩ := h; subst e; rfl
  | quot q =>
    obtain ⟨ty, -, hpin, hget⟩ := h
    have hc := congrArg Ix.Kernel.ConstantVal.name (of_decide_eq_true hpin)
    have hp := hquotPin q.kind
    rw [hget] at hp
    exact (Option.some.inj hp).trans hc.symm
  | recr rc => exact hrec h.2
  | dPrj p => obtain ⟨_, _, _, _, hr⟩ := h; exact hdefn hr
  | iPrj p => obtain ⟨_, _, _, _, _, _, -, e⟩ := h; subst e; rfl
  | cPrj p => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, e⟩ := h; subst e; rfl
  | rPrj p => obtain ⟨_, _, _, _, hr⟩ := h; exact hrec hr
  | muts ms => exact False.elim h

private theorem storedAs_name_g {ci ci₀ : ConstantInfo .anon} (h : StoredAs ci ci₀) :
    ci.name = ci₀.name := by
  cases ci <;> cases ci₀ <;> first | exact h.2.elim | exact h.1.1

private theorem exists_list_of_records_g (E₀ : Ixon.Env) (P : _root_.Address → Prop)
    (h : ∀ a, P a → ∃ c, recordOf E₀ a = some c) :
    ∃ us : List _root_.Address, ∀ a, a ∈ us ↔ P a := by
  have : DecidablePred P := fun a => Classical.propDecidable (P a)
  refine ⟨(E₀.consts.toList.map (·.1)).filter (fun a => decide (P a)), fun a => ?_⟩
  rw [List.mem_filter]
  constructor
  · intro h'; exact of_decide_eq_true h'.2
  · intro h'
    obtain ⟨c, hc⟩ := h a h'
    unfold recordOf at hc
    cases hl : E₀.consts.get? a with
    | none => rw [hl] at hc; cases hc
    | some lc =>
      have hmem : (a, lc) ∈ E₀.consts.toList := by
        refine Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_
        rw [← Std.HashMap.get?_eq_getElem?]
        exact hl
      exact ⟨List.mem_map.mpr ⟨(a, lc), hmem, rfl⟩, decide_eq_true h'⟩

/-- Preserves `OrdinaryFacts.whole` across any step adding `new` constants that completely cover
each unit `D` (`A`, or `A` and `rb`) whose constant addresses `new` introduces. -/
theorem whole_preserve_of_units {t : RoleTable} {R₁ : Ixon.Env} {env : Env .anon}
    {new : List (ConstantInfo .anon)}
    (ht : t.check = .ok ())
    (hclosed : UsedClosed R₁)
    (hnd' : ((⟨new ++ env.consts⟩ : Env .anon).consts.map (·.name)).Nodup)
    (hwhole : ∀ (E : Ixon.Env), StoresAgree R₁ E →
      ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (env.find? (keyOf t a)).isSome = true → recordOf E a = some c →
        Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t env B ms)
    (hcover : ∀ ci ∈ new,
      (∃ D cd x, recordOf R₁ D = some cd ∧ ConstAddrOf D cd x ∧ ci.name = keyOf t x ∧
        ∀ y, ConstAddrOf D cd y → ∃ ci' ∈ new, ci'.name = keyOf t y) ∨
      ∃ k s, ci.name = .aux k s) :
    ∀ (E : Ixon.Env), StoresAgree R₁ E →
      ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        ((⟨new ++ env.consts⟩ : Env .anon).find? (keyOf t a)).isSome = true →
        recordOf E a = some c → Ix.Cert.ownerOf a c = B → B ≠ a →
        recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t ⟨new ++ env.consts⟩ B ms := by
  intro E hagree a B c cb ms hst hrec hown hne hrecB hms
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hst
  have hmem := Env.find?_mem hci
  have hname := Env.find?_name hci
  rcases List.mem_append.mp hmem with hnew | hold
  · rcases hcover ci hnew with ⟨D, cd, x, hD, hDx, hciName, hall⟩ | ⟨k, s, haux⟩
    · have hkeyEq : keyOf t a = keyOf t x := hname.symm.trans hciName
      have hax : a = x := Assembly.keyOf_injective ht hkeyEq
      subst hax
      rcases hDx with ⟨rfl, hsa⟩ | ⟨msD, iD, mD, hmsD, hmD, hxmD⟩
      · have hceq : c = cd := hagree.1 a c cd hrec hD
        subst hceq
        exact absurd (hown.symm.trans (ownerOf_standalone hsa)) hne
      · obtain ⟨hmemR, hctorR⟩ := hclosed.2 D cd msD hD hmsD iD mD hmD
        have hDB : D = B := by
          rcases hxmD with rfl | ⟨ind, j, hind, hj, rfl⟩
          · have hceq : c = memberProjection D iD mD := hagree.1 _ c _ hrec hmemR
            rw [← hown, hceq, ownerOf_memberProjection]
          · have hceq : c = constructorProjection D iD j :=
              hagree.1 _ c _ hrec (hctorR ind hind j hj)
            rw [← hown, hceq, ownerOf_constructorProjection]
        subst hDB
        have hcbEq : cb = cd := hagree.1 D cb cd hrecB hD
        subst hcbEq
        have hmsEq : ms = msD := Ixon.ConstantInfo.muts.inj (hms.symm.trans hmsD)
        subst hmsEq
        intro i m hm
        refine ⟨?_, fun ind j hind hj => ?_⟩
        · obtain ⟨ci', hci', hname'⟩ :=
            hall (memberAddr D i m) (Or.inr ⟨ms, i, m, hms, hm, Or.inl rfl⟩)
          exact find_isSome_of_storedAt_g ⟨ci', List.mem_append_left _ hci', hname'⟩
        · obtain ⟨ci', hci', hname'⟩ :=
            hall (ctorAddr D i j) (Or.inr ⟨ms, i, m, hms, hm, Or.inr ⟨ind, j, hind, hj, rfl⟩⟩)
          exact find_isSome_of_storedAt_g ⟨ci', List.mem_append_left _ hci', hname'⟩
    · exact absurd (hname.symm.trans haux) (keyOf_nonAux_g t a k s)
  · have hstOld : (env.find? (keyOf t a)).isSome = true :=
      find_isSome_of_storedAt_g ⟨ci, hold, hname⟩
    exact blockStored_mono (fun _ h => List.mem_append_right _ h) hnd'
      (hwhole E hagree a B c cb ms hstOld hrec hown hne hrecB hms)

private theorem storedOrdinaryFamilyRecs_mono {t : RoleTable} {R R' : Ixon.Env}
    {env env' : Env .anon} {B rb : _root_.Address} {cb crb : Ixon.Constant}
    (hle : GroupStoreLe R R')
    (hext : ∀ ci ∈ env.consts, ci ∈ env'.consts)
    (hnd' : (env'.consts.map (·.name)).Nodup)
    (h : StoredOrdinaryFamilyRecs t R env B cb rb crb) :
    StoredOrdinaryFamilyRecs t R' env' B cb rb crb where
  member ms rs k rc hcb hcrb hk := by
    obtain ⟨cv, mI, rP, rules₀, cv', rules', hk64, hrr, hfind, hnm, hlps, hst, hload,
      hnoment, hpar, hmot, ⟨Bm, im, cbm, msm, indm, D, lvls, him, hmemR, hBmR, hmsm, hmim, hdom, hfn, hind⟩,
      hstrip⟩ := h.member ms rs k rc hcb hcrb hk
    refine ⟨cv, mI, rP, rules₀, cv', rules', hk64,
      recReads_mono_g (fun _ _ => recordOf_of_storeLe hle) (fun _ _ => hle.2 _ _) hrr,
      find_of_ext_g hext hnd' hfind, hnm, hlps, hst, hload, hnoment, hpar, hmot,
      ⟨Bm, im, cbm, msm, indm, D, lvls, him,
        recordOf_of_storeLe hle hmemR, recordOf_of_storeLe hle hBmR, hmsm, hmim, hdom, hfn, hind⟩,
      hstrip⟩
  lvls ms rs hcb hcrb := by
    obtain ⟨off, helim, hlv⟩ := h.lvls ms rs hcb hcrb
    exact ⟨off, helim.grow (fun _ _ => recordOf_of_storeLe hle) (fun _ _ => hle.2 _ _), hlv⟩

private theorem blockRoute_ne_true_of_recrs {R : Ixon.Env} {rb : _root_.Address}
    {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    (hrb : recordOf R rb = some crb) (hmuts : crb.info = .muts rs)
    (hrecrs : ∀ m ∈ rs.toList, ∃ r, m = .recr r) :
    Route.blockRoute R rb ≠ some true := by
  intro htr
  unfold Route.blockRoute at htr
  rw [hrb] at htr
  simp only [Option.bind_some, Route.recordRoute, hmuts, Route.mutsRoute] at htr
  have hfilt : rs.toList.filter Core.Specs.Callees.isIndc = [] := by
    rw [List.filter_eq_nil_iff]
    intro m hm
    obtain ⟨r, rfl⟩ := hrecrs m hm
    intro h; cases h
  rw [hfilt] at htr
  cases htr

private theorem blockRoute_ne_true_of_not_muts {R : Ixon.Env} {a : _root_.Address}
    {c : Ixon.Constant} (ha : recordOf R a = some c) (hnb : ∀ ms, c.info ≠ .muts ms) :
    Route.blockRoute R a ≠ some true := by
  intro htr
  unfold Route.blockRoute at htr
  rw [ha] at htr
  simp only [Option.bind_some] at htr
  rw [Route.recordRoute_of_not_muts hnb] at htr
  cases htr

private theorem storedOrdinaryFamilies_lift {t : RoleTable} {R R' : Ixon.Env}
    {env env' : Env .anon} {famOf : _root_.Address → Option _root_.Address}
    (hle : GroupStoreLe R R') (hclosed' : UsedClosed R')
    (hext : ∀ ci ∈ env.consts, ci ∈ env'.consts)
    (hnd' : (env'.consts.map (·.name)).Nodup)
    (hsf : StoredOrdinaryFamilies t R env famOf)
    (hselect : ∀ B cb, recordOf R' B = some cb → Route.blockRoute R' B = some true →
      (∀ x, ConstAddrOf B cb x → StoredAt t env' x) → ∃ rb, famOf B = some rb) :
    StoredOrdinaryFamilies t R' env' famOf where
  selected := hselect
  family B rb hfb := by
    obtain ⟨cb, ms, crb, rs, flat, hfam⟩ := hsf.family B rb hfb
    exact ⟨cb, ms, crb, rs, flat,
      Binding.familyOfBlock_of_closed hclosed'
        (recordOf_of_storeLe hle hfam.block.record)
        (recordOf_of_storeLe hle hfam.record.record) hfam⟩
  blockStored B rb cb hfb hB x hx := by
    obtain ⟨cb₀, _, _, _, _, hfam⟩ := hsf.family B rb hfb
    have e : cb₀ = cb := Option.some.inj ((recordOf_of_storeLe hle hfam.block.record).symm.trans hB)
    subst e
    obtain ⟨ci, hci, hname⟩ := hsf.blockStored B rb cb₀ hfb hfam.block.record x hx
    exact ⟨ci, hext ci hci, hname⟩
  recStored B rb crb hfb hrb x hx := by
    obtain ⟨_, _, crb₀, _, _, hfam⟩ := hsf.family B rb hfb
    have e : crb₀ = crb := Option.some.inj ((recordOf_of_storeLe hle hfam.record.record).symm.trans hrb)
    subst e
    obtain ⟨ci, hci, hname⟩ := hsf.recStored B rb crb₀ hfb hfam.record.record x hx
    exact ⟨ci, hext ci hci, hname⟩
  flat B rb hfb := by
    obtain ⟨cb, crb, ms, rs, es, off, hfam, hrf, hbd⟩ := hsf.flat B rb hfb
    exact ⟨cb, crb, ms, rs, es, off,
      Binding.familyOfBlock_of_closed hclosed'
        (recordOf_of_storeLe hle hfam.block.record)
        (recordOf_of_storeLe hle hfam.record.record) hfam,
      hrf.of_blobs (fun _ _ => hle.2 _ _),
      Binding.FamilyFlat.blockDerivedFlat_grow (fun _ _ => recordOf_of_storeLe hle)
        (fun _ _ => hle.2 _ _) hbd⟩
  form B rb hfb :=
    (hsf.form B rb hfb).grow (fun _ _ => recordOf_of_storeLe hle) (fun _ _ => hle.2 _ _)
  recs B rb cb crb hfb hB hrb := by
    obtain ⟨cb₀, _, crb₀, _, _, hfam⟩ := hsf.family B rb hfb
    have eB : cb₀ = cb := Option.some.inj ((recordOf_of_storeLe hle hfam.block.record).symm.trans hB)
    have eR : crb₀ = crb := Option.some.inj ((recordOf_of_storeLe hle hfam.record.record).symm.trans hrb)
    subst eB; subst eR
    exact storedOrdinaryFamilyRecs_mono hle hext hnd'
      (hsf.recs B rb cb₀ crb₀ hfb hfam.block.record hfam.record.record)

/-- Extension of `UniformFamilyStep` that additionally witnesses the model-free stored-family
invariants (`FamilyOfBlock`, `RecordFlat`, `BlockDerivedFlat`, `RFormS`, `StoredOrdinaryFamilyRecs`)
for the newly installed `(A, rb)` family in `R₁`. -/
def UniformFamilyStepStored (t : RoleTable) (env₀ : Env .anon) (E₀ R₁ : Ixon.Env)
    (A : _root_.Address) (c : Ixon.Constant)
    (rb : _root_.Address) (crb : Ixon.Constant) : Prop :=
  ∀ env : Env .anon,
    (∀ ci ∈ env₀.consts, ci ∈ env.consts) →
    UniformEnvInv.{u} t env →
    (∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
      (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
        ¬ NeedOk E₀ x) →
    (∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none) →
    (∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none) →
    ∃ new : List (ConstantInfo .anon),
      (new.map (·.name)).Nodup ∧
      (∀ ci ∈ new, env.find? ci.name = none) ∧
      UniformEnvInv.{u} t ⟨new ++ env.consts⟩ ∧
      (∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) →
        ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) ∧
      (∀ ci ∈ new,
        (∃ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ∧ ci.name = keyOf t x) ∨
        ∃ k s, ci.name = .aux k s) ∧
      (∃ (ms rs : Array Ixon.MutConst) (es : List Binding.FamilyFlat.FlatEntry) (off : Nat),
        Binding.FamilyOf.FamilyOfBlock R₁ A c ms rb crb rs
          (es.map Binding.FamilyFlat.FlatEntry.addr) ∧
        Binding.FamilyFlat.RecordFlat t R₁ rb crb rs es ∧
        Binding.FamilyFlat.BlockDerivedFlat t R₁ A off es ∧
        Binding.FamilyRecon.RFormS t R₁ A rb ∧
        StoredOrdinaryFamilyRecs t R₁ ⟨new ++ env.consts⟩ A c rb crb)

/-! ## Section 3: Group closure fold (`OrdinaryGroupGraph` & `ordinary_group_closure_fold`) -/

/-- A unit of group `g`'s closure fold: a new non-role-unit record in `R₁` not claimed as any
block's family record, in Lean's logic and of a steppable unit kind, with at least one unstored
constant address. -/
def OrdinaryGroupUnit (t : RoleTable) (env : Env .anon) (R R₁ : Ixon.Env)
    (fam : _root_.Address → Option _root_.Address) (A : _root_.Address) : Prop :=
  GroupNew R R₁ A ∧ Unclaimed fam A ∧ ∃ c, recordOf R₁ A = some c ∧ InLogic c ∧ UnitKind c ∧
    ∃ x, ConstAddrOf A c x ∧ ¬ StoredAt t env x

/-- Model-free, channel-7-free closure graph for group `g` (`6 ≤ g < 80`) over `R := Rs g`,
`R' := Rs (g + 1)`, and `R₁ := closureStoreOf t g R R'`. Mirrors `OrdinaryFamGraph` + `TopGraph`
for the binding half. -/
structure OrdinaryGroupGraph (t : RoleTable) (env : Env .anon) (E₀ R R' R₁ : Ixon.Env) (g : Nat)
    (rank : _root_.Address → Nat) (fam twin : _root_.Address → Option _root_.Address) : Prop where
  usedClosed : UsedClosed R'
  usedClosed₁ : UsedClosed R₁
  readsDownE : ∀ x ci₀, (recordOf R₁ x).isSome = true → Reads t E₀ x ci₀ → Reads t R₁ x ci₀
  readsDownR : ∀ x ci₀, (recordOf R x).isSome = true → Reads t R₁ x ci₀ → Reads t R x ci₀
  newInLogic : ∀ A c, GroupNew R R₁ A → recordOf R₁ A = some c → InLogic c
  newNotAxiom : ∀ A c ax, GroupNew R R₁ A → recordOf R₁ A = some c → c.info = .axio ax → False
  newNotQuot : ∀ A c q, GroupNew R R₁ A → recordOf R₁ A = some c → c.info = .quot q → False
  newProjMember : ∀ A c, GroupNew R R₁ A → recordOf R₁ A = some c → IsProj c →
    ∃ cb, recordOf R₁ (Ix.Cert.ownerOf A c) = some cb ∧ ConstAddrOf (Ix.Cert.ownerOf A c) cb A
  rankUsed : ∀ A x, GroupNew R R₁ A → Unclaimed fam A → UsedRef E₀ A x → NeedOk E₀ x →
    StoredAt t env x ∨
      (∃ cA, recordOf R₁ A = some cA ∧ ConstAddrOf A cA x) ∨
      ∃ D, GroupNew R R₁ D ∧ Unclaimed fam D ∧ rank D < rank A ∧ OrdinaryOwns E₀ fam D x
  famNew : ∀ B rb, fam B = some rb →
    GroupNew R R₁ B ∧ Unclaimed fam B ∧
      ∃ cb, recordOf R₁ B = some cb ∧ InLogic cb ∧ UnitKind cb ∧
        ∃ x, ConstAddrOf B cb x ∧ ¬ StoredAt t env x
  famRecord : ∀ B rb, fam B = some rb →
    ∃ crb rs, OrdinaryFamRecRecord E₀ rb crb rs ∧ recordOf R₁ rb = some crb ∧ GroupNew R R₁ rb
  famInj : ∀ B B' rb x crb, fam B = some rb → fam B' = some rb → recordOf E₀ rb = some crb →
    ConstAddrOf rb crb x → B = B'
  famFresh : ∀ B rb crb x, fam B = some rb → recordOf E₀ rb = some crb →
    ConstAddrOf rb crb x → ¬ StoredAt t env x
  famClosed : ∀ B rb x, fam B = some rb → UsedRef E₀ rb x → NeedOk E₀ x →
    StoredAt t env x ∨
      (∃ cb, recordOf R₁ B = some cb ∧ ConstAddrOf B cb x) ∨
      (∃ crb, recordOf R₁ rb = some crb ∧ ConstAddrOf rb crb x) ∨
      ∃ D, GroupNew R R₁ D ∧ Unclaimed fam D ∧ rank D < rank B ∧ OrdinaryOwns E₀ fam D x
  twinBlock : ∀ rb' B, twin rb' = some B →
    (∃ rb, fam B = some rb ∧ rb' ≠ rb ∧ rank B < rank rb') ∨ fam B = none
  twinNew : ∀ rb' B, twin rb' = some B →
    GroupNew R R₁ rb' ∧ Unclaimed fam rb' ∧ fam rb' = none
  twinRecord : ∀ rb' B, twin rb' = some B →
    ∃ crb' rs', OrdinaryFamRecRecord E₀ rb' crb' rs' ∧ rs'.size ≠ 0
  keptInClosure : ∀ r ∈ roleGroup g, (keptRole r ∨ r ∈ IxVM.Consistency.preludeRoles) →
    ¬ (r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms) → ∀ a, t.addressOf? r = some a →
    ∃ c, recordOf R₁ a = some c ∧ (∀ ms, c.info ≠ .muts ms) ∧ InLogic c ∧
      ((recordOf R a).isSome = true → StoredAt t env a)
  roleUnitOldStored : ∀ r ∈ roleGroup g, (r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms) →
    ∀ a, t.addressOf? r = some a → ¬ GroupNew R R' a → StoredAt t env a
  opsOwn : ∀ x r, GroupNew R R' x → t.addressOf? r = some x → r ∈ RoleOps.opRoles →
    r ∈ roleGroup g
  levelsParams : OrdinaryLevelsParams t R'
  famModeled : ∀ B cb, GroupNew R R₁ B → Unclaimed fam B → recordOf R₁ B = some cb →
    Route.blockRoute R₁ B = some true → fam B ≠ none

/-- Running invariant of the group closure fold: carries `UniformEnvInv`, `ReadingOf` provenance
over `R₁`, `OrdinaryFacts.whole` over `R₁`, admitted-operation group discipline `< g`, and
model-free stored ordinary families over `R₁`. -/
structure OrdinaryGroupFoldInv (t : RoleTable) (R₁ : Ixon.Env) (g : Nat) (env : Env .anon) : Prop where
  inv : UniformEnvInv.{u} t env
  prov : ∀ ci ∈ (claimedEnv env).consts,
    (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci
  whole : ∀ (E : Ixon.Env), StoresAgree R₁ E →
    ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
      (env.find? (keyOf t a)).isSome = true → recordOf E a = some c →
      Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E B = some cb → cb.info = .muts ms →
      BlockStored t env B ms
  opsAdmitted : ∀ r ∈ RoleOps.opRoles, (env.find? (.role r)).isSome = true →
    Ix.SpecDigest.groupOf r < g
  storedFams : ∃ famOf : _root_.Address → Option _root_.Address,
    StoredOrdinaryFamilies t R₁ env famOf

/-- The group closure fold as an `OrdinaryUnitFold`. -/
def ordinaryGroupFold (t : RoleTable) (E₀ R₁ : Ixon.Env) (g : Nat) (rank : _root_.Address → Nat)
    (fam twin : _root_.Address → Option _root_.Address) :
    OrdinaryUnitFold (Env .anon) _root_.Address _root_.Address where
  Inv := OrdinaryGroupFoldInv.{u} t R₁ g
  Ext := fun env env' => ∀ ci ∈ env.consts, ci ∈ env'.consts
  Stored := StoredAt t
  Post := fun A env => ∀ x, OrdinaryOwns E₀ fam A x →
    ∃ ci ∈ env.consts, ci.name = keyOf t x ∧
      KeptIn t (recordOf R₁) (fun y => R₁.blobs.get? y) x ci
  owns := OrdinaryOwns E₀ fam
  needs := OrdinaryNeeds E₀ fam twin
  rank := rank
  ext_refl := fun _ _ h => h
  ext_trans := fun h₁ h₂ ci hci => h₂ ci (h₁ ci hci)
  stored_mono := fun _ h hx => by
    obtain ⟨ci, hci, hname⟩ := hx
    exact ⟨ci, h ci hci, hname⟩
  post_mono := fun _ h hp x hx => by
    obtain ⟨ci, hci, hname, hk⟩ := hp x hx
    exact ⟨ci, h ci hci, hname, hk⟩

section GroupClosureFold

variable {t : RoleTable} {E₀ R R' R₁ : Ixon.Env} {env₀ : Env .anon} {g : Nat}
  {rank : _root_.Address → Nat} {fam twin : _root_.Address → Option _root_.Address}
  {us : List _root_.Address}

private theorem constAddr_cases_of_closed {R₁ : Ixon.Env} (hclosed : UsedClosed R₁)
    {A : _root_.Address} {c : Ixon.Constant} {x : _root_.Address}
    (hc : recordOf R₁ A = some c) (hx : ConstAddrOf A c x) :
    (x = A ∧ Standalone c) ∨
      (IsBlock c ∧ ∃ P, recordOf R₁ x = some P ∧ IsProj P ∧ Ix.Cert.ownerOf x P = A) := by
  rcases hx with h | ⟨ms, i, m, hms, hm, hxm⟩
  · exact Or.inl h
  · obtain ⟨hmem, hctor⟩ := hclosed.2 A c ms hc hms i m hm
    rcases hxm with rfl | ⟨ind, j, hind, hj, rfl⟩
    · exact Or.inr ⟨⟨ms, hms⟩, _, hmem, memberProjection_isProj A i m,
        ownerOf_memberProjection _ A i m⟩
    · exact Or.inr ⟨⟨ms, hms⟩, _, hctor ind hind j hj, constructorProjection_isProj A i j,
        ownerOf_constructorProjection _ A i j⟩

private theorem group_constAddr_inj (hclosed : UsedClosed R₁)
    {A A' x : _root_.Address} {c c' : Ixon.Constant}
    (hc : recordOf R₁ A = some c) (hc' : recordOf R₁ A' = some c')
    (hx : ConstAddrOf A c x) (hx' : ConstAddrOf A' c' x) : A = A' := by
  rcases constAddr_cases_of_closed hclosed hc hx with ⟨h1, hs⟩ | ⟨-, P, hP, hPp, hPo⟩
  · rcases constAddr_cases_of_closed hclosed hc' hx' with ⟨h1', -⟩ | ⟨-, P', hP', hPp', -⟩
    · exact h1.symm.trans h1'
    · rw [h1, hc] at hP'
      have e : c = P' := Option.some.inj hP'
      rw [e] at hs
      exact (standalone_not_proj hs hPp').elim
  · rcases constAddr_cases_of_closed hclosed hc' hx' with ⟨h1', hs'⟩ | ⟨-, P', hP', -, hPo'⟩
    · rw [h1', hc'] at hP
      have e : c' = P := Option.some.inj hP
      rw [e] at hs'
      exact (standalone_not_proj hs' hPp).elim
    · rw [hP] at hP'
      have e : P = P' := Option.some.inj hP'
      rw [← e] at hPo'
      exact hPo.symm.trans hPo'

private theorem group_owns_apart
    (hG : OrdinaryGroupGraph t env₀ E₀ R R' R₁ g rank fam twin)
    (hleE : GroupStoreLe R₁ E₀)
    (hus : ∀ A, A ∈ us ↔ OrdinaryGroupUnit t env₀ R R₁ fam A) :
    (ordinaryGroupFold.{u} t E₀ R₁ g rank fam twin).OwnsApart us := by
  intro A hA A' hA' x hx hx'
  obtain ⟨-, hUA, cA₁, hcA₁, -⟩ := (hus A).mp hA
  obtain ⟨-, hUA', cA₁', hcA₁', -⟩ := (hus A').mp hA'
  obtain ⟨cA, hcA, hcaA | ⟨rb, crb, hfb, hcrb, hrbA⟩⟩ := hx
  · have eA : cA₁ = cA := Option.some.inj ((recordOf_of_storeLe hleE hcA₁).symm.trans hcA)
    subst eA
    obtain ⟨cA', hcA', hcaA' | ⟨rb', crb', hfb', hcrb', hrbA'⟩⟩ := hx'
    · have eA' : cA₁' = cA' := Option.some.inj ((recordOf_of_storeLe hleE hcA₁').symm.trans hcA')
      subst eA'
      exact group_constAddr_inj hG.usedClosed₁ hcA₁ hcA₁' hcaA hcaA'
    · obtain ⟨crb₁', _, hR', hcrb₁', -⟩ := hG.famRecord A' rb' hfb'
      have eR' : crb₁' = crb' := Option.some.inj (hR'.record.symm.trans hcrb')
      subst eR'
      have e : A = rb' := group_constAddr_inj hG.usedClosed₁ hcA₁ hcrb₁' hcaA hrbA'
      rw [e] at hUA
      exact (hUA A' hfb').elim
  · obtain ⟨crb₁, _, hR, hcrb₁, -⟩ := hG.famRecord A rb hfb
    have eR : crb₁ = crb := Option.some.inj (hR.record.symm.trans hcrb)
    subst eR
    obtain ⟨cA', hcA', hcaA' | ⟨rb', crb', hfb', hcrb', hrbA'⟩⟩ := hx'
    · have eA' : cA₁' = cA' := Option.some.inj ((recordOf_of_storeLe hleE hcA₁').symm.trans hcA')
      subst eA'
      have e : rb = A' := group_constAddr_inj hG.usedClosed₁ hcrb₁ hcA₁' hrbA hcaA'
      rw [← e] at hUA'
      exact (hUA' A hfb).elim
    · obtain ⟨crb₁', _, hR', hcrb₁', -⟩ := hG.famRecord A' rb' hfb'
      have eR' : crb₁' = crb' := Option.some.inj (hR'.record.symm.trans hcrb')
      subst eR'
      have e : rb = rb' := group_constAddr_inj hG.usedClosed₁ hcrb₁ hcrb₁' hrbA hrbA'
      subst e
      exact hG.famInj A A' rb x crb₁ hfb hfb' hcrb hrbA

private theorem group_unit_fresh
    (hG : OrdinaryGroupGraph t env₀ E₀ R R' R₁ g rank fam twin)
    (hleR : GroupStoreLe R R₁)
    (hwhole : ∀ (E : Ixon.Env), StoresAgree R E →
      ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (env₀.find? (keyOf t a)).isSome = true → recordOf E a = some c →
        Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t env₀ B ms)
    {A : _root_.Address} (hA : OrdinaryGroupUnit t env₀ R R₁ fam A)
    {c : Ixon.Constant} {x : _root_.Address}
    (hc : recordOf R₁ A = some c) (hx : ConstAddrOf A c x) :
    ¬ StoredAt t env₀ x := by
  obtain ⟨-, -, c', hc', -, -, x₀, hx₀, hun⟩ := hA
  have hcc : c = c' := Option.some.inj (hc.symm.trans hc')
  rw [← hcc] at hx₀
  have hagree : StoresAgree R R₁ :=
    ⟨fun y c1 c2 h1 h2 => Option.some.inj (h1.symm.trans (recordOf_of_storeLe hleR h2)),
     fun y b1 b2 h1 h2 => Option.some.inj (h1.symm.trans (hleR.2 y b2 h2))⟩
  intro hst
  rcases hx with ⟨h1, hs⟩ | ⟨ms, i, m, hms, hm, hxm⟩
  · rcases hx₀ with ⟨h0, -⟩ | ⟨ms₀, _, _, hms₀, -, -⟩
    · rw [h1] at hst; rw [h0] at hun; exact hun hst
    · exact standalone_not_block hs ⟨ms₀, hms₀⟩
  · rcases hx₀ with ⟨-, hs₀⟩ | ⟨ms₀, i₀, m₀, hms₀, hm₀, hx₀m⟩
    · exact standalone_not_block hs₀ ⟨ms, hms⟩
    · rcases constAddr_cases_of_closed hG.usedClosed₁ hc (Or.inr ⟨ms, i, m, hms, hm, hxm⟩) with
        ⟨-, hsa⟩ | ⟨-, P, hP, hPp, hPo⟩
      · exact standalone_not_block hsa ⟨ms, hms⟩
      · have hne : A ≠ x := by
          intro hAx
          rw [← hAx, hc] at hP
          have hcP : c = P := Option.some.inj hP
          rw [← hcP] at hPp
          exact proj_not_block hPp ⟨ms, hms⟩
        have hbs : BlockStored t env₀ A ms :=
          hwhole R₁ hagree x A P c ms (find_isSome_of_storedAt_g hst) hP hPo hne hc hms
        rw [hms] at hms₀
        have hmm : ms = ms₀ := Ixon.ConstantInfo.muts.inj hms₀
        rw [← hmm] at hm₀
        obtain ⟨hmem, hctor⟩ := hbs i₀ m₀ hm₀
        rcases hx₀m with rfl | ⟨ind, j, hind, hj, rfl⟩
        · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hmem
          exact hun (storedAt_of_find_g hci)
        · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (hctor ind j hind hj)
          exact hun (storedAt_of_find_g hci)

private theorem group_fresh_at
    (hG : OrdinaryGroupGraph t env₀ E₀ R R' R₁ g rank fam twin)
    (hleR : GroupStoreLe R R₁) (hleE : GroupStoreLe R₁ E₀)
    (hwhole : ∀ (E : Ixon.Env), StoresAgree R E →
      ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (env₀.find? (keyOf t a)).isSome = true → recordOf E a = some c →
        Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t env₀ B ms)
    (hus : ∀ A, A ∈ us ↔ OrdinaryGroupUnit t env₀ R R₁ fam A) :
    (ordinaryGroupFold.{u} t E₀ R₁ g rank fam twin).FreshAt env₀ us := by
  intro A hA x hx
  obtain ⟨c, hc, hca | ⟨rb, crb, hfb, hcrb, hrb⟩⟩ := hx
  · obtain ⟨-, -, c₁, hc₁, -⟩ := (hus A).mp hA
    have e : c₁ = c := Option.some.inj ((recordOf_of_storeLe hleE hc₁).symm.trans hc)
    subst e
    exact group_unit_fresh hG hleR hwhole ((hus A).mp hA) hc₁ hca
  · exact hG.famFresh A rb crb x hfb hcrb hrb

private theorem group_needs_earlier
    (hG : OrdinaryGroupGraph t env₀ E₀ R R' R₁ g rank fam twin)
    (hleE : GroupStoreLe R₁ E₀)
    (hus : ∀ A, A ∈ us ↔ OrdinaryGroupUnit t env₀ R R₁ fam A) :
    (ordinaryGroupFold.{u} t E₀ R₁ g rank fam twin).NeedsEarlier env₀ us := by
  have hunitOfOwn : ∀ D x, GroupNew R R₁ D → Unclaimed fam D → OrdinaryOwns E₀ fam D x →
      ¬ StoredAt t env₀ x → D ∈ us := by
    intro D x hnewD hUD hownD hst
    rcases hownD with ⟨cD, hcD, hcaD | ⟨rbD, crbD, hfbD, -, -⟩⟩
    · obtain ⟨cD₁, hcD₁⟩ := Option.isSome_iff_exists.mp hnewD.1
      have e : cD₁ = cD := Option.some.inj ((recordOf_of_storeLe hleE hcD₁).symm.trans hcD)
      subst e
      have hkindD : UnitKind cD₁ := by
        rcases kind_cases cD₁ with hsa | hpr | hbl
        · rcases hsa with ⟨d, h⟩ | ⟨rc, h⟩ | ⟨ax, h⟩ | ⟨q, h⟩
          · exact Or.inl ⟨d, h⟩
          · exact Or.inr (Or.inl ⟨rc, h⟩)
          · exact (hG.newNotAxiom D cD₁ ax hnewD hcD₁ h).elim
          · exact (hG.newNotQuot D cD₁ q hnewD hcD₁ h).elim
        · exfalso
          rcases hcaD with ⟨-, hs⟩ | ⟨ms, _, _, hms, -, -⟩
          · exact standalone_not_proj hs hpr
          · exact proj_not_block hpr ⟨ms, hms⟩
        · exact Or.inr (Or.inr hbl)
      exact (hus D).mpr ⟨hnewD, hUD, cD₁, hcD₁, hG.newInLogic D cD₁ hnewD hcD₁, hkindD, x, hcaD, hst⟩
    · obtain ⟨hnewB, hUB, cb, hcb, hlogB, hkindB, x₀, hx₀, hun⟩ := hG.famNew D rbD hfbD
      exact (hus D).mpr ⟨hnewB, hUB, cb, hcb, hlogB, hkindB, x₀, hx₀, hun⟩
  intro A hA x hneed
  obtain ⟨hnewA, hUA, cA, hcA, -, -⟩ := (hus A).mp hA
  have hcAE : recordOf E₀ A = some cA := recordOf_of_storeLe hleE hcA
  rcases hneed with ⟨hused, hok⟩ | ⟨rb, hfb, hused, hok⟩ | ⟨B, rb, crb, htw, hfb, hcrb, hca⟩
  · rcases hG.rankUsed A x hnewA hUA hused hok with hst | ⟨cA', hcA', hca⟩ | ⟨D, hnewD, hUD, hrkD, hownD⟩
    · exact Or.inl hst
    · exact Or.inr (Or.inl ⟨cA', recordOf_of_storeLe hleE hcA', Or.inl hca⟩)
    · by_cases hst : StoredAt t env₀ x
      · exact Or.inl hst
      · exact Or.inr (Or.inr ⟨D, hunitOfOwn D x hnewD hUD hownD hst, hownD, hrkD⟩)
  · rcases hG.famClosed A rb x hfb hused hok with hst | ⟨cb, hcb, hca⟩ |
      ⟨crb, hcrb, hca⟩ | ⟨D, hnewD, hUD, hrkD, hownD⟩
    · exact Or.inl hst
    · exact Or.inr (Or.inl ⟨cb, recordOf_of_storeLe hleE hcb, Or.inl hca⟩)
    · exact Or.inr (Or.inl ⟨cA, hcAE, Or.inr ⟨rb, crb, hfb, recordOf_of_storeLe hleE hcrb, hca⟩⟩)
    · by_cases hst : StoredAt t env₀ x
      · exact Or.inl hst
      · exact Or.inr (Or.inr ⟨D, hunitOfOwn D x hnewD hUD hownD hst, hownD, hrkD⟩)
  · rcases hG.twinBlock A B htw with ⟨rb', hfb', -, hrkB⟩ | hnone
    · have e : rb' = rb := Option.some.inj (hfb'.symm.trans hfb)
      subst rb'
      obtain ⟨hnewB, hUB, cB, hcB, hlogB, hkindB, x₀, hx₀, hun⟩ := hG.famNew B rb hfb
      exact Or.inr (Or.inr ⟨B, (hus B).mpr ⟨hnewB, hUB, cB, hcB, hlogB, hkindB, x₀, hx₀, hun⟩,
        ⟨cB, recordOf_of_storeLe hleE hcB, Or.inr ⟨rb, crb, hfb, hcrb, hca⟩⟩, hrkB⟩)
    · rw [hnone] at hfb
      cases hfb

private theorem group_fold_steps
    (ht : t.check = .ok ())
    (hR1def : R₁ = closureStoreOf t g R R')
    (hRclosed : UsedClosed R)
    (hleR : GroupStoreLe R R₁)
    (hG : OrdinaryGroupGraph t env₀ E₀ R R' R₁ g rank fam twin)
    (hleE : GroupStoreLe R₁ E₀)
    (hus : ∀ A, A ∈ us ↔ OrdinaryGroupUnit t env₀ R R₁ fam A)
    (hstep : ∀ A c, GroupNew R R₁ A → Unclaimed fam A → recordOf R₁ A = some c →
      InLogic c → UnitKind c → fam A = none → twin A = none → UniformUnitStep.{u} t env₀ E₀ A c)
    (hstepFam : ∀ A c rb crb rs, GroupNew R R₁ A → recordOf R₁ A = some c →
      InLogic c → UnitKind c → fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
      UniformFamilyStepStored.{u} t env₀ E₀ R₁ A c rb crb)
    (hstepTwin : ∀ A c B rb crb, GroupNew R R₁ A → recordOf R₁ A = some c → InLogic c →
      twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
      UniformTwinStep.{u} t env₀ E₀ A c rb crb)
    (hstepTwinStored : ∀ A c B, GroupNew R R₁ A → recordOf R₁ A = some c → InLogic c →
      twin A = some B → fam B = none → UniformUnitStep.{u} t env₀ E₀ A c) :
    (ordinaryGroupFold.{u} t E₀ R₁ g rank fam twin).Steps env₀ us := by
  intro env A hA hinv hext hneed hfr
  have hFI : OrdinaryGroupFoldInv.{u} t R₁ g env := hinv
  have htwf : t.wf = true := hFI.inv.tableWf
  have hextT : ∀ ci ∈ env₀.consts, ci ∈ env.consts := hext
  obtain ⟨hnewA, hU, c, hc, hlog, hkind, -⟩ := (hus A).mp hA
  have hcE : recordOf E₀ A = some c := recordOf_of_storeLe hleE hc
  have hnewOfConst : ∀ D cd x, GroupNew R R₁ D → recordOf R₁ D = some cd → ConstAddrOf D cd x →
      GroupNew R R₁ x := by
    intro D cd x hnewD hD hx
    rcases constAddr_cases_of_closed hG.usedClosed₁ hD hx with ⟨rfl, -⟩ | ⟨-, P, hP, _, hPo⟩
    · exact hnewD
    · refine ⟨by rw [hP]; rfl, ?_⟩
      cases hRx : recordOf R x with
      | none => rfl
      | some cRx =>
        exfalso
        have e : cRx = P := Option.some.inj ((recordOf_of_storeLe hleR hRx).symm.trans hP)
        subst e
        have hRD := (hRclosed.1 x cRx hRx).1
        rw [hPo, hnewD.2] at hRD
        cases hRD
  have hnotOpOfNew : ∀ x, GroupNew R R₁ x → ∀ r ∈ RoleOps.opRoles, keyOf t x ≠ .role r := by
    intro x hnewx r hrop hkey
    have ha : t.addressOf? r = some x := Core.addressOf_of_keyOf htwf hkey
    have hnew' : GroupNew R R' x := by
      refine ⟨?_, hnewx.2⟩
      obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hnewx.1
      have hle1' : GroupStoreLe R₁ R' := hR1def ▸ closureStoreOf_le_right
      rw [recordOf_of_storeLe hle1' hcx]; rfl
    have hrg : r ∈ roleGroup g := hG.opsOwn x r hnew' ha hrop
    have hru : GroupRoleUnitAt t g x := ⟨r, hrg, ha, Or.inl hrop⟩
    obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hnewx.1
    rw [hR1def] at hcx
    unfold recordOf closureStoreOf at hcx
    cases hget : (ordinaryRecordsAt R' (fun a => ¬ (GroupRoleUnitAt t g a ∧ GroupNew R R' a))).consts.get? x with
    | none => rw [hget] at hcx; cases hcx
    | some lc => exact (ordinaryRecordsAt_consts_g.mp hget).1 ⟨hru, hnew'⟩
  have hnaxOf : ∀ D cd, recordOf R₁ D = some cd → UnitKind cd →
      ∀ x, ConstAddrOf D cd x →
        (recordOf R₁ x).isSome = true ∧
        ∀ c' ax, recordOf R₁ x = some c' → c'.info = .axio ax → False := by
    intro D cd hD hkd x hx
    rcases constAddr_cases_of_closed hG.usedClosed₁ hD hx with ⟨rfl, -⟩ | ⟨-, P, hP, hPp, -⟩
    · refine ⟨by rw [hD]; rfl, fun c' ax hc' hinfo => ?_⟩
      have e : cd = c' := Option.some.inj (hD.symm.trans hc')
      rw [← e] at hinfo
      rcases hkd with ⟨d, h⟩ | ⟨rc, h⟩ | ⟨ms, h⟩ <;> (rw [h] at hinfo; cases hinfo)
    · refine ⟨by rw [hP]; rfl, fun c' ax hc' hinfo => ?_⟩
      have e : P = c' := Option.some.inj (hP.symm.trans hc')
      rw [← e] at hinfo
      rcases hPp with ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ | ⟨p, h⟩ <;> (rw [h] at hinfo; cases hinfo)
  have hfinish : ∀ (new : List (ConstantInfo .anon)) (Own : _root_.Address → Prop),
      (∀ x, Own x ↔ OrdinaryOwns E₀ fam A x) →
      (new.map (·.name)).Nodup → (∀ ci ∈ new, env.find? ci.name = none) →
      UniformEnvInv.{u} t ⟨new ++ env.consts⟩ →
      (∀ x, Own x → ∃ ci ∈ new, ci.name = keyOf t x ∧
        KeptIn t (recordOf R₁) (fun y => R₁.blobs.get? y) x ci) →
      (∀ ci ∈ new, (∃ x, Own x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) →
      (∀ ci ∈ new,
        (∃ D cd x, recordOf R₁ D = some cd ∧ ConstAddrOf D cd x ∧ ci.name = keyOf t x ∧
          ∀ y, ConstAddrOf D cd y → ∃ ci' ∈ new, ci'.name = keyOf t y) ∨
        ∃ k s, ci.name = .aux k s) →
      (∀ x, Own x → GroupNew R R₁ x) →
      (∃ famOf', StoredOrdinaryFamilies t R₁ ⟨new ++ env.consts⟩ famOf') →
      ∃ s', (ordinaryGroupFold.{u} t E₀ R₁ g rank fam twin).Inv s' ∧
        (∀ ci ∈ env.consts, ci ∈ s'.consts) ∧
        (∀ x, OrdinaryOwns E₀ fam A x → StoredAt t s' x) ∧
        (ordinaryGroupFold.{u} t E₀ R₁ g rank fam twin).Post A s' ∧
        ∀ x, StoredAt t s' x → StoredAt t env x ∨ OrdinaryOwns E₀ fam A x := by
    intro new Own hOwn hnd' _ hinv' hkept hnames hcover hnewOwn hsf'
    have hprov : ∀ ci ∈ (claimedEnv ⟨new ++ env.consts⟩).consts,
        (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
          ∃ a, KeptIn t (recordOf R₁) (fun y => R₁.blobs.get? y) a ci := by
      intro ci hci
      obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hci
      rcases List.mem_append.mp hmem with hnew | hold
      · rcases hnames ci hnew with ⟨x, hx, hname⟩ | haux
        · obtain ⟨ci', hci', hname', hk⟩ := hkept x hx
          have e : ci' = ci := eq_of_name_eq_g hnd' hci' hnew (hname'.trans hname.symm)
          rw [e] at hk
          exact Or.inr (Or.inr ⟨x, hk⟩)
        · exact Or.inl (projInfo_of_aux_g haux (by simpa using hkeep))
      · exact hFI.prov ci (List.mem_filter.mpr ⟨hold, hkeep⟩)
    have hwhole' := whole_preserve_of_units ht hG.usedClosed₁ hinv'.nodup hFI.whole hcover
    have hops' : ∀ r ∈ RoleOps.opRoles,
        ((⟨new ++ env.consts⟩ : Env .anon).find? (.role r)).isSome = true →
        Ix.SpecDigest.groupOf r < g := by
      intro r hrop hfd
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfd
      have hmem := Env.find?_mem hci
      have hname := Env.find?_name hci
      rcases List.mem_append.mp hmem with hnew | hold
      · rcases hnames ci hnew with ⟨x, hx, hnm⟩ | ⟨k, s, haux⟩
        · exact absurd (hnm.symm.trans hname) (hnotOpOfNew x (hnewOwn x hx) r hrop)
        · exact absurd (haux.symm.trans hname) (by intro h; cases h)
      · exact hFI.opsAdmitted r hrop (by
          have hf := find_of_mem_nodup_g hFI.inv.nodup hold
          rw [hname] at hf; rw [hf]; rfl)
    refine ⟨⟨new ++ env.consts⟩, ⟨hinv', hprov, hwhole', hops', hsf'⟩,
      fun ci hci => List.mem_append_right _ hci, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨ci, hci, hname, -⟩ := hkept x ((hOwn x).mpr hx)
      exact ⟨ci, List.mem_append_left _ hci, hname⟩
    · intro x hx
      obtain ⟨ci, hci, hname, hk⟩ := hkept x ((hOwn x).mpr hx)
      exact ⟨ci, List.mem_append_left _ hci, hname, hk⟩
    · intro x hx
      obtain ⟨ci, hci, hname⟩ := hx
      rcases List.mem_append.mp hci with hnew | hold
      · rcases hnames ci hnew with ⟨x', hx', hname'⟩ | ⟨k, s, haux⟩
        · have e : x = x' := Assembly.keyOf_injective ht (hname.symm.trans hname')
          rw [e]
          exact Or.inr ((hOwn x').mp hx')
        · exact absurd (hname.symm.trans haux) (keyOf_nonAux_g t x k s)
      · exact Or.inl ⟨ci, hold, hname⟩
  cases hfa : fam A with
  | none =>
    have hOwn : ∀ x, ConstAddrOf A c x ↔ OrdinaryOwns E₀ fam A x := by
      intro x
      constructor
      · intro hx; exact ⟨c, hcE, Or.inl hx⟩
      · rintro ⟨c', hc', hca | ⟨rb, -, hfb, -⟩⟩
        · exact Option.some.inj (hcE.symm.trans hc') ▸ hca
        · rw [hfa] at hfb; cases hfb
    have hnewOwn : ∀ x, ConstAddrOf A c x → GroupNew R R₁ x :=
      fun x hx => hnewOfConst A c x hnewA hc hx
    have hmkSF : ∀ {new : List (ConstantInfo .anon)},
        UniformEnvInv.{u} t ⟨new ++ env.consts⟩ →
        (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) →
        ∃ famOf', StoredOrdinaryFamilies t R₁ ⟨new ++ env.consts⟩ famOf' := by
      intro new hinv' hnames
      obtain ⟨famOf, hsf⟩ := hFI.storedFams
      refine ⟨famOf, storedOrdinaryFamilies_lift ⟨fun _ _ h => h, fun _ _ h => h⟩
        hG.usedClosed₁ (fun _ h => List.mem_append_right _ h) hinv'.nodup hsf ?_⟩
      intro B cb hB hroute hstB
      by_cases hBA : B = A
      · subst hBA
        exact absurd hfa (hG.famModeled B cb hnewA hU hB hroute)
      · refine hsf.selected B cb hB hroute (fun x hx => ?_)
        obtain ⟨ci, hci, hname⟩ := hstB x hx
        rcases List.mem_append.mp hci with hnew | hold
        · rcases hnames ci hnew with ⟨x', hx', hnm'⟩ | ⟨k, s, haux⟩
          · have e : x = x' := Assembly.keyOf_injective ht (hname.symm.trans hnm')
            subst e
            exact absurd (group_constAddr_inj hG.usedClosed₁ hB hc hx hx') hBA
          · exact absurd (hname.symm.trans haux) (keyOf_nonAux_g t x k s)
        · exact ⟨ci, hold, hname⟩
    have hrefs : ∀ x, UsedRef E₀ A x →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ¬ NeedOk E₀ x := by
      intro x hused
      by_cases hok : NeedOk E₀ x
      · rcases hneed x (Or.inl ⟨hused, hok⟩) with hs | hown
        · exact Or.inl (find_isSome_of_storedAt_g hs)
        · exact Or.inr (Or.inl ((hOwn x).mpr hown))
      · exact Or.inr (Or.inr hok)
    have hfresh : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none :=
      fun x hx => find_none_of_not_storedAt_g (hfr x ((hOwn x).mp hx))
    have hmkKept : ∀ {new : List (ConstantInfo .anon)},
        (∀ x, ConstAddrOf A c x →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) →
        ∀ x, ConstAddrOf A c x →
          ∃ ci ∈ new, ci.name = keyOf t x ∧
            KeptIn t (recordOf R₁) (fun y => R₁.blobs.get? y) x ci := by
      intro new hreads x hx
      obtain ⟨ci, hci, ci₀, hname, hrE, hst⟩ := hreads x hx
      obtain ⟨hxsome, hnax⟩ := hnaxOf A c hc hkind x hx
      exact ⟨ci, hci, hname,
        ⟨fun c' ax hc' hinfo => (hnax c' ax hc' hinfo).elim, ci₀, hG.readsDownE x ci₀ hxsome hrE, hst⟩⟩
    have hmkCover : ∀ {new : List (ConstantInfo .anon)},
        (∀ x, ConstAddrOf A c x →
          ∃ ci ∈ new, ∃ ci₀, ci.name = keyOf t x ∧ Reads t E₀ x ci₀ ∧ StoredAs ci ci₀) →
        (∀ ci ∈ new, (∃ x, ConstAddrOf A c x ∧ ci.name = keyOf t x) ∨ ∃ k s, ci.name = .aux k s) →
        ∀ ci ∈ new,
          (∃ D cd x, recordOf R₁ D = some cd ∧ ConstAddrOf D cd x ∧ ci.name = keyOf t x ∧
            ∀ y, ConstAddrOf D cd y → ∃ ci' ∈ new, ci'.name = keyOf t y) ∨
          ∃ k s, ci.name = .aux k s := by
      intro new hreads hnames ci hci
      rcases hnames ci hci with ⟨x, hx, hname⟩ | haux
      · exact Or.inl ⟨A, c, x, hc, hx, hname, fun y hy => by
          obtain ⟨ci', hci', _, hname', -, -⟩ := hreads y hy
          exact ⟨ci', hci', hname'⟩⟩
      · exact Or.inr haux
    cases htw : twin A with
    | none =>
      obtain ⟨new, hnd', hfresh', hinv', hreads, hnames⟩ :=
        hstep A c hnewA hU hc hlog hkind hfa htw env hextT hFI.inv hrefs hfresh
      exact hfinish new (ConstAddrOf A c) hOwn hnd' hfresh' hinv'
        (hmkKept hreads) hnames (hmkCover hreads hnames) hnewOwn (hmkSF hinv' hnames)
    | some B =>
      cases hfb : fam B with
      | some rb =>
        obtain ⟨crb, rs, hR, hcrb₁, -⟩ := hG.famRecord B rb hfb
        have hrbStored : ∀ x, ConstAddrOf rb crb x → (env.find? (keyOf t x)).isSome = true := by
          intro x hx
          rcases hneed x (Or.inr (Or.inr ⟨B, rb, crb, htw, hfb, hR.record, hx⟩)) with hs | hown
          · exact find_isSome_of_storedAt_g hs
          · have hca := (hOwn x).mpr hown
            have e : A = rb := group_constAddr_inj hG.usedClosed₁ hc hcrb₁ hca hx
            rw [e] at hU
            exact (hU B hfb).elim
        obtain ⟨new, hnd', hfresh', hinv', hreads, hnames⟩ :=
          hstepTwin A c B rb crb hnewA hc hlog htw hfb hR.record env hextT hFI.inv
            hrefs hrbStored hfresh
        exact hfinish new (ConstAddrOf A c) hOwn hnd' hfresh' hinv'
          (hmkKept hreads) hnames (hmkCover hreads hnames) hnewOwn (hmkSF hinv' hnames)
      | none =>
        obtain ⟨new, hnd', hfresh', hinv', hreads, hnames⟩ :=
          hstepTwinStored A c B hnewA hc hlog htw hfb env hextT hFI.inv hrefs hfresh
        exact hfinish new (ConstAddrOf A c) hOwn hnd' hfresh' hinv'
          (hmkKept hreads) hnames (hmkCover hreads hnames) hnewOwn (hmkSF hinv' hnames)
  | some rb =>
    obtain ⟨crb, rs, hR, hcrb₁, hnewRb⟩ := hG.famRecord A rb hfa
    have hOwn : ∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) ↔ OrdinaryOwns E₀ fam A x := by
      intro x
      constructor
      · rintro (hx | hx)
        · exact ⟨c, hcE, Or.inl hx⟩
        · exact ⟨c, hcE, Or.inr ⟨rb, crb, hfa, hR.record, hx⟩⟩
      · rintro ⟨c', hc', hca | ⟨rb', crb', hfb', hcrb', hx⟩⟩
        · exact Or.inl (Option.some.inj (hcE.symm.trans hc') ▸ hca)
        · have e1 : rb' = rb := Option.some.inj (hfb'.symm.trans hfa)
          subst e1
          have e2 : crb' = crb := Option.some.inj (hcrb'.symm.trans hR.record)
          subst e2
          exact Or.inr hx
    have hnewOwn : ∀ x, (ConstAddrOf A c x ∨ ConstAddrOf rb crb x) → GroupNew R R₁ x := by
      rintro x (hxA | hxRb)
      · exact hnewOfConst A c x hnewA hc hxA
      · exact hnewOfConst rb crb x hnewRb hcrb₁ hxRb
    have hrefs : ∀ x, (UsedRef E₀ A x ∨ UsedRef E₀ rb x) →
        (env.find? (keyOf t x)).isSome = true ∨ ConstAddrOf A c x ∨ ConstAddrOf rb crb x ∨
          ¬ NeedOk E₀ x := by
      intro x hused
      by_cases hok : NeedOk E₀ x
      · have hn : OrdinaryNeeds E₀ fam twin A x := by
          rcases hused with h1 | h2
          · exact Or.inl ⟨h1, hok⟩
          · exact Or.inr (Or.inl ⟨rb, hfa, h2, hok⟩)
        rcases hneed x hn with hs | hown
        · exact Or.inl (find_isSome_of_storedAt_g hs)
        · rcases (hOwn x).mpr hown with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr hok))
    have hfreshA : ∀ x, ConstAddrOf A c x → env.find? (keyOf t x) = none :=
      fun x hx => find_none_of_not_storedAt_g (hfr x ((hOwn x).mp (Or.inl hx)))
    have hfreshRb : ∀ x, ConstAddrOf rb crb x → env.find? (keyOf t x) = none :=
      fun x hx => find_none_of_not_storedAt_g (hfr x ((hOwn x).mp (Or.inr hx)))
    obtain ⟨new, hnd', hfresh', hinv', hreads, hnames,
      ⟨msA, rsA, esA, offA, hfamA, hrfA, hbdA, hformA, hrecsA⟩⟩ :=
      hstepFam A c rb crb rs hnewA hc hlog hkind hfa hR env hextT hFI.inv hrefs hfreshA hfreshRb
    have hsf' : ∃ famOf', StoredOrdinaryFamilies t R₁ ⟨new ++ env.consts⟩ famOf' := by
      obtain ⟨famOf, hsf⟩ := hFI.storedFams
      let famOf' : _root_.Address → Option _root_.Address := fun X => if X = A then some rb else famOf X
      refine ⟨famOf', ?_⟩
      constructor
      · intro B cb hB hroute hstB
        by_cases hBA : B = A
        · exact ⟨rb, by simp [famOf', hBA]⟩
        · have hBrb : B ≠ rb := by
            rintro rfl
            have e : cb = crb := Option.some.inj (hB.symm.trans hcrb₁)
            subst e
            exact blockRoute_ne_true_of_recrs hcrb₁ hR.muts hR.recs hroute
          have hstOld : ∀ x, ConstAddrOf B cb x → StoredAt t env x := by
            intro x hx
            obtain ⟨ci, hci, hname⟩ := hstB x hx
            rcases List.mem_append.mp hci with hnew | hold
            · rcases hnames ci hnew with ⟨x', hxA | hxRb, hnm'⟩ | ⟨k, s, haux⟩
              · have e : x = x' := Assembly.keyOf_injective ht (hname.symm.trans hnm')
                subst e
                exact absurd (group_constAddr_inj hG.usedClosed₁ hB hc hx hxA) hBA
              · have e : x = x' := Assembly.keyOf_injective ht (hname.symm.trans hnm')
                subst e
                exact absurd (group_constAddr_inj hG.usedClosed₁ hB hcrb₁ hx hxRb) hBrb
              · exact absurd (hname.symm.trans haux) (keyOf_nonAux_g t x k s)
            · exact ⟨ci, hold, hname⟩
          obtain ⟨rb', hrb'⟩ := hsf.selected B cb hB hroute hstOld
          exact ⟨rb', by simp [famOf', hBA, hrb']⟩
      · intro B rb' hfb'
        by_cases hBA : B = A
        · subst hBA
          simp only [famOf', ↓reduceIte] at hfb'
          have e : rb = rb' := Option.some.inj hfb'
          subst e
          exact ⟨c, msA, crb, rsA, esA.map Binding.FamilyFlat.FlatEntry.addr, hfamA⟩
        · simp only [famOf', hBA, ↓reduceIte] at hfb'
          exact hsf.family B rb' hfb'
      · intro B rb' cb hfb' hB x hx
        by_cases hBA : B = A
        · subst hBA
          have e : cb = c := Option.some.inj (hB.symm.trans hc)
          subst e
          obtain ⟨ci, hci, _, hnm, -, -⟩ := hreads x (Or.inl hx)
          exact ⟨ci, List.mem_append_left _ hci, hnm⟩
        · simp only [famOf', hBA, ↓reduceIte] at hfb'
          obtain ⟨ci, hci, hnm⟩ := hsf.blockStored B rb' cb hfb' hB x hx
          exact ⟨ci, List.mem_append_right _ hci, hnm⟩
      · intro B rb' crb' hfb' hrb' x hx
        by_cases hBA : B = A
        · subst hBA
          simp only [famOf', ↓reduceIte] at hfb'
          have e1 : rb = rb' := Option.some.inj hfb'
          subst e1
          have e2 : crb' = crb := Option.some.inj (hrb'.symm.trans hcrb₁)
          subst e2
          obtain ⟨ci, hci, _, hnm, -, -⟩ := hreads x (Or.inr hx)
          exact ⟨ci, List.mem_append_left _ hci, hnm⟩
        · simp only [famOf', hBA, ↓reduceIte] at hfb'
          obtain ⟨ci, hci, hnm⟩ := hsf.recStored B rb' crb' hfb' hrb' x hx
          exact ⟨ci, List.mem_append_right _ hci, hnm⟩
      · intro B rb' hfb'
        by_cases hBA : B = A
        · subst hBA
          simp only [famOf', ↓reduceIte] at hfb'
          have e : rb = rb' := Option.some.inj hfb'
          subst e
          exact ⟨c, crb, msA, rsA, esA, offA, hfamA, hrfA, hbdA⟩
        · simp only [famOf', hBA, ↓reduceIte] at hfb'
          exact hsf.flat B rb' hfb'
      · intro B rb' hfb'
        by_cases hBA : B = A
        · subst hBA
          simp only [famOf', ↓reduceIte] at hfb'
          have e : rb = rb' := Option.some.inj hfb'
          subst e
          exact hformA
        · simp only [famOf', hBA, ↓reduceIte] at hfb'
          exact hsf.form B rb' hfb'
      · intro B rb' cb crb' hfb' hB hrb'
        by_cases hBA : B = A
        · subst hBA
          simp only [famOf', ↓reduceIte] at hfb'
          have e1 : rb = rb' := Option.some.inj hfb'
          subst e1
          have e2 : cb = c := Option.some.inj (hB.symm.trans hc)
          have e3 : crb' = crb := Option.some.inj (hrb'.symm.trans hcrb₁)
          subst e2; subst e3
          exact hrecsA
        · simp only [famOf', hBA, ↓reduceIte] at hfb'
          exact storedOrdinaryFamilyRecs_mono ⟨fun _ _ h => h, fun _ _ h => h⟩
            (fun _ h => List.mem_append_right _ h) hinv'.nodup
            (hsf.recs B rb' cb crb' hfb' hB hrb')
    have hkindRb : UnitKind crb := Or.inr (Or.inr ⟨rs, hR.muts⟩)
    refine hfinish new (fun x => ConstAddrOf A c x ∨ ConstAddrOf rb crb x) hOwn hnd' hfresh'
      hinv' ?_ hnames ?_ hnewOwn hsf'
    · intro x hx
      obtain ⟨ci, hci, ci₀, hname, hrE, hst⟩ := hreads x hx
      rcases hx with hxA | hxRb
      · obtain ⟨hxsome, hnax⟩ := hnaxOf A c hc hkind x hxA
        exact ⟨ci, hci, hname,
          ⟨fun c' ax hc' hinfo => (hnax c' ax hc' hinfo).elim, ci₀, hG.readsDownE x ci₀ hxsome hrE, hst⟩⟩
      · obtain ⟨hxsome, hnax⟩ := hnaxOf rb crb hcrb₁ hkindRb x hxRb
        exact ⟨ci, hci, hname,
          ⟨fun c' ax hc' hinfo => (hnax c' ax hc' hinfo).elim, ci₀, hG.readsDownE x ci₀ hxsome hrE, hst⟩⟩
    · intro ci hci
      rcases hnames ci hci with ⟨x, hxA | hxRb, hname⟩ | haux
      · exact Or.inl ⟨A, c, x, hc, hxA, hname, fun y hy => by
          obtain ⟨ci', hci', _, hname', -, -⟩ := hreads y (Or.inl hy)
          exact ⟨ci', hci', hname'⟩⟩
      · exact Or.inl ⟨rb, crb, x, hcrb₁, hxRb, hname, fun y hy => by
          obtain ⟨ci', hci', _, hname', -, -⟩ := hreads y (Or.inr hy)
          exact ⟨ci', hci', hname'⟩⟩
      · exact Or.inr haux

/-- **Result of group `g`'s closure fold**: an environment `env₁` extending `env₀` that preserves
`UniformEnvInv`, `ReadingOf` (provenance + stored) over `R₁`, `OrdinaryFacts.whole` over `R₁`,
admitted-operation group discipline `< g`, model-free stored ordinary families over `R₁`,
and stores every non-role-unit kept/prelude role of group `g`. -/
structure ClosureFoldResult (t : RoleTable) (R₁ : Ixon.Env) (g : Nat)
    (env₀ env₁ : Env .anon) : Prop where
  ext : ∀ ci ∈ env₀.consts, ci ∈ env₁.consts
  envInv : UniformEnvInv.{u} t env₁
  prov : ∀ ci ∈ (claimedEnv env₁).consts,
    (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
      ∃ a, KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci
  stored : ∀ a, (∃ ci₀, Reads t R₁ a ci₀) →
    ∃ ci, env₁.find? (keyOf t a) = some ci ∧
      (PinnedBasis ci ∨ ∃ ci₀, Reads t R₁ a ci₀ ∧ StoredAs ci ci₀)
  whole : ∀ (E : Ixon.Env), StoresAgree R₁ E →
    ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
      (env₁.find? (keyOf t a)).isSome = true → recordOf E a = some c →
      Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E B = some cb → cb.info = .muts ms →
      BlockStored t env₁ B ms
  opsAdmitted : ∀ r ∈ RoleOps.opRoles, (env₁.find? (.role r)).isSome = true →
    Ix.SpecDigest.groupOf r < g
  storedFams : ∃ famOf : _root_.Address → Option _root_.Address,
    StoredOrdinaryFamilies t R₁ env₁ famOf
  allStored : ∀ a c, recordOf R₁ a = some c → (∀ ms, c.info ≠ .muts ms) → StoredAt t env₁ a
  groupKept : ∀ r ∈ roleGroup g, (keptRole r ∨ r ∈ IxVM.Consistency.preludeRoles) →
    ¬ (r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms) → ∀ a, t.addressOf? r = some a →
    ∃ ci, env₁.find? (.role r) = some ci ∧
      (PinnedBasis ci ∨ KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci)

/-- **Folds over group `g`'s closure store `R₁`** via `OrdinaryUnitFold`, using the exact same
`UniformUnitStep` / `UniformFamilyStepStored` / `UniformTwinStep` interfaces. -/
theorem ordinary_group_closure_fold
    (ht : t.check = .ok ())
    (hR1def : R₁ = closureStoreOf t g R R')
    (hb : OrdinaryBnd.{u} t (· < g) R env₀)
    (hleR : GroupStoreLe R R₁) (hleE : GroupStoreLe R₁ E₀)
    (hG : OrdinaryGroupGraph t env₀ E₀ R R' R₁ g rank fam twin)
    (hstep : ∀ A c, GroupNew R R₁ A → Unclaimed fam A → recordOf R₁ A = some c →
      InLogic c → UnitKind c → fam A = none → twin A = none → UniformUnitStep.{u} t env₀ E₀ A c)
    (hstepFam : ∀ A c rb crb rs, GroupNew R R₁ A → recordOf R₁ A = some c →
      InLogic c → UnitKind c → fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
      UniformFamilyStepStored.{u} t env₀ E₀ R₁ A c rb crb)
    (hstepTwin : ∀ A c B rb crb, GroupNew R R₁ A → recordOf R₁ A = some c → InLogic c →
      twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
      UniformTwinStep.{u} t env₀ E₀ A c rb crb)
    (hstepTwinStored : ∀ A c B, GroupNew R R₁ A → recordOf R₁ A = some c → InLogic c →
      twin A = some B → fam B = none → UniformUnitStep.{u} t env₀ E₀ A c) :
    ∃ env₁, ClosureFoldResult.{u} t R₁ g env₀ env₁ := by
  have htwf : t.wf = true := hb.facts.envInv.tableWf
  obtain ⟨us, hus⟩ := exists_list_of_records_g R₁ (OrdinaryGroupUnit t env₀ R R₁ fam)
    (fun A hA => by obtain ⟨_, _, c, hc, _⟩ := hA; exact ⟨c, hc⟩)
  have hprov₀ : ∀ ci ∈ (claimedEnv env₀).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci := by
    intro ci hci
    rcases hb.shape.reading.provenance ci hci with h1 | h2 | ⟨a, hk⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨a, keptIn_of_storeLe hleR hk⟩)
  have hwhole₀ : ∀ (E : Ixon.Env), StoresAgree R₁ E →
      ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (env₀.find? (keyOf t a)).isSome = true → recordOf E a = some c →
        Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t env₀ B ms :=
    fun E hagree => hb.facts.whole E (storesAgree_of_storeLe hleR hagree)
  have hsf₀ : ∃ famOf, StoredOrdinaryFamilies t R₁ env₀ famOf := by
    obtain ⟨famOf, hsf⟩ := hb.facts.storedFams
    refine ⟨famOf, storedOrdinaryFamilies_lift hleR hG.usedClosed₁ (fun _ h => h)
      hb.facts.envInv.nodup hsf ?_⟩
    intro B cb hB hroute hstB
    cases hRB : recordOf R B with
    | some cbR =>
      have e : cbR = cb := Option.some.inj ((recordOf_of_storeLe hleR hRB).symm.trans hB)
      subst e
      have hrouteR : Route.blockRoute R B = some true :=
        Binding.FamilyRecon.blockRoute_of_sub (fun _ _ => recordOf_of_storeLe hleR)
          hb.shape.usedClosed (by unfold Binding.FamilyFlat.Held; rw [hRB]; rfl) true hroute
      exact hsf.selected B cbR hRB hrouteR hstB
    | none =>
      exfalso
      have hnewB : GroupNew R R₁ B := ⟨by rw [hB]; rfl, hRB⟩
      by_cases hU : Unclaimed fam B
      · have hne := hG.famModeled B cb hnewB hU hB hroute
        cases hfb : fam B with
        | none => exact hne hfb
        | some rb =>
          obtain ⟨-, -, cb', hcb', -, -, x₀, hx₀, hun⟩ := hG.famNew B rb hfb
          have e : cb' = cb := Option.some.inj (hcb'.symm.trans hB)
          subst e
          exact hun (hstB x₀ hx₀)
      · have hcl : ∃ B', fam B' = some B := by
          by_contra h
          exact hU (fun B' hB' => h ⟨B', hB'⟩)
        obtain ⟨B', hB'⟩ := hcl
        obtain ⟨crb, rs, hR, hcrb₁, -⟩ := hG.famRecord B' B hB'
        have e : cb = crb := Option.some.inj (hB.symm.trans hcrb₁)
        subst e
        exact blockRoute_ne_true_of_recrs hcrb₁ hR.muts hR.recs hroute
  have h₀ : OrdinaryGroupFoldInv.{u} t R₁ g env₀ :=
    ⟨hb.facts.envInv, hprov₀, hwhole₀, hb.facts.opsAdmitted, hsf₀⟩
  obtain ⟨env₁, hinv, hext, hdone, -⟩ :=
    (ordinaryGroupFold.{u} t E₀ R₁ g rank fam twin).run h₀
      (group_owns_apart hG hleE hus)
      (group_fresh_at hG hleR hleE hb.facts.whole hus)
      (group_needs_earlier hG hleE hus)
      (group_fold_steps ht hR1def hb.shape.usedClosed hleR hG hleE hus hstep hstepFam hstepTwin hstepTwinStored)
  have hFI : OrdinaryGroupFoldInv.{u} t R₁ g env₁ := hinv
  have hext₁ : ∀ ci ∈ env₀.consts, ci ∈ env₁.consts := hext
  have hkeptOfNewNonBlock : ∀ a c, GroupNew R R₁ a → recordOf R₁ a = some c →
      (∀ ms, c.info ≠ .muts ms) →
      ∃ ci, env₁.find? (keyOf t a) = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci) := by
    intro a c hnewa hca hnm
    by_cases hst : StoredAt t env₀ a
    · obtain ⟨ci, hci, hname⟩ := hst
      have hmemC : ci ∈ (claimedEnv env₀).consts := by
        rw [hb.facts.envInv.clean.claimed]; exact hci
      have hf₁ : env₁.find? (keyOf t a) = some ci := by
        rw [← hname]; exact find_of_mem_nodup_g hFI.inv.nodup (hext₁ ci hci)
      rcases hb.shape.reading.provenance ci hmemC with ⟨tbl, rfl⟩ | hpin | ⟨a', hk⟩
      · exact absurd hname.symm (keyOf_nonAux_g t a tbl.structName .projTable)
      · exact ⟨ci, hf₁, Or.inl hpin⟩
      · rcases hk with ⟨haxK, ci₀, hr, hstA⟩
        have e : a = a' :=
          Assembly.keyOf_injective ht
            (hname.symm.trans ((storedAs_name_g hstA).trans (readsIn_name_g hr)))
        subst e
        exact ⟨ci, hf₁, Or.inr (keptIn_of_storeLe hleR ⟨haxK, ci₀, hr, hstA⟩)⟩
    · have hunitOfNew : ∀ D cd, GroupNew R R₁ D → recordOf R₁ D = some cd →
          UnitKind cd → ConstAddrOf D cd a →
          ∃ ci, env₁.find? (keyOf t a) = some ci ∧
            KeptIn t (recordOf R₁) (fun x => R₁.blobs.get? x) a ci := by
        intro D cd hnewD hcd hkd hcaD
        rcases Classical.em (∃ B, fam B = some D) with ⟨B, hB⟩ | hnc
        · obtain ⟨hnewB, hUB, cB, hcB, hlogB, hkindB, x₀, hx₀, hun⟩ := hG.famNew B D hB
          have hBin : B ∈ us := (hus B).mpr ⟨hnewB, hUB, cB, hcB, hlogB, hkindB, x₀, hx₀, hun⟩
          have hown : OrdinaryOwns E₀ fam B a :=
            ⟨cB, recordOf_of_storeLe hleE hcB, Or.inr ⟨D, cd, hB, recordOf_of_storeLe hleE hcd, hcaD⟩⟩
          obtain ⟨ci, hci, hname, hk⟩ := (hdone B hBin).2 a hown
          have hf := find_of_mem_nodup_g hFI.inv.nodup hci
          rw [hname] at hf
          exact ⟨ci, hf, hk⟩
        · have hU : Unclaimed fam D := fun B hB => hnc ⟨B, hB⟩
          have hDin : D ∈ us :=
            (hus D).mpr ⟨hnewD, hU, cd, hcd, hG.newInLogic D cd hnewD hcd, hkd, a, hcaD, hst⟩
          have hown : OrdinaryOwns E₀ fam D a := ⟨cd, recordOf_of_storeLe hleE hcd, Or.inl hcaD⟩
          obtain ⟨ci, hci, hname, hk⟩ := (hdone D hDin).2 a hown
          have hf := find_of_mem_nodup_g hFI.inv.nodup hci
          rw [hname] at hf
          exact ⟨ci, hf, hk⟩
      rcases kind_cases c with hsa | hpr | ⟨ms, hms⟩
      · have hkd : UnitKind c := by
          rcases hsa with ⟨d, h⟩ | ⟨rc, h⟩ | ⟨ax, h⟩ | ⟨q, h⟩
          · exact Or.inl ⟨d, h⟩
          · exact Or.inr (Or.inl ⟨rc, h⟩)
          · exact (hG.newNotAxiom a c ax hnewa hca h).elim
          · exact (hG.newNotQuot a c q hnewa hca h).elim
        obtain ⟨ci, hf, hk⟩ := hunitOfNew a c hnewa hca hkd (Or.inl ⟨rfl, hsa⟩)
        exact ⟨ci, hf, Or.inr hk⟩
      · obtain ⟨cb, hcb, hconst⟩ := hG.newProjMember a c hnewa hca hpr
        set B := Ix.Cert.ownerOf a c
        have hblock : IsBlock cb := by
          rcases hconst with ⟨hBa, hsb⟩ | ⟨ms, _, _, hms, -, -⟩
          · rw [← hBa, hca] at hcb
            exact (standalone_not_proj (Option.some.inj hcb ▸ hsb) hpr).elim
          · exact ⟨ms, hms⟩
        have hnewB : GroupNew R R₁ B := by
          refine ⟨by rw [hcb]; rfl, ?_⟩
          cases hRB : recordOf R B with
          | none => rfl
          | some cbR =>
            exfalso
            have e : cbR = cb := Option.some.inj ((recordOf_of_storeLe hleR hRB).symm.trans hcb)
            subst e
            rcases hconst with ⟨hBa, hsb⟩ | ⟨ms, i, m, hms, hm, hxm⟩
            · rw [← hBa, hnewa.2] at hRB
              cases hRB
            · obtain ⟨hmemR, hctorR⟩ := hb.shape.usedClosed.2 B cbR ms hRB hms i m hm
              rcases hxm with haEq | ⟨ind, j, hind, hj, haEq⟩
              · rw [haEq] at hnewa; rw [hnewa.2] at hmemR; cases hmemR
              · have hcR := hctorR ind hind j hj
                rw [haEq] at hnewa; rw [hnewa.2] at hcR; cases hcR
        obtain ⟨ci, hf, hk⟩ := hunitOfNew B cb hnewB hcb (Or.inr (Or.inr hblock)) hconst
        exact ⟨ci, hf, Or.inr hk⟩
      · exact (hnm ms hms).elim
  refine ⟨env₁, hext₁, hFI.inv, hFI.prov, ?_, hFI.whole, hFI.opsAdmitted, hFI.storedFams, ?_, ?_⟩
  · intro a ⟨ci₀, hr₁⟩
    obtain ⟨c, hca, hinfo⟩ := hr₁
    cases hRa : recordOf R a with
    | some cR =>
      have hrR : Reads t R a ci₀ := hG.readsDownR a ci₀ (by rw [hRa]; rfl) ⟨c, hca, hinfo⟩
      obtain ⟨ci, hf, hpin | ⟨ci₀', hrR', hst'⟩⟩ := hb.shape.reading.stored a ⟨ci₀, hrR⟩
      · exact ⟨ci, find_of_ext_g hext₁ hFI.inv.nodup hf, Or.inl hpin⟩
      · exact ⟨ci, find_of_ext_g hext₁ hFI.inv.nodup hf,
          Or.inr ⟨ci₀', readsIn_mono_g (fun _ _ => recordOf_of_storeLe hleR) (fun _ _ => hleR.2 _ _) hrR', hst'⟩⟩
    | none =>
      have hnm : ∀ ms, c.info ≠ .muts ms := by
        intro ms hms
        rw [hms] at hinfo
        exact hinfo
      obtain ⟨ci, hf, hpin | hk⟩ := hkeptOfNewNonBlock a c ⟨by rw [hca]; rfl, hRa⟩ hca hnm
      · exact ⟨ci, hf, Or.inl hpin⟩
      · exact ⟨ci, hf, Or.inr hk.2⟩
  · intro a c hca hnm
    cases hRa : recordOf R a with
    | some cR =>
      have e : cR = c := Option.some.inj ((recordOf_of_storeLe hleR hRa).symm.trans hca)
      subst e
      obtain ⟨ci, hci, hname⟩ := hb.facts.allStored a cR hRa hnm
      exact ⟨ci, hext₁ ci hci, hname⟩
    | none =>
      obtain ⟨ci, hf, -⟩ := hkeptOfNewNonBlock a c ⟨by rw [hca]; rfl, hRa⟩ hca hnm
      exact storedAt_of_find_g hf
  · intro r hr hkp hnotru a ha
    have hkey : keyOf t a = .role r := Core.keyOf_of_addressOf htwf ha
    obtain ⟨c, hca, hnm, -, hstoredIfOld⟩ := hG.keptInClosure r hr hkp hnotru a ha
    rw [← hkey]
    cases hRa : recordOf R a with
    | some cR =>
      obtain ⟨ci, hci, hname⟩ := hstoredIfOld (by rw [hRa]; rfl)
      have hmemC : ci ∈ (claimedEnv env₀).consts := by
        rw [hb.facts.envInv.clean.claimed]; exact hci
      have hf₁ : env₁.find? (keyOf t a) = some ci := by
        rw [← hname]; exact find_of_mem_nodup_g hFI.inv.nodup (hext₁ ci hci)
      rcases hb.shape.reading.provenance ci hmemC with ⟨tbl, rfl⟩ | hpin | ⟨a', hk⟩
      · exact absurd hname.symm (keyOf_nonAux_g t a tbl.structName .projTable)
      · exact ⟨ci, hf₁, Or.inl hpin⟩
      · rcases hk with ⟨haxK, ci₀, hr', hstA⟩
        have e : a = a' :=
          Assembly.keyOf_injective ht
            (hname.symm.trans ((storedAs_name_g hstA).trans (readsIn_name_g hr')))
        subst e
        exact ⟨ci, hf₁, Or.inr (keptIn_of_storeLe hleR ⟨haxK, ci₀, hr', hstA⟩)⟩
    | none =>
      exact hkeptOfNewNonBlock a c ⟨by rw [hca]; rfl, hRa⟩ hca hnm

end GroupClosureFold

/-! ## Section 4: Role-unit step (no role unit / operation / standard axiom) & store raise -/

set_option maxRecDepth 100000 in
private theorem groupNeeded_lt_all :
    (List.range 80).all (fun g =>
      (groupNeeded g).all (fun r => decide (Ix.SpecDigest.groupOf r < g))) = true := by
  decide +kernel

private theorem groupNeeded_lt_g {g : Nat} (hg : g < 80) {r : Ix.Kernel.Role}
    (hr : r ∈ groupNeeded g) : Ix.SpecDigest.groupOf r < g := by
  have h1 := List.all_eq_true.mp groupNeeded_lt_all g (List.mem_range.mpr hg)
  exact of_decide_eq_true (List.all_eq_true.mp h1 r hr)

set_option maxRecDepth 100000 in
private theorem roleUnit_group_singleton_all :
    (List.range 80).all (fun g =>
      (roleGroup g).all (fun r =>
        !(r ∈ ordinaryOpRoles || r ∈ standardAxioms) || (roleGroup g == [r]))) = true := by
  decide +kernel

private theorem roleUnit_group_singleton {g : Nat} (hg : g < 80) {r : Ix.Kernel.Role}
    (hr : r ∈ roleGroup g) (hru : r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms) :
    roleGroup g = [r] := by
  have h1 := List.all_eq_true.mp roleUnit_group_singleton_all g (List.mem_range.mpr hg)
  have h2 := List.all_eq_true.mp h1 r hr
  have hdisj : (r ∈ ordinaryOpRoles || r ∈ standardAxioms) = true := by
    rcases hru with h | h <;> simp [h]
  simp only [hdisj, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
  exact h2

private theorem standardAxioms_subset_axiomRoles {r : Ix.Kernel.Role}
    (h : r ∈ standardAxioms) : r ∈ axiomRoles := by
  rcases List.mem_cons.mp h with rfl | h1
  · exact List.mem_cons_self
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · cases h2

private theorem recordOf_ne_of_addsAt {R₁ R' : Ixon.Env} {a x : _root_.Address}
    (hadds : GroupAddsAt R₁ R' a) (hne : x ≠ a) {c : Ixon.Constant}
    (h : recordOf R' x = some c) : recordOf R₁ x = some c := by
  unfold recordOf at h ⊢
  cases hg : R'.consts.get? x with
  | none => rw [hg] at h; cases h
  | some lc =>
    rw [hg] at h
    rcases hadds.2.1 x lc hg with h1 | rfl
    · rw [h1]; exact h
    · exact absurd rfl hne

private theorem readsIn_of_addsAt_nonProjNonBlock {t : RoleTable} {R₁ R' : Ixon.Env}
    {a x : _root_.Address} {cA : Ixon.Constant} {ci₀ : ConstantInfo .anon}
    (hadds : GroupAddsAt R₁ R' a)
    (hcA : recordOf R' a = some cA)
    (hnb : ∀ ms, cA.info ≠ .muts ms) (hnp : ¬ IsProj cA)
    (hne : x ≠ a) (h : Reads t R' x ci₀) : Reads t R₁ x ci₀ := by
  have hblobs : ∀ y b, R'.blobs.get? y = some b → R₁.blobs.get? y = some b :=
    fun y b hb => (hadds.2.2 y b).mp hb
  have hneBlock : ∀ y cy ms, recordOf R' y = some cy → cy.info = .muts ms → y ≠ a := by
    intro y cy ms hy hms rfl
    have e : cy = cA := Option.some.inj (hy.symm.trans hcA)
    exact hnb ms (e ▸ hms)
  have hneProj : ∀ y cy, recordOf R' y = some cy → IsProj cy → y ≠ a := by
    intro y cy hy hp rfl
    have e : cy = cA := Option.some.inj (hy.symm.trans hcA)
    exact hnp (e ▸ hp)
  have hmem : ∀ {y cy B cb ms i m}, MemberAt (recordOf R') y cy B cb ms i m →
      MemberAt (recordOf R₁) y cy B cb ms i m := by
    intro y cy B cb ms i m ⟨hB, hms, hm, hown, h1, h2⟩
    exact ⟨recordOf_ne_of_addsAt hadds (hneBlock B cb ms hB hms) hB, hms, hm, hown, h1, h2⟩
  have hindK : ∀ {k B i ind}, IndKeyAt t (recordOf R') k B i ind →
      IndKeyAt t (recordOf R₁) k B i ind := by
    intro k B i ind ⟨y, cy, p, cb, ms, hk, hy, hinfo, h1, h2, hm⟩
    exact ⟨y, cy, p, cb, ms, hk,
      recordOf_ne_of_addsAt hadds (hneProj y cy hy (Or.inr (Or.inl ⟨p, hinfo⟩))) hy,
      hinfo, h1, h2, hmem hm⟩
  have hrec : ∀ {src : Ixon.Constant}
      {self : Nat → Option (Ix.Kernel.Reader.ReadM (Ix.Kernel.Reader.CName .anon))}
      {name : Key .anon} {rc : Ixon.Recursor} {ci₀ : ConstantInfo .anon},
      RecReads t (recordOf R') (fun y => R'.blobs.get? y) src self name rc ci₀ →
      RecReads t (recordOf R₁) (fun y => R₁.blobs.get? y) src self name rc ci₀ := by
    intro src self name rc ci₀ hrr
    obtain ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hrr
    refine ⟨tyP, ty, kF, kM, B, Bm, i, im, ind, indM, ps, rules, exprReader_mono_g hblobs h1, h2,
      hindK h3, h4, hindK h5, h6, exprReader_mono_g hblobs h7, h8, ?_, h10⟩
    exact List.Forall₂.imp (fun _ _ ⟨rhs, r1, r2⟩ => ⟨rhs, exprReader_mono_g hblobs r1, r2⟩) h9
  obtain ⟨c, hc, hinfo⟩ := h
  refine ⟨c, recordOf_ne_of_addsAt hadds hne hc, ?_⟩
  generalize c.info = info at hinfo ⊢
  cases info with
  | defn d =>
    obtain ⟨h1, ty, val, r1, r2, r3⟩ := hinfo
    exact ⟨h1, ty, val, exprReader_mono_g hblobs r1, exprReader_mono_g hblobs r2, r3⟩
  | axio ax =>
    obtain ⟨h1, h0, ty, r1, r2⟩ := hinfo
    exact ⟨h1, h0, ty, exprReader_mono_g hblobs r1, r2⟩
  | quot q =>
    obtain ⟨ty, r1, r2, r3⟩ := hinfo
    exact ⟨ty, exprReader_mono_g hblobs r1, r2, r3⟩
  | recr rc =>
    obtain ⟨h1, h2⟩ := hinfo
    exact ⟨h1, hrec h2⟩
  | dPrj p =>
    obtain ⟨cb, ms, d, hm, ty, val, r1, r2, r3⟩ := hinfo
    exact ⟨cb, ms, d, hmem hm, ty, val, exprReader_mono_g hblobs r1, exprReader_mono_g hblobs r2, r3⟩
  | iPrj p =>
    obtain ⟨cb, ms, ind, hm, ty, caps, r1, r2⟩ := hinfo
    exact ⟨cb, ms, ind, hmem hm, ty, caps, exprReader_mono_g hblobs r1, r2⟩
  | cPrj p =>
    obtain ⟨cb, ms, ind, ct, hB, h2, h3, h4, h5, h6, h7, h8, ty, r1, r2⟩ := hinfo
    exact ⟨cb, ms, ind, ct, recordOf_ne_of_addsAt hadds (hneBlock _ cb ms hB h2) hB,
      h2, h3, h4, h5, h6, h7, h8, ty, exprReader_mono_g hblobs r1, r2⟩
  | rPrj p =>
    obtain ⟨cb, ms, rc, hm, hr⟩ := hinfo
    exact ⟨cb, ms, rc, hmem hm, hrec hr⟩
  | muts ms => exact False.elim hinfo

/-- Model-free operation role-unit step for group `g` (`roleGroup g = [r]`, `r ∈ ordinaryOpRoles`):
installs the operation's definition via `DeclRunJ` (preserving `UniformEnvInv` via
`uniformEnvInv_of_plainStep`), with zero `.model` companions. -/
def OrdinaryOpRoleStep (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (E₀ : Ixon.Env) (g : Nat) (R R₁ R' : Ixon.Env) (env₁ : Env .anon)
    (r : Ix.Kernel.Role) (a : _root_.Address) : Prop :=
  let _ := (calls, bAddr, E₀, g, R, R₁)
  UniformEnvInv.{u} t env₁ →
    ∃ (ty val : Ix.Kernel.Expr .anon) (hint : Ix.Kernel.ReducibilityHint),
      env₁.find? (.role r) = none ∧
      Decl.DeclNonAux (.defnDecl ⟨.role r, [], ty⟩ val hint) ∧
      DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
        (.defnDecl ⟨.role r, [], ty⟩ val hint)
        ⟨(.defnInfo ⟨.role r, [], ty⟩ val hint) :: env₁.consts⟩ ∧
      (∃ ci₀, Reads t R' a ci₀ ∧ StoredAs (.defnInfo ⟨.role r, [], ty⟩ val hint) ci₀) ∧
      ∃ c d, recordOf R' a = some c ∧ c.info = .defn d

/-- Model-free standard-axiom role-unit step for group `g` (`roleGroup g = [r]`,
`r ∈ standardAxioms`): installs the axiom via `DeclRunJ` (preserving `UniformEnvInv` via
`uniformEnvInv_of_plainStep`) when fresh, or witnesses its stored reading when already present. -/
def OrdinaryAxiomRoleStep (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (E₀ : Ixon.Env) (g : Nat) (R R₁ R' : Ixon.Env) (env₁ : Env .anon)
    (r : Ix.Kernel.Role) (a : _root_.Address) : Prop :=
  let _ := (calls, bAddr, E₀, g, R, R₁)
  UniformEnvInv.{u} t env₁ →
    (∃ c ax, recordOf R' a = some c ∧ c.info = .axio ax) ∧
    (env₁.find? (.role r) = none →
      ∃ (lps : List LevelParam) (ty : Ix.Kernel.Expr .anon),
        Decl.DeclNonAux (.axiomDecl ⟨.role r, lps, ty⟩) ∧
        DeclRunJ rulesJ (BlockRouteJ rulesJ env₁) env₁
          (.axiomDecl ⟨.role r, lps, ty⟩)
          ⟨(.axiomInfo ⟨.role r, lps, ty⟩) :: env₁.consts⟩ ∧
        ∃ ci₀, Reads t R' a ci₀ ∧ StoredAs (.axiomInfo ⟨.role r, lps, ty⟩) ci₀) ∧
    (∀ ci, env₁.find? (.role r) = some ci →
      PinnedBasis ci ∨ ∃ ci₀, Reads t R' a ci₀ ∧ StoredAs ci ci₀)

/-- Helper: lifts `OrdinaryFacts.whole` across a single standalone (non-block, non-projection)
constant addition at `a` with `GroupAddsAt R₁ R' a`. -/
private theorem whole_preserve_of_standalone_role {t : RoleTable} {R₁ R' : Ixon.Env}
    {env₁ : Env .anon} {ciNew : ConstantInfo .anon} {r : Ix.Kernel.Role} {a : _root_.Address}
    {cA : Ixon.Constant}
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (ha : t.addressOf? r = some a)
    (hadds : GroupAddsAt R₁ R' a)
    (hcA : recordOf R' a = some cA)
    (hsa : Standalone cA)
    (hname : ciNew.name = .role r)
    (hnd' : ((⟨ciNew :: env₁.consts⟩ : Env .anon).consts.map (·.name)).Nodup)
    (hwhole₁ : ∀ (E : Ixon.Env), StoresAgree R₁ E →
      ∀ (x B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (env₁.find? (keyOf t x)).isSome = true → recordOf E x = some c →
        Ix.Cert.ownerOf x c = B → B ≠ x → recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t env₁ B ms) :
    ∀ (E : Ixon.Env), StoresAgree R' E →
      ∀ (x B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        ((⟨ciNew :: env₁.consts⟩ : Env .anon).find? (keyOf t x)).isSome = true →
        recordOf E x = some c → Ix.Cert.ownerOf x c = B → B ≠ x →
        recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t ⟨ciNew :: env₁.consts⟩ B ms := by
  have hle : GroupStoreLe R₁ R' := ⟨hadds.1, fun y b hb => (hadds.2.2 y b).mpr hb⟩
  have hkeya : keyOf t a = .role r := Core.keyOf_of_addressOf htwf ha
  intro E hagree x B c cb ms hst hrec hown hne hrecB hms
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hst
  have hmem := Env.find?_mem hci
  have hciName := Env.find?_name hci
  rcases List.mem_cons.mp hmem with rfl | hold
  · have hxa : x = a := Assembly.keyOf_injective ht (hciName.symm.trans (hname.trans hkeya.symm))
    subst hxa
    have hceq : c = cA := hagree.1 x c cA hrec hcA
    subst hceq
    exact absurd (hown.symm.trans (ownerOf_standalone hsa)) hne
  · have hstOld : (env₁.find? (keyOf t x)).isSome = true :=
      find_isSome_of_storedAt_g ⟨ci, hold, hciName⟩
    exact blockStored_mono (fun _ h => List.mem_cons_of_mem _ h) hnd'
      (hwhole₁ E (storesAgree_of_storeLe hle hagree) x B c cb ms hstOld hrec hown hne hrecB hms)

/-- Helper: lifts `TableShape` and `OrdinaryFacts` from `(R₁, env₁)` to `(R', env')` at `g + 1`. -/
private theorem ordinaryBnd_succ_of_parts
    {t : RoleTable} {g : Nat} {R R' : Ixon.Env} {env₀ env₁ env' : Env .anon}
    (hg : g < 80) (hall : AllBound t)
    (hb : OrdinaryBnd.{u} t (· < g) R env₀)
    (hleR : GroupStoreLe R R')
    (hext01 : ∀ ci ∈ env₀.consts, ci ∈ env₁.consts)
    (hext1' : ∀ ci ∈ env₁.consts, ci ∈ env'.consts)
    (hhashed : EnvSelfHashed R') (husedClosed : UsedClosed R')
    (hcommitted : AgreesCommitted R')
    (hzeroFree : R'.consts.get? Ix.HostAdmission.Merkle.padding = none ∧
      R'.blobs.get? Ix.HostAdmission.Merkle.padding = none)
    (hinv' : UniformEnvInv.{u} t env')
    (hprov' : ∀ ci ∈ (claimedEnv env').consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (recordOf R') (fun x => R'.blobs.get? x) a ci)
    (hstored' : ∀ a, (∃ ci₀, Reads t R' a ci₀) →
      ∃ ci, env'.find? (keyOf t a) = some ci ∧
        (PinnedBasis ci ∨ ∃ ci₀, Reads t R' a ci₀ ∧ StoredAs ci ci₀))
    (hwhole' : ∀ (E : Ixon.Env), StoresAgree R' E →
      ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (env'.find? (keyOf t a)).isSome = true → recordOf E a = some c →
        Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t env' B ms)
    (hops' : ∀ r ∈ RoleOps.opRoles, (env'.find? (.role r)).isSome = true →
      Ix.SpecDigest.groupOf r < g + 1)
    (hlvp' : OrdinaryLevelsParams t R')
    (hsf' : ∃ famOf, StoredOrdinaryFamilies t R' env' famOf)
    (hallStored' : ∀ a c, recordOf R' a = some c → (∀ ms, c.info ≠ .muts ms) → StoredAt t env' a)
    (hkeptG : ∀ r ∈ roleGroup g, (keptRole r ∨ r ∈ IxVM.Consistency.preludeRoles) →
      ∀ a, t.addressOf? r = some a →
      ∃ ci, env'.find? (.role r) = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (recordOf R') (fun x => R'.blobs.get? x) a ci)) :
    OrdinaryBnd.{u} t (· < g + 1) R' env' := by
  have hext0' : ∀ ci ∈ env₀.consts, ci ∈ env'.consts := fun ci h => hext1' ci (hext01 ci h)
  refine ⟨{
    needsClosed := fun k hk r hr => Nat.lt_trans (groupNeeded_lt_g (by omega) hr) hk
    bound := fun _ _ r _ => hall r
    prelude := hb.shape.prelude
    literals := hb.shape.literals
    hashed := hhashed
    usedClosed := husedClosed
    committed := hcommitted
    zeroFree := hzeroFree
    kept := fun k r a hk hr hkr ha => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · obtain ⟨ci, hf, hpin | hkR⟩ := hb.shape.kept k r a hlt hr hkr ha
        · exact ⟨ci, find_of_ext_g hext0' hinv'.nodup hf, Or.inl hpin⟩
        · exact ⟨ci, find_of_ext_g hext0' hinv'.nodup hf, Or.inr (keptIn_of_storeLe hleR hkR)⟩
      · exact hkeptG r hr (Or.inl hkr) a ha
    reading := {
      nodup := hinv'.nodup
      provenance := hprov'
      stored := hstored' }
    pins := fun kind ci hci => hext0' ci (hb.shape.pins kind ci hci)
    preludeKept := fun k r a hk hr hpr ha => by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · obtain ⟨ci, hf, hpin | hkR⟩ := hb.shape.preludeKept k r a hlt hr hpr ha
        · exact ⟨ci, find_of_ext_g hext0' hinv'.nodup hf, Or.inl hpin⟩
        · exact ⟨ci, find_of_ext_g hext0' hinv'.nodup hf, Or.inr (keptIn_of_storeLe hleR hkR)⟩
      · exact hkeptG r hr (Or.inr hpr) a ha
    model := hinv'.model }, ⟨hinv', hwhole', hops', hlvp', hsf', hallStored'⟩⟩

set_option maxRecDepth 100000 in
private theorem groupOf_of_mem_roleGroup_all_og :
    (List.range 80).all (fun g =>
      (roleGroup g).all (fun r => decide (Ix.SpecDigest.groupOf r = g))) = true := by
  decide +kernel

private theorem groupOf_of_mem_roleGroup_og {g : Nat} (hg : g < 80) {r : Ix.Kernel.Role}
    (hr : r ∈ roleGroup g) : Ix.SpecDigest.groupOf r = g := by
  have h1 := List.all_eq_true.mp groupOf_of_mem_roleGroup_all_og g (List.mem_range.mpr hg)
  exact of_decide_eq_true (List.all_eq_true.mp h1 r hr)

private theorem standardAxioms_disjoint_opRoles_og {r : Ix.Kernel.Role}
    (hs : r ∈ standardAxioms) (ho : r ∈ RoleOps.opRoles) : False := by
  rcases List.mem_cons.mp hs with rfl | hs'
  · simp [RoleOps.opRoles] at ho
  · rcases List.mem_cons.mp hs' with rfl | hs''
    · simp [RoleOps.opRoles] at ho
    · cases hs''

private theorem storedFams_lift_addsStandalone_og {t : RoleTable} {R₁ R' : Ixon.Env}
    {env₁ env' : Env .anon} {a : _root_.Address} {cA : Ixon.Constant}
    (ht : t.check = .ok ())
    (hused₁ : UsedClosed R₁) (hused' : UsedClosed R')
    (hadds : GroupAddsAt R₁ R' a)
    (hcA : recordOf R' a = some cA) (hnb : ∀ ms, cA.info ≠ .muts ms) (hnp : ¬ IsProj cA)
    (hext : ∀ ci ∈ env₁.consts, ci ∈ env'.consts)
    (hnd' : (env'.consts.map (·.name)).Nodup)
    (hnewName : ∀ ci ∈ env'.consts, ci ∈ env₁.consts ∨ ci.name = keyOf t a)
    (hsf₁ : ∃ famOf, StoredOrdinaryFamilies t R₁ env₁ famOf) :
    ∃ famOf, StoredOrdinaryFamilies t R' env' famOf := by
  have hle1' : GroupStoreLe R₁ R' := ⟨hadds.1, fun y b hb => (hadds.2.2 y b).mpr hb⟩
  obtain ⟨famOf, hsf⟩ := hsf₁
  refine ⟨famOf, storedOrdinaryFamilies_lift hle1' hused' hext hnd' hsf ?_⟩
  intro B cb hB hroute hstB
  have hBa : B ≠ a := by
    rintro rfl
    have e : cb = cA := Option.some.inj (hB.symm.trans hcA)
    subst e
    exact blockRoute_ne_true_of_not_muts hcA hnb hroute
  have hB1 : recordOf R₁ B = some cb := recordOf_ne_of_addsAt hadds hBa hB
  have hroute1 : Route.blockRoute R₁ B = some true :=
    Binding.FamilyRecon.blockRoute_of_sub (fun _ _ => recordOf_of_storeLe hle1') hused₁
      (by unfold Binding.FamilyFlat.Held; rw [hB1]; rfl) true hroute
  refine hsf.selected B cb hB1 hroute1 (fun x hx => ?_)
  obtain ⟨ci, hci, hname⟩ := hstB x hx
  rcases hnewName ci hci with hold | hna
  · exact ⟨ci, hold, hname⟩
  · exfalso
    have hxa : x = a := Assembly.keyOf_injective ht (hname.symm.trans hna)
    subst hxa
    rcases hx with ⟨rfl, -⟩ | ⟨ms, i, m, hms, hm, hxm⟩
    · exact hBa rfl
    · obtain ⟨hmem, hctor⟩ := hused₁.2 B cb ms hB1 hms i m hm
      rcases hxm with rfl | ⟨ind, j, hind, hj, rfl⟩
      · have hproj := recordOf_of_storeLe hle1' hmem
        have e : cA = memberProjection B i m := Option.some.inj (hcA.symm.trans hproj)
        exact hnp (e ▸ memberProjection_isProj B i m)
      · have hproj := recordOf_of_storeLe hle1' (hctor ind hind j hj)
        have e : cA = constructorProjection B i j := Option.some.inj (hcA.symm.trans hproj)
        exact hnp (e ▸ constructorProjection_isProj B i j)

/-- **Role-unit step & store raise from `(R₁, env₁)` to `(R', env')`** at group `g` (`6 ≤ g < 80`):
handles all three cases — no new role unit (unconditional store congruence), operation role unit,
and standard axiom role unit — preserving `OrdinaryBnd.{u} t (· < g + 1) R' env'`. -/
theorem ordinary_group_role_step
    {calls : List (Call F)} {bAddr : _root_.Address} {t : RoleTable} {E₀ R R' : Ixon.Env}
    {g : Nat} {env₀ env₁ : Env .anon}
    (hg : g < 80) (ht : t.check = .ok ()) (hall : AllBound t)
    (hb : OrdinaryBnd.{u} t (· < g) R env₀)
    (hleR : GroupStoreLe R R')
    (hhashed : EnvSelfHashed R') (husedClosed : UsedClosed R')
    (husedClosed₁ : UsedClosed (closureStoreOf t g R R'))
    (hcommitted : AgreesCommitted R')
    (hzeroFree : R'.consts.get? Ix.HostAdmission.Merkle.padding = none ∧
      R'.blobs.get? Ix.HostAdmission.Merkle.padding = none)
    (hlvp : OrdinaryLevelsParams t R')
    (hclos : ClosureFoldResult.{u} t (closureStoreOf t g R R') g env₀ env₁)
    (hOldRole : ∀ r ∈ roleGroup g, (r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms) →
      ∀ a, t.addressOf? r = some a → ¬ GroupNew R R' a → StoredAt t env₀ a)
    (hOpStep : ∀ r a, roleGroup g = [r] → r ∈ ordinaryOpRoles → t.addressOf? r = some a →
      GroupAddsAt (closureStoreOf t g R R') R' a →
      OrdinaryOpRoleStep.{u} calls bAddr t E₀ g R (closureStoreOf t g R R') R' env₁ r a)
    (hAxStep : ∀ r a, roleGroup g = [r] → r ∈ standardAxioms → t.addressOf? r = some a →
      GroupAddsAt (closureStoreOf t g R R') R' a →
      OrdinaryAxiomRoleStep.{u} calls bAddr t E₀ g R (closureStoreOf t g R R') R' env₁ r a) :
    ∃ env', (∀ ci ∈ env₁.consts, ci ∈ env'.consts) ∧
      OrdinaryBnd.{u} t (· < g + 1) R' env' := by
  let R₁ := closureStoreOf t g R R'
  have htwf : t.wf = true := hb.facts.envInv.tableWf
  have hle1' : GroupStoreLe R₁ R' := closureStoreOf_le_right
  by_cases hru : ∃ a, GroupRoleUnitAt t g a ∧ GroupNew R R' a
  · obtain ⟨a, ⟨r, hr, ha, hkind⟩, _⟩ := hru
    have hgrp : roleGroup g = [r] := roleUnit_group_singleton hg hr hkind
    have hkeya : keyOf t a = .role r := Core.keyOf_of_addressOf htwf ha
    have hadds : GroupAddsAt R₁ R' a := by
      refine ⟨hle1'.1, fun x lc hx => ?_, fun _ _ => Iff.rfl⟩
      by_cases hxa : x = a
      · exact Or.inr hxa
      · left
        refine ordinaryRecordsAt_consts_g.mpr ⟨?_, hx⟩
        rintro ⟨⟨r', hr', ha', -⟩, -⟩
        rw [hgrp, List.mem_singleton] at hr'
        subst hr'
        rw [ha] at ha'
        exact hxa (Option.some.inj ha').symm
    rcases hkind with hop | hstd
    · -- Case 2: Operation role unit (standalone safe definition)
      obtain ⟨ty, val, hint, hfresh, hnonAux, hrunDecl, ⟨ci₀, hr', hst'⟩, ⟨cA, dA, hcA, hdA⟩⟩ :=
        hOpStep r a hgrp hop ha hadds hclos.envInv
      let ciNew : ConstantInfo .anon := .defnInfo ⟨.role r, [], ty⟩ val hint
      let env' : Env .anon := ⟨ciNew :: env₁.consts⟩
      have hndNew : ([ciNew].map (·.name)).Nodup := List.nodup_singleton _
      have hfreshNew : ∀ ci ∈ [ciNew], env₁.find? ci.name = none := by
        intro ci hci
        rw [List.mem_singleton.mp hci]
        exact hfresh
      have hcleanNew : ∀ ci ∈ [ciNew], isModelAux ci = false := by
        intro ci hci
        rw [List.mem_singleton.mp hci]
        rfl
      have hinv' : UniformEnvInv.{u} t env' :=
        uniformEnvInv_of_plainStep hclos.envInv hnonAux hrunDecl hndNew hfreshNew hcleanNew
      have hself : env'.find? (.role r) = some ciNew := by
        change (⟨ciNew :: env₁.consts⟩ : Env .anon).find? (.role r) = some ciNew
        rw [Env.find?_cons]
        exact ite_eq_left rfl
      have hkeptNew : KeptIn t (recordOf R') (fun x => R'.blobs.get? x) a ciNew := by
        refine ⟨fun c' ax hc' hinfo => ?_, ci₀, hr', hst'⟩
        have e : cA = c' := Option.some.inj (hcA.symm.trans hc')
        rw [← e, hdA] at hinfo
        cases hinfo
      have hsa : Standalone cA := Or.inl ⟨dA, hdA⟩
      have hnb : ∀ ms, cA.info ≠ .muts ms := fun ms h => by rw [hdA] at h; cases h
      have hnp : ¬ IsProj cA := standalone_not_proj hsa
      refine ⟨env', fun ci hci => List.mem_cons_of_mem _ hci, ?_⟩
      refine ordinaryBnd_succ_of_parts hg hall hb hleR hclos.ext
        (fun ci hci => List.mem_cons_of_mem _ hci) hhashed husedClosed hcommitted hzeroFree hinv'
        ?_ ?_ ?_ ?_ hlvp ?_ ?_ ?_
      · intro ci hci
        rw [hinv'.clean.claimed] at hci
        rcases List.mem_cons.mp hci with rfl | hold
        · exact Or.inr (Or.inr ⟨a, hkeptNew⟩)
        · have holdC : ci ∈ (claimedEnv env₁).consts := by
            rw [hclos.envInv.clean.claimed]; exact hold
          rcases hclos.prov ci holdC with h1 | h2 | ⟨x, hk⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨x, keptIn_of_storeLe hle1' hk⟩)
      · intro x ⟨ci₀', hrx⟩
        by_cases hxa : x = a
        · subst hxa
          rw [hkeya]
          exact ⟨ciNew, hself, Or.inr ⟨ci₀, hr', hst'⟩⟩
        · have hr1 := readsIn_of_addsAt_nonProjNonBlock hadds hcA hnb hnp hxa hrx
          obtain ⟨ci, hf, hpin | ⟨ci₀'', hr1', hst''⟩⟩ := hclos.stored x ⟨ci₀', hr1⟩
          · exact ⟨ci, find_of_ext_g (fun _ h => List.mem_cons_of_mem _ h) hinv'.nodup hf, Or.inl hpin⟩
          · exact ⟨ci, find_of_ext_g (fun _ h => List.mem_cons_of_mem _ h) hinv'.nodup hf,
              Or.inr ⟨ci₀'', readsIn_mono_g (fun _ _ => recordOf_of_storeLe hle1')
                (fun _ _ => hle1'.2 _ _) hr1', hst''⟩⟩
      · exact whole_preserve_of_standalone_role ht htwf ha hadds hcA hsa rfl hinv'.nodup hclos.whole
      · intro r' hr' hfd
        obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfd
        have hmem := Env.find?_mem hci
        have hname := Env.find?_name hci
        rcases List.mem_cons.mp hmem with rfl | hold
        · have er : r = r' := Ix.Kernel.Key.role.inj hname
          subst er
          rw [groupOf_of_mem_roleGroup_og hg hr]
          exact Nat.lt_succ_self g
        · have hf1 := find_of_mem_nodup_g hclos.envInv.nodup hold
          rw [hname] at hf1
          exact Nat.lt_succ_of_lt (hclos.opsAdmitted r' hr' (by rw [hf1]; rfl))
      · exact storedFams_lift_addsStandalone_og ht husedClosed₁ husedClosed hadds hcA hnb hnp
          (fun _ h => List.mem_cons_of_mem _ h) hinv'.nodup
          (fun ci hci => by
            rcases List.mem_cons.mp hci with rfl | hold
            · exact Or.inr hkeya.symm
            · exact Or.inl hold)
          hclos.storedFams
      · intro x cx hx hnm
        by_cases hxa : x = a
        · subst hxa; exact ⟨ciNew, Env.find?_mem hself, (Env.find?_name hself).trans hkeya.symm⟩
        · obtain ⟨ci, hci, hname⟩ := hclos.allStored x cx (recordOf_ne_of_addsAt hadds hxa hx) hnm
          exact ⟨ci, List.mem_cons_of_mem _ hci, hname⟩
      · intro r' hr' _ a' ha'
        rw [hgrp, List.mem_singleton] at hr'
        subst hr'
        have ea : a' = a := Option.some.inj (ha'.symm.trans ha)
        subst ea
        exact ⟨ciNew, hself, Or.inr hkeptNew⟩
    · -- Case 3: Standard axiom role unit (`propext` or `Classical.choice`)
      obtain ⟨⟨cA, axA, hcA, hdA⟩, hfreshAx, hstoredAx⟩ :=
        hAxStep r a hgrp hstd ha hadds hclos.envInv
      have hsa : Standalone cA := Or.inr (Or.inr (Or.inl ⟨axA, hdA⟩))
      have hnb : ∀ ms, cA.info ≠ .muts ms := fun ms h => by rw [hdA] at h; cases h
      have hnp : ¬ IsProj cA := standalone_not_proj hsa
      cases hf : env₁.find? (.role r) with
      | none =>
        obtain ⟨lps, ty, hnonAux, hrunDecl, ⟨ci₀, hr', hst'⟩⟩ := hfreshAx hf
        let ciNew : ConstantInfo .anon := .axiomInfo ⟨.role r, lps, ty⟩
        let env' : Env .anon := ⟨ciNew :: env₁.consts⟩
        have hndNew : ([ciNew].map (·.name)).Nodup := List.nodup_singleton _
        have hfreshNew : ∀ ci ∈ [ciNew], env₁.find? ci.name = none := by
          intro ci hci
          rw [List.mem_singleton.mp hci]
          exact hf
        have hcleanNew : ∀ ci ∈ [ciNew], isModelAux ci = false := by
          intro ci hci
          rw [List.mem_singleton.mp hci]
          rfl
        have hinv' : UniformEnvInv.{u} t env' :=
          uniformEnvInv_of_plainStep hclos.envInv hnonAux hrunDecl hndNew hfreshNew hcleanNew
        have hself : env'.find? (.role r) = some ciNew := by
          change (⟨ciNew :: env₁.consts⟩ : Env .anon).find? (.role r) = some ciNew
          rw [Env.find?_cons]
          exact ite_eq_left rfl
        have hkeptNew : KeptIn t (recordOf R') (fun x => R'.blobs.get? x) a ciNew :=
          ⟨fun _ _ _ _ => ⟨r, standardAxioms_subset_axiomRoles hstd, hkeya⟩, ci₀, hr', hst'⟩
        refine ⟨env', fun ci hci => List.mem_cons_of_mem _ hci, ?_⟩
        refine ordinaryBnd_succ_of_parts hg hall hb hleR hclos.ext
          (fun ci hci => List.mem_cons_of_mem _ hci) hhashed husedClosed hcommitted hzeroFree hinv'
          ?_ ?_ ?_ ?_ hlvp ?_ ?_ ?_
        · intro ci hci
          rw [hinv'.clean.claimed] at hci
          rcases List.mem_cons.mp hci with rfl | hold
          · exact Or.inr (Or.inr ⟨a, hkeptNew⟩)
          · have holdC : ci ∈ (claimedEnv env₁).consts := by
              rw [hclos.envInv.clean.claimed]; exact hold
            rcases hclos.prov ci holdC with h1 | h2 | ⟨x, hk⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨x, keptIn_of_storeLe hle1' hk⟩)
        · intro x ⟨ci₀', hrx⟩
          by_cases hxa : x = a
          · subst hxa
            rw [hkeya]
            exact ⟨ciNew, hself, Or.inr ⟨ci₀, hr', hst'⟩⟩
          · have hr1 := readsIn_of_addsAt_nonProjNonBlock hadds hcA hnb hnp hxa hrx
            obtain ⟨ci, hf', hpin | ⟨ci₀'', hr1', hst''⟩⟩ := hclos.stored x ⟨ci₀', hr1⟩
            · exact ⟨ci, find_of_ext_g (fun _ h => List.mem_cons_of_mem _ h) hinv'.nodup hf',
                Or.inl hpin⟩
            · exact ⟨ci, find_of_ext_g (fun _ h => List.mem_cons_of_mem _ h) hinv'.nodup hf',
                Or.inr ⟨ci₀'', readsIn_mono_g (fun _ _ => recordOf_of_storeLe hle1')
                  (fun _ _ => hle1'.2 _ _) hr1', hst''⟩⟩
        · exact whole_preserve_of_standalone_role ht htwf ha hadds hcA hsa rfl hinv'.nodup hclos.whole
        · intro r' hr' hfd
          obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hfd
          have hmem := Env.find?_mem hci
          have hname := Env.find?_name hci
          rcases List.mem_cons.mp hmem with rfl | hold
          · have er : r = r' := Ix.Kernel.Key.role.inj hname
            subst er
            exact (standardAxioms_disjoint_opRoles_og hstd hr').elim
          · have hf1 := find_of_mem_nodup_g hclos.envInv.nodup hold
            rw [hname] at hf1
            exact Nat.lt_succ_of_lt (hclos.opsAdmitted r' hr' (by rw [hf1]; rfl))
        · exact storedFams_lift_addsStandalone_og ht husedClosed₁ husedClosed hadds hcA hnb hnp
            (fun _ h => List.mem_cons_of_mem _ h) hinv'.nodup
            (fun ci hci => by
              rcases List.mem_cons.mp hci with rfl | hold
              · exact Or.inr hkeya.symm
              · exact Or.inl hold)
            hclos.storedFams
        · intro x cx hx hnm
          by_cases hxa : x = a
          · subst hxa; exact ⟨ciNew, Env.find?_mem hself, (Env.find?_name hself).trans hkeya.symm⟩
          · obtain ⟨ci, hci, hname⟩ := hclos.allStored x cx (recordOf_ne_of_addsAt hadds hxa hx) hnm
            exact ⟨ci, List.mem_cons_of_mem _ hci, hname⟩
        · intro r' hr' _ a' ha'
          rw [hgrp, List.mem_singleton] at hr'
          subst hr'
          have ea : a' = a := Option.some.inj (ha'.symm.trans ha)
          subst ea
          exact ⟨ciNew, hself, Or.inr hkeptNew⟩
      | some ci =>
        have hres := hstoredAx ci hf
        refine ⟨env₁, fun _ h => h, ?_⟩
        refine ordinaryBnd_succ_of_parts hg hall hb hleR hclos.ext (fun _ h => h)
          hhashed husedClosed hcommitted hzeroFree hclos.envInv ?_ ?_ ?_
          (fun r' hr' hfd => Nat.lt_succ_of_lt (hclos.opsAdmitted r' hr' hfd)) hlvp ?_ ?_ ?_
        · intro ci' hci'
          rcases hclos.prov ci' hci' with h1 | h2 | ⟨x, hk⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨x, keptIn_of_storeLe hle1' hk⟩)
        · intro x ⟨ci₀', hrx⟩
          by_cases hxa : x = a
          · subst hxa
            rw [hkeya]
            exact ⟨ci, hf, hres⟩
          · have hr1 := readsIn_of_addsAt_nonProjNonBlock hadds hcA hnb hnp hxa hrx
            obtain ⟨ci', hf', hpin | ⟨ci₀'', hr1', hst''⟩⟩ := hclos.stored x ⟨ci₀', hr1⟩
            · exact ⟨ci', hf', Or.inl hpin⟩
            · exact ⟨ci', hf',
                Or.inr ⟨ci₀'', readsIn_mono_g (fun _ _ => recordOf_of_storeLe hle1')
                  (fun _ _ => hle1'.2 _ _) hr1', hst''⟩⟩
        · exact fun E hagree => hclos.whole E (storesAgree_of_storeLe hle1' hagree)
        · exact storedFams_lift_addsStandalone_og ht husedClosed₁ husedClosed hadds hcA hnb hnp
            (fun _ h => h) hclos.envInv.nodup (fun _ h => Or.inl h) hclos.storedFams
        · intro x cx hx hnm
          by_cases hxa : x = a
          · subst hxa; exact ⟨ci, Env.find?_mem hf, (Env.find?_name hf).trans hkeya.symm⟩
          · exact hclos.allStored x cx (recordOf_ne_of_addsAt hadds hxa hx) hnm
        · intro r' hr' _ a' ha'
          rw [hgrp, List.mem_singleton] at hr'
          subst r'
          have ea : a' = a := Option.some.inj (ha'.symm.trans ha)
          subst ea
          rcases hres with hpin | ⟨ci₀, hr', hst'⟩
          · exact ⟨ci, hf, Or.inl hpin⟩
          · exact ⟨ci, hf, Or.inr ⟨fun _ _ _ _ => ⟨r, standardAxioms_subset_axiomRoles hstd, hkeya⟩,
              ci₀, hr', hst'⟩⟩
  · -- Case 1: No new role unit in group `g`: `R₁` and `R'` have identical entries (store congruence)
    have hle'1 : GroupStoreLe R' R₁ := by
      refine ⟨fun x lc hx => ordinaryRecordsAt_consts_g.mpr ⟨?_, hx⟩, fun _ _ hb => hb⟩
      rintro ⟨hru', hnew'⟩
      exact hru ⟨x, hru', hnew'⟩
    refine ⟨env₁, fun _ h => h, ?_⟩
    refine ordinaryBnd_succ_of_parts hg hall hb hleR hclos.ext (fun _ h => h)
      hhashed husedClosed hcommitted hzeroFree hclos.envInv ?_ ?_ ?_
      (fun r' hr' hfd => Nat.lt_succ_of_lt (hclos.opsAdmitted r' hr' hfd)) hlvp ?_ ?_ ?_
    · intro ci hci
      rcases hclos.prov ci hci with h1 | h2 | ⟨x, hk⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨x, keptIn_of_storeLe hle1' hk⟩)
    · intro x ⟨ci₀', hrx⟩
      have hr1 := readsIn_mono_g (fun _ _ => recordOf_of_storeLe hle'1) (fun _ _ => hle'1.2 _ _) hrx
      obtain ⟨ci, hf, hpin | ⟨ci₀'', hr1', hst''⟩⟩ := hclos.stored x ⟨ci₀', hr1⟩
      · exact ⟨ci, hf, Or.inl hpin⟩
      · exact ⟨ci, hf,
          Or.inr ⟨ci₀'', readsIn_mono_g (fun _ _ => recordOf_of_storeLe hle1')
            (fun _ _ => hle1'.2 _ _) hr1', hst''⟩⟩
    · exact fun E hagree => hclos.whole E (storesAgree_of_storeLe hle1' hagree)
    · obtain ⟨famOf, hsf⟩ := hclos.storedFams
      refine ⟨famOf, storedOrdinaryFamilies_lift hle1' husedClosed (fun _ h => h) hclos.envInv.nodup hsf ?_⟩
      intro B cb hB hroute hstB
      have hB1 : recordOf R₁ B = some cb := recordOf_of_storeLe hle'1 hB
      have hroute1 : Route.blockRoute R₁ B = some true :=
        Binding.FamilyRecon.blockRoute_of_sub (fun _ _ => recordOf_of_storeLe hle1') husedClosed₁
          (by unfold Binding.FamilyFlat.Held; rw [hB1]; rfl) true hroute
      exact hsf.selected B cb hB1 hroute1 hstB
    · intro x cx hx hnm
      exact hclos.allStored x cx (recordOf_of_storeLe hle'1 hx) hnm
    · intro r hr hkp a ha
      by_cases hru' : r ∈ ordinaryOpRoles ∨ r ∈ standardAxioms
      · have hnotNew : ¬ GroupNew R R' a := fun hn => hru ⟨a, ⟨r, hr, ha, hru'⟩, hn⟩
        have hkeya : keyOf t a = .role r := Core.keyOf_of_addressOf htwf ha
        obtain ⟨ci, hci, hname⟩ := hOldRole r hr hru' a ha hnotNew
        have hmemC : ci ∈ (claimedEnv env₀).consts := by
          rw [hb.facts.envInv.clean.claimed]; exact hci
        have hf₁ : env₁.find? (.role r) = some ci := by
          rw [← hkeya, ← hname]
          exact find_of_mem_nodup_g hclos.envInv.nodup (hclos.ext ci hci)
        rcases hb.shape.reading.provenance ci hmemC with ⟨tbl, rfl⟩ | hpin | ⟨a', hk⟩
        · exact absurd hname.symm (keyOf_nonAux_g t a tbl.structName .projTable)
        · exact ⟨ci, hf₁, Or.inl hpin⟩
        · rcases hk with ⟨haxK, ci₀, hr', hstA⟩
          have e : a = a' :=
            Assembly.keyOf_injective ht
              (hname.symm.trans ((storedAs_name_g hstA).trans (readsIn_name_g hr')))
          subst e
          exact ⟨ci, hf₁, Or.inr (keptIn_of_storeLe hleR ⟨haxK, ci₀, hr', hstA⟩)⟩
      · obtain ⟨ci, hf, hpin | hk⟩ := hclos.groupKept r hr hkp hru' a ha
        · exact ⟨ci, hf, Or.inl hpin⟩
        · exact ⟨ci, hf, Or.inr (keptIn_of_storeLe hle1' hk)⟩

/-! ## Section 5: Discharging `OrdinaryGroupStep` and `CircuitComposed` -/

/-- Unified group-step obligations for group `g` (`6 ≤ g < 80`) of `OrdinaryBindingRun'`:
- `graph`: the group's closure graph (`OrdinaryGroupGraph`) over `R₁ := closureStoreOf t g (Rs g) (Rs (g + 1))`
- `unitStep` / `familyStep` / `twinStep` / `twinStoredStep`: the exact same
  `UniformUnitStep` / `UniformFamilyStep` / `UniformTwinStep` interfaces used by
  `OrdinaryTypingSteps`
- `opRoleStep` / `axiomRoleStep`: the role-unit install steps for operation / standard-axiom groups. -/
structure OrdinaryGroupStepObligations (calls : List (Call F)) (bAddr : _root_.Address)
    (t : RoleTable) (E₀ : Ixon.Env) (Rs : Nat → Ixon.Env) (g : Nat)
    (recs : List (Claim.TopRec calls bAddr t (some (RoleVal.groupValLimit g))))
    (env : Env .anon) : Prop where
  graph : ∃ (rank : _root_.Address → Nat) (fam twin : _root_.Address → Option _root_.Address),
    let R := Rs g
    let R' := Rs (g + 1)
    let R₁ := closureStoreOf t g R R'
    OrdinaryGroupGraph t env E₀ R R' R₁ g rank fam twin ∧
    (∀ A c, GroupNew R R₁ A → Unclaimed fam A → recordOf R₁ A = some c →
      InLogic c → UnitKind c → fam A = none → twin A = none →
      UniformUnitStep.{u} t env E₀ A c) ∧
    (∀ A c rb crb rs, GroupNew R R₁ A → recordOf R₁ A = some c →
      InLogic c → UnitKind c → fam A = some rb → OrdinaryFamRecRecord E₀ rb crb rs →
      UniformFamilyStepStored.{u} t env E₀ R₁ A c rb crb) ∧
    (∀ A c B rb crb, GroupNew R R₁ A → recordOf R₁ A = some c → InLogic c →
      twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
      UniformTwinStep.{u} t env E₀ A c rb crb) ∧
    (∀ A c B, GroupNew R R₁ A → recordOf R₁ A = some c → InLogic c →
      twin A = some B → fam B = none →
      UniformUnitStep.{u} t env E₀ A c)
  opRoleStep : ∀ env₁ r a, roleGroup g = [r] → r ∈ ordinaryOpRoles → t.addressOf? r = some a →
    GroupAddsAt (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) a →
    OrdinaryOpRoleStep.{u} calls bAddr t E₀ g (Rs g) (closureStoreOf t g (Rs g) (Rs (g + 1)))
      (Rs (g + 1)) env₁ r a
  axiomRoleStep : ∀ env₁ r a, roleGroup g = [r] → r ∈ standardAxioms → t.addressOf? r = some a →
    GroupAddsAt (closureStoreOf t g (Rs g) (Rs (g + 1))) (Rs (g + 1)) a →
    OrdinaryAxiomRoleStep.{u} calls bAddr t E₀ g (Rs g) (closureStoreOf t g (Rs g) (Rs (g + 1)))
      (Rs (g + 1)) env₁ r a

/-- **Discharges hypothesis 4 (`OrdinaryGroupStep.{u} OrdinaryBindingRun' calls`)** from the
shared `UniformUnitStep` / `UniformFamilyStep` / `UniformTwinStep` interfaces and the role-unit
steps. -/
theorem ordinaryGroupStep_of_unitSteps (calls : List (Call F))
    (hObl : ∀ bAddr t E₀ Rs, OrdinaryBindingRun' calls bAddr t E₀ Rs → AllBound t →
      ∀ g, 6 ≤ g → g < 80 →
        ∀ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs →
          ∀ env, OrdinaryBnd.{u} t (· < g) (Rs g) env →
            OrdinaryGroupStepObligations.{u} calls bAddr t E₀ Rs g recs env) :
    OrdinaryGroupStep.{u} OrdinaryBindingRun' calls := by
  intro bAddr t E₀ Rs hrun hall g hg6 hg recs hcl env hb
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have hleR : GroupStoreLe (Rs g) (Rs (g + 1)) := by
    rw [hrun.rsDef g, hrun.rsDef (g + 1)]
    exact ordinaryGroupStore'_mono hrun.basisLoaded hg6
  have hleE' : GroupStoreLe (Rs (g + 1)) E₀ := by
    rw [hrun.rsDef (g + 1)]
    exact ordinaryGroupStore'_loaded hrun.basisLoaded (by omega)
  have hle1 : GroupStoreLe (Rs g) (closureStoreOf t g (Rs g) (Rs (g + 1))) :=
    closureStoreOf_le_left hleR
  have hle1E : GroupStoreLe (closureStoreOf t g (Rs g) (Rs (g + 1))) E₀ :=
    ⟨fun x lc h => hleE'.1 x lc (closureStoreOf_le_right.1 x lc h),
     fun x b h => hleE'.2 x b (closureStoreOf_le_right.2 x b h)⟩
  have hhashed : EnvSelfHashed (Rs (g + 1)) := by
    rw [hrun.rsDef (g + 1)]
    exact ordinaryGroupStore'_hashed hrun.collisionFree.runStore hrun.basisLoaded (by omega)
  have hcommitted : AgreesCommitted (Rs (g + 1)) := by
    rw [hrun.rsDef (g + 1)]
    exact ordinaryGroupStore'_committed hrun.collisionFree hrun.basisLoaded (by omega)
  have hzeroFree : (Rs (g + 1)).consts.get? Ix.HostAdmission.Merkle.padding = none ∧
      (Rs (g + 1)).blobs.get? Ix.HostAdmission.Merkle.padding = none := by
    rw [hrun.rsDef (g + 1)]
    exact ordinaryGroupStore'_zeroFree hrun.collisionFree hrun.basisLoaded (by omega)
  obtain ⟨⟨rank, fam, twin, hG, hStep, hStepFam, hStepTwin, hStepTwinStored⟩, hOp, hAx⟩ :=
    hObl bAddr t E₀ Rs hrun hall g hg6 hg recs hcl env hb
  obtain ⟨env₁, hclos⟩ :=
    ordinary_group_closure_fold ht rfl hb hle1 hle1E hG hStep hStepFam hStepTwin hStepTwinStored
  obtain ⟨env', hext', hb'⟩ :=
    ordinary_group_role_step hg ht hall hb hleR hhashed hG.usedClosed hG.usedClosed₁
      hcommitted hzeroFree hG.levelsParams hclos hG.roleUnitOldStored (hOp env₁) (hAx env₁)
  exact ⟨env', fun ci hci => hext' ci (hclos.ext ci hci), hb'⟩

/-- **Specializes `OrdinaryComposed.ordinary_circuitComposed`** over `OrdinaryBindingRun'`:
hypotheses 1, 2, and 3 are discharged unconditionally and hypothesis 4 is discharged via
`ordinaryGroupStep_of_unitSteps`, leaving ONLY the shared step obligations and `typingSteps`. -/
theorem ordinary_circuitComposed_of_steps
    (groupStepObls : ∀ calls bAddr t E₀ Rs, OrdinaryBindingRun' calls bAddr t E₀ Rs → AllBound t →
      ∀ g, 6 ≤ g → g < 80 →
        ∀ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs →
          ∀ env, OrdinaryBnd.{u} t (· < g) (Rs g) env →
            OrdinaryGroupStepObligations.{u} calls bAddr t E₀ Rs g recs env)
    (typingSteps : ∀ calls, OrdinaryTypingSteps.{u} calls) :
    CircuitComposed.{u} :=
  ordinary_circuitComposed
    ordinaryBindingClaimExport'
    ordinaryBasisGroups'
    ordinaryGroupClosures'
    (fun calls => ordinaryGroupStep_of_unitSteps calls (groupStepObls calls))
    typingSteps

/-- **Full-context specialization of `OrdinaryComposed.ordinary_circuitComposed_full`** over
`OrdinaryBindingRun'`: passes `hW.facts`, `StoresAgree R E₀`, and `Bounded calls` into
`OrdinaryTypingStepsFull`. -/
theorem ordinary_circuitComposed_full_of_steps
    (groupStepObls : ∀ calls bAddr t E₀ Rs, OrdinaryBindingRun' calls bAddr t E₀ Rs → AllBound t →
      ∀ g, 6 ≤ g → g < 80 →
        ∀ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs →
          ∀ env, OrdinaryBnd.{u} t (· < g) (Rs g) env →
            OrdinaryGroupStepObligations.{u} calls bAddr t E₀ Rs g recs env)
    (typingSteps : ∀ calls, OrdinaryTypingStepsFull.{u} calls) :
    CircuitComposed.{u} :=
  ordinary_circuitComposed_full
    ordinaryBindingClaimExport'
    ordinaryBasisGroups'
    ordinaryGroupClosures'
    (fun calls => ordinaryGroupStep_of_unitSteps calls (groupStepObls calls))
    typingSteps

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryBindingClaimExport' [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupClosures' [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryBasisGroups' [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.whole_preserve_of_units [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_group_closure_fold [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_group_role_step [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupStep_of_unitSteps [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_circuitComposed_of_steps [propext, Classical.choice, Quot.sound]
