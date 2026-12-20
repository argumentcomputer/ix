import IxVM_A_Refinement.Ordinary.OrdinaryComposed
import IxVM_A_Refinement.StatementRel.StoreInhabit
import IxVM_A_Refinement.Binding.StoreLevelsBasis
import IxVM_A_Refinement.Binding.BasisAt
import IxVM_A_Refinement.RoleVal.BindingSpine
import IxVM_A_Refinement.RoleVal.TableParseLoad
import IxVM_A_Refinement.RoleVal.BasisPinLoop
import IxVM_A_Refinement.Binding.TableAdmitsCheck
import IxVM_A_Refinement.Claim.TopDecode
import IxVM_A_Refinement.Claim.DefaultAdmits
import IxVM_A_Refinement.Decl.NativeCommon

/-! # Discharging hypotheses 1, 2, and 3 of `OrdinaryComposed.ordinary_circuitComposed`

Instantiates the concrete model-free, channel-7-free binding run predicate `OrdinaryBindingRun`
over `OrdinaryBinding.ordinaryFamOf` and `ordinaryGroupStore`, and proves:

1. `ordinaryBindingClaimExport : SourceSoundBounded (OrdinaryBindingExport OrdinaryBindingRun)`:
   from binding claim decoding (`BindingAux.bindingClaimDecodes_of_run`),
   `RoleVal.validate_binding_spine`, `BindingAux.loadedTableAdmits`,
   `BindingAux.loadedTablePinsPrelude`, `OrdinaryBinding.ordinaryRecordGate_source`, and
   `OrdinaryBinding.ordinaryGroupClosure_of_binding`.
2. `ordinaryGroupClosures : ∀ calls, OrdinaryClosureChain OrdinaryBindingRun calls`:
   every group `6 ≤ g < 80` has an `OrdinaryGroupClosure` at `some (groupValLimit g)`.
3. `ordinaryBasisGroups : ∀ calls, OrdinaryBasisBase.{u} OrdinaryBindingRun calls`:
   for the six pinned prelude basis groups (`0..5`), proves `UniformEnvInv` (via six
   `Decl.Uniform.Inv.step`, `UniformEtaExtra.of_declBasisRun`, and `auxRootSynced_of_declBasisRun`
   basis installs on `TableInhabit.basisEnv`) and `BlockStored` (via `StoresAgree` against the
   24 committed basis rows), yielding
   `OrdinaryBnd.{u} t (· < 6) (Rs 6) TableInhabit.basisEnv`.
-/

universe u

set_option maxHeartbeats 8000000
set_option maxRecDepth 200000

namespace IxVM_A.Ordinary.BindingAux

open IxVM.Consistency
open IxVM.Refinement
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)

theorem groupRoles_eq_roleGroup (g : Nat) : RoleVal.groupRoles g = roleGroup g := by
  unfold RoleVal.groupRoles roleGroup
  rw [List.getD_eq_getElem?_getD]

def BindingClaimDecodes (calls : List (Call F)) (d : Digest) : Prop :=
  ∀ (bytes : ByteArray) (spec a : _root_.Address), Ix.Claim.de bytes = .ok (.binding spec a) →
    packDigest (Address.blake3Pure bytes) = d → ∀ V : View,
      V.HashedCollision (bytes :: committedFootprint) calls ∨ RoleVal.ValidateBindingIn calls a

def LoadedTableAdmits : Prop :=
  ∀ (a : _root_.Address) (x_a x_tbl v r : SourceValue F) (h h₁ h₂ h' : Heap F)
    (cs₁ cs₂ cs₃ : List (Call F)),
    Core.BaseSeams.addr h x_a a →
    ObsFn Core.W "KernelRoles::load_role_table" [x_a] h x_tbl h₁ cs₁ →
    ObsFn Core.W "KernelRoles::assert_all_roles_bound" [x_tbl, .field 0] h₁ v h₂ cs₂ →
    ObsFn Core.W "KernelRoles::admit_all_groups" [x_tbl, .field 0] h₂ r h' cs₃ →
    ∃ (tb : ByteArray) (t : Ix.Kernel.RoleTable), Hashed cs₁ tb ∧
      Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨a, tb⟩ = .ok t ∧
      Claim.TableFullRep t a h₁ x_tbl

def LoadedTablePinsPrelude : Prop :=
  ∀ (a : _root_.Address) (x_a x_tbl : SourceValue F) (h h₁ : Heap F) (cs₁ : List (Call F))
    (t : Ix.Kernel.RoleTable),
    ObsFn Core.W "KernelRoles::load_role_table" [x_a] h x_tbl h₁ cs₁ →
    Claim.TableFullRep t a h₁ x_tbl → AllBound t → PreludePinned t

theorem validated_of_validateBinding {calls : List (Call F)} {a : _root_.Address}
    (tableAdmits : LoadedTableAdmits) (hrun : RoleVal.ValidateBindingIn calls a) :
    ∃ (tb : ByteArray) (t : Ix.Kernel.RoleTable) (x_a x_tbl : SourceValue F) (h h₁ : Heap F)
      (cs₁ : List (Call F)),
      Hashed calls tb ∧
      Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨a, tb⟩ = .ok t ∧
      ObsFn Core.W "KernelRoles::load_role_table" [x_a] h x_tbl h₁ cs₁ ∧
      Claim.TableFullRep t a h₁ x_tbl ∧
      AllBound t ∧
      ∀ g, g < 80 → ∀ r ∈ RoleVal.groupRoles g, RoleVal.ValidateRoleIn calls a t g r := by
  obtain ⟨h, h', x_a, res, cs, ha, ev, hsub⟩ := hrun
  obtain ⟨x_tbl, v, h₁, h₂, cs₁, cs₂, cs₃, ev_load, ev_bound, ev_admit, hsub₁, hspine⟩ :=
    RoleVal.validate_binding_spine ev
  obtain ⟨tb, t, htb, hadm, htbl⟩ :=
    tableAdmits a x_a x_tbl v res h h₁ h₂ h' cs₁ cs₂ cs₃ ha ev_load ev_bound ev_admit
  obtain ⟨hall, hval⟩ := hspine t a htbl
  exact ⟨tb, t, x_a, x_tbl, h, h₁, cs₁,
    Claim.hashed_mono (fun c hc => hsub c (hsub₁ c hc)) htb, hadm, ev_load, htbl, hall,
    fun g hg r hr => (hval g hg r hr).mono hsub⟩

section TableAdmitsLoad
open IxVM.Consistency
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM_A (F)
open IxVM.Refinement.Core

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

/-! ## The two clauses established outside the parse -/

/-- **The load's `evidence_roles_have_equations`**: over an evidence map with exactly the entries
`le`, the observed walk gives every entry's role equations. -/
def LoadEvidenceHasEquations : Prop :=
  ∀ (le : List (Ix.Kernel.Role × List (Ix.Kernel.Evidence _root_.Address)))
    (ents : List (Nat × SourceValue F)) (evMap v : SourceValue F) (hE hE' : Heap F)
    (cs : List (Call F)),
    RoleVal.RoleMapEntries roleEvMapEnum hE ents evMap → RoleVal.EvidenceEntriesOf hE le ents →
    ObsFn Core.W "KernelRoles::evidence_roles_have_equations" [evMap] hE v hE' cs →
    ∀ p ∈ le, RoleVal.roleHasEquations p.1 = true

/-- **The evidence clauses of `RoleTable.check` that the roles' validations establish**: for a
table node whose maps hold only `t`'s entries (`Core.TableRep`), `t`'s evidence roles distinct,
every role bound, and the observed loops `assert_all_roles_bound` and `admit_all_groups` on it,
every evidence entry of a role with equations matches its equations, and every role with
equations has an entry. -/
def ValidationsCheckEvidence : Prop :=
  ∀ (t : Ix.Kernel.RoleTable) (x_tbl v r : SourceValue F) (h₁ h₂ h' : Heap F)
    (cs₂ cs₃ : List (Call F)),
    Core.TableRep t h₁ x_tbl → (t.evidence.toList.map (·.1)).Nodup →
    (∀ p ∈ t.evidence.toList, p.2.size < 256) → AllBound t →
    ObsFn Core.W "KernelRoles::assert_all_roles_bound" [x_tbl, .field 0] h₁ v h₂ cs₂ →
    ObsFn Core.W "KernelRoles::admit_all_groups" [x_tbl, .field 0] h₂ r h' cs₃ →
    (∀ p ∈ t.evidence.toList, RoleVal.roleHasEquations p.1 = true →
      (p.2.size == ((Ix.Kernel.Role.spec (md := .anon)) p.1).evidenceAllowed.length &&
        (p.2.toList.zip ((Ix.Kernel.Role.spec (md := .anon)) p.1).evidenceAllowed).all
          (fun x => x.1.allowedBy x.2)) = true) ∧
    (∀ ro : Ix.Kernel.Role, RoleVal.roleHasEquations ro = true →
      ro ∈ t.evidence.toList.map (·.1))

/-! ## Helpers -/

private theorem find_fst_of_mem_nodup {l : List (Ix.Kernel.Role × _root_.Address)}
    (hnd : (l.map (·.1)).Nodup) {ro : Ix.Kernel.Role} {a : _root_.Address}
    (hm : (ro, a) ∈ l) :
    (l.find? (·.1 == ro)).map (·.2) = some a := by
  induction l with
  | nil => cases hm
  | cons p ls ih =>
    rcases p with ⟨r', a'⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?]
    by_cases heq : (r' == ro) = true
    · rw [heq]
      have hr : r' = ro := beq_iff_eq.mp heq
      subst hr
      rcases List.mem_cons.mp hm with hhead | htail
      · injection hhead with _ ha
        subst ha
        rfl
      · exact absurd (List.mem_map_of_mem (f := (·.1)) htail) hnd.1
    · have hfalse : (r' == ro) = false := Bool.eq_false_iff.mpr heq
      rw [hfalse]
      rcases List.mem_cons.mp hm with hhead | htail
      · injection hhead with hr _
        subst hr
        exact absurd (beq_self_eq_true ro) heq
      · exact ih hnd.2 htail

theorem roles_nodup {α : Type} {l : List (Ix.Kernel.Role × α)}
    (h : l.Pairwise (fun p q => p.1.idx < q.1.idx)) : (l.map (·.1)).Nodup :=
  List.pairwise_map.mpr (h.imp fun hlt heq => by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt)

set_option maxRecDepth 100000 in
theorem evidenceAllowed_isEmpty_eq' (ro : Ix.Kernel.Role) :
    ((Ix.Kernel.Role.spec (md := .anon)) ro).evidenceAllowed.isEmpty =
      !RoleVal.roleHasEquations ro := by
  cases ro <;> decide

theorem admitBinding_of {b : Ix.Kernel.Admission.Binding} {t : Ix.Kernel.RoleTable}
    (hh : Address.admissionHash b.bytes = b.address)
    (hof : Ix.Kernel.RoleTable.ofBytes b.bytes = some t) (hchk : t.check = .ok ()) :
    Ix.Kernel.Admission.admitBinding Address.admissionHash b = .ok t := by
  unfold Ix.Kernel.Admission.admitBinding
  simp only [hh, decide_true, ↓reduceIte, hof, hchk] <;> rfl

/-! ## The theorem -/

/-- **The loaded table admits, from the two clauses established outside the parse.** -/
theorem loadedTableAdmits_of (hval : ValidationsCheckEvidence)
    (hhas : LoadEvidenceHasEquations) : LoadedTableAdmits := by
  intro a x_a x_tbl v r h h₁ h₂ h' cs₁ cs₂ cs₃ ha ev_load ev_bound ev_admit
  obtain ⟨bytes, lb, le, hE, evMap, vE, hE', csE, evEnts, hhashed, hblk, hwire, henc, hascB,
    hascE, hnode, -, hentE, hevE, ev_eq⟩ := RoleVal.load_role_table_parse ha ev_load
  obtain ⟨t, ht⟩ : ∃ t, RoleVal.parsedTable Ix.Kernel.specVersion lb le = t := ⟨_, rfl⟩
  rw [ht] at hwire henc
  have hroles : t.bound.toList = lb.map (fun p => (p.1, ixAddr p.2)) := by
    rw [← ht]; simp [RoleVal.parsedTable]
  have hevs : t.evidence.toList = le.map (fun p => (p.1, p.2.toArray)) := by
    rw [← ht]; simp [RoleVal.parsedTable]
  have hver : t.version = Ix.Kernel.specVersion := by rw [← ht]; rfl
  have haddr : ∀ ro b, (ro, b) ∈ lb → t.addressOf? ro = some (ixAddr b) := by
    intro ro b hm
    unfold Ix.Kernel.RoleTable.addressOf?
    rw [← Array.find?_toList, hroles]
    exact find_fst_of_mem_nodup (roles_nodup (List.pairwise_map.mpr hascB))
      (List.mem_map.mpr ⟨(ro, b), hm, rfl⟩)
  obtain ⟨bp, byRole, byAddr, evm, ents, es, evEnts', hl, hbp, hent, hbnd, hbst, hidx, hevm,
    hev⟩ := hnode
  -- the sound representation of `t`
  have hBound : RoleMapAll roleAddrMapEnum (BoundEntry t) h₁ byRole := by
    refine hent.toAll (fun q hq => ?_)
    obtain ⟨p, hp, hk, hrep⟩ := RoleVal.forall₂_mem_right hbnd q hq
    exact ⟨p.1, p.2, by rw [hk], hrep, haddr p.1 p.2 hp⟩
  have hIndex : ∀ p ∈ es, IndexEntry t h₁ p.1 p.2 := by
    intro p hp
    rcases (hidx p.1 p.2).mp hp with h0 | ⟨ro, hm, hw⟩
    · cases h0
    · exact ⟨ro, hw, haddr ro p.1 hm⟩
  have hEvid : RoleMapAll roleEvMapEnum (EvidenceEntry t) h₁ evm := by
    refine hevm.toAll (fun q hq => ?_)
    obtain ⟨p, hp, hk, hrep⟩ := RoleVal.forall₂_mem_right hev q hq
    refine ⟨p.1, p.2.toArray, by rw [hk], ?_, by simpa using hrep⟩
    rw [hevs]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have htrep : Core.TableRep t h₁ x_tbl :=
    ⟨bp, byRole, byAddr, evm, hl, hBound, Claim.addrMapAll_of_rbtreeEntries hbst.1 hIndex, hEvid⟩
  -- every role is bound
  have hallb : AllBound t := fun ro =>
    RoleVal.assert_all_roles_bound_spec 111 0 rfl htrep
      (by rw [Nat.cast_zero]; exact ev_bound) ro (Nat.zero_le _)
  have hall : ∀ ro : Ix.Kernel.Role, ro ∈ t.bound.toList.map (·.1) := by
    intro ro
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp (hallb ro)
    exact List.mem_map.mpr ⟨(ro, a'), Claim.mem_bound_of_addressOf_eq_some ha', rfl⟩
  -- no role, no address, no evidence role twice
  have hrnd : (t.bound.toList.map (·.1)).Nodup := by
    rw [hroles]
    exact roles_nodup (List.pairwise_map.mpr hascB)
  have hend : (t.evidence.toList.map (·.1)).Nodup := by
    rw [hevs]
    exact roles_nodup (List.pairwise_map.mpr hascE)
  have hinj : ∀ p ∈ lb, ∀ q ∈ lb, p.2 = q.2 → p.1 = q.1 := by
    intro p hp q hq he
    have h1 : (p.2, (.field (roleNum p.1 + 1) : SourceValue F)) ∈ es :=
      (hidx _ _).mpr (.inr ⟨p.1, hp, rfl⟩)
    have hq' : (q.1, p.2) ∈ lb := by rw [he]; exact hq
    have h2 : (p.2, (.field (roleNum q.1 + 1) : SourceValue F)) ∈ es :=
      (hidx _ _).mpr (.inr ⟨q.1, hq', rfl⟩)
    have e := (Claim.lookupEntries_eq_of_mem (dflt := .field 0) hbst.2 h1).symm.trans
      (Claim.lookupEntries_eq_of_mem hbst.2 h2)
    exact RolesAux.roleNum_add_one_inj (Value.field.inj e)
  have hand : (t.bound.toList.map (·.2)).Nodup := by
    rw [hroles, List.map_map]
    exact List.pairwise_map.mpr (hascB.imp_of_mem (fun {p q} hp hq hlt heq => by
      have e := hinj p hp q hq (Claim.ixAddr_injective heq)
      rw [e] at hlt
      exact Nat.lt_irrefl _ hlt))
  -- the evidence clauses
  have hsz : ∀ p ∈ t.evidence.toList, p.2.size < 256 := fun p hp =>
    (((Ix.Kernel.RoleTable.wireWF_iff t).mp hwire).2.2.2.2.1 p hp).1
  obtain ⟨hvA, hvB⟩ := hval t x_tbl v r h₁ h₂ h' cs₂ cs₃ htrep hend hsz hallb ev_bound ev_admit
  have hheq := hhas le evEnts evMap vE hE hE' csE hentE hevE ev_eq
  have hevc : ∀ p ∈ t.evidence.toList,
      ((Ix.Kernel.Role.spec (md := .anon)) p.1).evidenceAllowed.isEmpty = false ∧
      (p.2.size == ((Ix.Kernel.Role.spec (md := .anon)) p.1).evidenceAllowed.length &&
        (p.2.toList.zip ((Ix.Kernel.Role.spec (md := .anon)) p.1).evidenceAllowed).all
          (fun x => x.1.allowedBy x.2)) = true := by
    intro p hp
    have hp' := hp
    rw [hevs] at hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
    have hq1 : RoleVal.roleHasEquations q.1 = true := hheq q hq
    refine ⟨?_, hvA _ hp hq1⟩
    rw [evidenceAllowed_isEmpty_eq', hq1]
    rfl
  have hcov : ∀ ro : Ix.Kernel.Role,
      ((Ix.Kernel.Role.spec (md := .anon)) ro).evidenceAllowed.isEmpty = false →
      ro ∈ t.evidence.toList.map (·.1) := by
    intro ro hE0
    apply hvB ro
    have e := evidenceAllowed_isEmpty_eq' ro
    rw [hE0] at e
    cases hr : RoleVal.roleHasEquations ro
    · rw [hr] at e
      cases e
    · rfl
  have hchk : t.check = .ok () := IxVM.Refinement.Binding.check_ok_of hver hrnd hand hall hend hevc hcov
  have hwf : t.wf = true := by
    unfold Ix.Kernel.RoleTable.wf
    rw [hchk]
    rfl
  refine ⟨⟨bytes.toArray⟩, t, hhashed, ?_, hwf, bp, byRole, byAddr, evm, hl, hbp, hBound,
    ⟨es, hbst, hIndex, ?_⟩, hEvid⟩
  · refine admitBinding_of (by rw [Address.admissionHash_eq]; exact hblk) ?_ hchk
    refine (Ix.Kernel.RoleTable.ofBytes_eq_some_iff _ _).mpr ⟨hwire, ?_⟩
    unfold Ix.Kernel.RoleTable.toBytes
    rw [henc]
  · intro ro a' hm
    rw [hroles] at hm
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at hqe
    obtain ⟨rfl, rfl⟩ := hqe
    exact ⟨q.2, rfl, (hidx _ _).mpr (.inr ⟨q.1, hq, rfl⟩)⟩

/-! ## The load's `evidence_roles_have_equations` -/


theorem op_equation_count_val {ro : Ix.Kernel.Role} {r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)} {g : F}
    (ht : RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body)
      (roleNum ro) = some g)
    (ev : ObsFn W "KernelRoleSpec::op_equation_count" [.field (roleNum ro)] h r h' calls) :
    r = .field g ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelRoleSpec.op_equation_count.lookup
    (by simp [IxVM_A.KernelRoleSpec.op_equation_count, ControlLower.hasControl]) ev
  have hp : (IxVM_A.KernelRoleSpec.op_equation_count.params.map fun (n, t) =>
      (n, (t.subst []).toCore)).map Prod.fst = ["r"] := rfl
  have hb : IxVM_A.KernelRoleSpec.op_equation_count.body =
      .matchValue (.var "r") (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body) := rfl
  rw [hp, hb] at d0
  obtain ⟨_, _, bs3, body4, _, _, d7, sel8, d9, -⟩ := d0.matchValue_inv
  obtain ⟨l10, rfl, -⟩ := d7.var_inv
  simp at l10
  subst l10
  obtain ⟨rfl, rfl⟩ := RolesAux.selectArm_litTable ht sel8
  obtain ⟨rfl, rfl, -⟩ := d9.literal_inv
  exact ⟨rfl, rfl⟩

theorem eqns_equation_count_val {ro : Ix.Kernel.Role} {r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)} {g : F}
    (ht : RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.eqns_equation_count.body)
      (roleNum ro) = some g)
    (ev : ObsFn W "KernelRoleSpec::eqns_equation_count" [.field (roleNum ro)] h r h' calls) :
    r = .field g ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelRoleSpec.eqns_equation_count.lookup
    (by simp [IxVM_A.KernelRoleSpec.eqns_equation_count, ControlLower.hasControl]) ev
  have hp : (IxVM_A.KernelRoleSpec.eqns_equation_count.params.map fun (n, t) =>
      (n, (t.subst []).toCore)).map Prod.fst = ["r"] := rfl
  have hb : IxVM_A.KernelRoleSpec.eqns_equation_count.body =
      .matchValue (.var "r") (RolesAux.matchArms IxVM_A.KernelRoleSpec.eqns_equation_count.body) :=
    rfl
  rw [hp, hb] at d0
  obtain ⟨_, _, bs3, body4, _, _, d7, sel8, d9, -⟩ := d0.matchValue_inv
  obtain ⟨l10, rfl, -⟩ := d7.var_inv
  simp at l10
  subst l10
  obtain ⟨rfl, rfl⟩ := RolesAux.selectArm_litTable ht sel8
  obtain ⟨rfl, rfl, -⟩ := d9.literal_inv
  exact ⟨rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- The two equation counts of a role (decided over the 111 roles): both tables answer, and
their sum is zero for a role without equations only. -/
theorem counts_table (ro : Ix.Kernel.Role) :
    (match RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body)
        (roleNum ro),
      RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.eqns_equation_count.body)
        (roleNum ro) with
     | some g₁, some g₂ => decide (g₁ + g₂ = 0) || RoleVal.roleHasEquations ro
     | _, _ => false) = true := by
  cases ro <;> decide +kernel

/-- **The walk of `evidence_roles_have_equations`**: every key of the evidence map is a role
with equations. -/
theorem evidence_roles_have_equations_walk {h₀ : Heap F} :
    ∀ {ents : List (Nat × SourceValue F)} {tree : SourceValue F},
      RoleVal.RoleMapEntries roleEvMapEnum h₀ ents tree →
      (∀ q ∈ ents, ∃ ro : Ix.Kernel.Role, ro.idx = q.1) →
      ∀ {v : SourceValue F} {h h' : Heap F} {cs : List (Call F)}, Heap.Extends h₀ h →
        ObsFn W "KernelRoles::evidence_roles_have_equations" [tree] h v h' cs →
        ∀ q ∈ ents, ∀ ro : Ix.Kernel.Role, ro.idx = q.1 → RoleVal.roleHasEquations ro = true := by
  intro ents tree he
  induction he with
  | nil => intro _ _ _ _ _ _ _ q hq; cases hq
  | @node c k v0 lp rp lv rv ls rs hl hr rl rr ihl ihr =>
    intro hkeys v h h' cs ext ev q hq ro hro
    match Obs.«KernelRoles::evidence_roles_have_equations».obs ev with
    | .Nil (hv15 := hv) .. =>
      injection hv with _ hc _
      exact absurd hc (by decide)
    | .Node (hv27 := hv) (ev101 := ev101) (ev115 := ev115) (op95 := op95) (ev80 := ev80)
        (heq130 := heq) (ld154 := ldl) (ev144 := evl) (ld171 := ldr) (ev161 := evr) .. =>
      injection hv with _ _ hargs
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨-, hxr, -, hxl, hxr'⟩ := hargs
      subst hxr hxl hxr'
      have ext70 := ext.trans (ev101.heap_extends.trans (ev115.heap_extends.trans
        ev80.heap_extends))
      obtain rfl := Claim.loadValue_eq_inj ldl (ext70.loadValue_eq hl)
      have ext132 := ext70.trans evl.heap_extends
      obtain rfl := Claim.loadValue_eq_inj ldr (ext132.loadValue_eq hr)
      simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hq
      have hkeysL : ∀ q ∈ ls, ∃ ro : Ix.Kernel.Role, ro.idx = q.1 :=
        fun q hq => hkeys q (by simp [hq])
      have hkeysR : ∀ q ∈ rs, ∃ ro : Ix.Kernel.Role, ro.idx = q.1 :=
        fun q hq => hkeys q (by simp [hq])
      rcases hq with hq | rfl | hq
      · exact ihl hkeysL ext70 evl q hq ro hro
      · -- this node's key
        simp only at hro
        subst hro
        have htab := counts_table ro
        cases h1 : RolesAux.evalLitTable
            (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body) (roleNum ro) with
        | none => rw [h1] at htab; cases htab
        | some g₁ =>
          cases h2 : RolesAux.evalLitTable
              (RolesAux.matchArms IxVM_A.KernelRoleSpec.eqns_equation_count.body) (roleNum ro) with
          | none => rw [h1, h2] at htab; cases htab
          | some g₂ =>
            rw [h1, h2] at htab
            obtain ⟨rfl, -⟩ := op_equation_count_val h1 ev101
            obtain ⟨rfl, -⟩ := eqns_equation_count_val h2 ev115
            simp only [evalBinOp, Except.ok.injEq] at op95
            subst op95
            obtain ⟨hz, -⟩ := Lib.is_zero_spec ev80
            rw [heq] at hz
            have hne : g₁ + g₂ ≠ 0 := by
              intro h0
              rw [h0] at hz
              simp at hz
            simpa [hne] using htab
      · exact ihr hkeysR ext132 evr q hq ro hro

/-- **`LoadEvidenceHasEquations` holds of every observed load.** -/
theorem loadEvidenceHasEquations : LoadEvidenceHasEquations := by
  intro le ents evMap v hE hE' cs hent hev ev p hp
  obtain ⟨q, hq, hk, -⟩ := RoleVal.forall₂_mem_left hev p hp
  have hkeys : ∀ q ∈ ents, ∃ ro : Ix.Kernel.Role, ro.idx = q.1 := by
    intro q hq
    obtain ⟨p', -, hk', -⟩ := RoleVal.forall₂_mem_right hev q hq
    exact ⟨p'.1, hk'.symm⟩
  exact evidence_roles_have_equations_walk hent hkeys (Heap.Extends.refl _) ev q hq p.1 hk.symm

/-- **The loaded table admits, from the evidence clauses of the roles' validations.** -/
theorem loadedTableAdmits_of_validations (hval : ValidationsCheckEvidence) :
    LoadedTableAdmits :=
  loadedTableAdmits_of hval loadEvidenceHasEquations
end TableAdmitsLoad

section TableAdmitsValidate
open IxVM.Consistency
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM_A (F)
open IxVM.Refinement.Core

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-! ## Every role's validation, observed -/

/-- **An observed validation of a role on the table pointer**, from a heap on. -/
def ValidateRoleRaw (h₀ : Heap F) (x_tbl : SourceValue F) (ro : Ix.Kernel.Role) : Prop :=
  ∃ (rc r : SourceValue F) (h h' : Heap F) (cs : List (Call F)),
    Heap.Extends h₀ h ∧
    ObsFn W "KernelRoles::validate_role" [rc, x_tbl, .field (roleNum ro)] h r h' cs

theorem ValidateRoleRaw.mono {h₀ h₁ : Heap F} (ext : Heap.Extends h₀ h₁) {x_tbl : SourceValue F}
    {ro : Ix.Kernel.Role} (hv : ValidateRoleRaw h₁ x_tbl ro) : ValidateRoleRaw h₀ x_tbl ro := by
  obtain ⟨rc, r, h, h', cs, e, ev⟩ := hv
  exact ⟨rc, r, h, h', cs, ext.trans e, ev⟩

theorem validate_group_roles_raw {R : Heap F → Ix.Kernel.Role → SourceValue F → Prop}
    (hR : ∀ h ro v, R h ro v → v = .field (roleNum ro)) (hRm : HeapMono₂ R) :
    ∀ {rs : List Ix.Kernel.Role} {x_rc x_tbl x_rs r : SourceValue F} {h h' : Heap F}
      {calls : List (Call F)},
      RepList Obs.Names.«Lists::Node<Field>» R h rs x_rs →
      ObsFn W "KernelRoles::validate_group_roles" [x_rc, x_tbl, x_rs] h r h' calls →
      ∀ ro ∈ rs, ValidateRoleRaw h x_tbl ro
  | rs, x_rc, x_tbl, x_rs, r, h, h', calls, hlist, ev => by
    cases Obs.«KernelRoles::validate_group_roles».obs ev with
    | Nil ld12 _ _ _ =>
      obtain rfl := Lib.rep_nil_of_load hlist ld12
      intro ro hm
      cases hm
    | Cons x_r x_rest v42 m43 cs53 cs83 ld12 ev55 ev85 _ =>
      obtain ⟨ro₀, rest, rfl, hro, hrest⟩ := Lib.rep_cons_of_load hlist ld12
      rw [hR _ _ _ hro] at ev55
      have ext1 := ev55.heap_extends
      intro ro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨x_rc, v42, h, m43, cs53, Heap.Extends.refl _, ev55⟩
      · exact (validate_group_roles_raw hR hRm (repList_heapMono₂ _ hRm ext1 hrest) ev85 ro
          hmem').mono ext1

theorem group_admit_raw {g : Nat} (hg : g < 4294967296) {x_tbl r : SourceValue F}
    {h h' : Heap F} {calls : List (Call F)}
    (ev : ObsFn W "KernelRoles::group_admit" [x_tbl, .field (g : F)] h r h' calls) :
    ∀ ro ∈ RoleVal.groupRoles g, ValidateRoleRaw h x_tbl ro := by
  obtain ⟨v1, m2, cs12, v16, m25, cs33, m45, v60, m70, cs78, cs101, v106, m122, cs130,
    ev35, ev14, hm55, ev80, ev132, ev103, hc141⟩ :=
    Obs.«KernelRoles::group_admit».obs ev
  obtain ⟨rfl, rfl⟩ := RoleVal.group_validation_limit_of_nat hg ev80
  obtain ⟨ext_gn, -⟩ := RoleVal.group_needs_spec hg ev35
  have ext_gan := ev14.heap_extends
  have ext_m45 : Heap.Extends h m45 :=
    ext_gn.trans (ext_gan.trans (by rw [hm55]; exact Heap.Extends.snoc m70 _))
  obtain ⟨ext_gr, hroles_rep⟩ := RoleVal.group_roles_spec hg ev132
  intro ro hro
  exact (validate_group_roles_raw (fun _ _ _ hh => hh) (fun _ _ _ _ _ hh => hh) hroles_rep ev103
    ro hro).mono (ext_m45.trans ext_gr)

theorem admit_all_groups_raw :
    ∀ (n k : Nat), k + n = 80 →
      ∀ {x_tbl r : SourceValue F} {h h' : Heap F} {calls : List (Call F)},
        ObsFn W "KernelRoles::admit_all_groups" [x_tbl, .field ((k : Nat) : F)] h r h' calls →
        ∀ g, k ≤ g → g < 80 → ∀ ro ∈ RoleVal.groupRoles g, ValidateRoleRaw h x_tbl ro := by
  intro n
  induction n with
  | zero =>
    intro k hk x_tbl r h h' calls ev g hkg hg
    omega
  | succ n ih =>
    intro k hk x_tbl r h h' calls ev g hkg hg ro hro
    cases Obs.«KernelRoles::admit_all_groups».obs ev with
    | n0 m2 y11 cs22 ev24 op17 he31 he32 hc33 =>
      obtain ⟨rfl, -, -⟩ := Obs.«KernelRoleSpec::group_count».obs ev24
      obtain ⟨x, hx1, hx2⟩ := RolesAux.evalBinOp_sub_eq_zero_inv op17
      have e : ((k : Nat) : F) = ((80 : Nat) : F) := by
        rw [Nat.cast_ofNat]
        exact (Value.field.inj hx1).trans (Value.field.inj hx2).symm
      have := Claim.natCast_inj_of_lt_u32 (by omega) (by omega) e
      omega
    | other v1 m2 y11 cs22 v38 m39 cs49 cs71 v75 ev24 op17 hne34 ev51 op96 ev73 hc98 =>
      obtain ⟨rfl, hm2, -⟩ := Obs.«KernelRoleSpec::group_count».obs ev24
      subst hm2
      obtain rfl := Decl.evalBinOp_add_one k op96
      rcases Nat.eq_or_lt_of_le hkg with heq | hlt
      · subst heq
        exact group_admit_raw (g := k) (by omega) ev51 ro hro
      · exact (ih (k + 1) (by omega) ev73 g (Nat.succ_le_of_lt hlt) hg ro hro).mono
          ev51.heap_extends

/-! ## The tables of the equation counts and kinds -/

theorem op_evidence_is_proof_val {ro : Ix.Kernel.Role} {r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)} {g : F}
    (ht : RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body)
      (roleNum ro) = some g)
    (ev : ObsFn W "KernelRoleSpec::op_evidence_is_proof" [.field (roleNum ro)] h r h' calls) :
    r = .field g ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelRoleSpec.op_evidence_is_proof.lookup
    (by simp [IxVM_A.KernelRoleSpec.op_evidence_is_proof, ControlLower.hasControl]) ev
  have hp : (IxVM_A.KernelRoleSpec.op_evidence_is_proof.params.map fun (n, t) =>
      (n, (t.subst []).toCore)).map Prod.fst = ["r"] := rfl
  have hb : IxVM_A.KernelRoleSpec.op_evidence_is_proof.body =
      .matchValue (.var "r")
        (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body) := rfl
  rw [hp, hb] at d0
  obtain ⟨_, _, bs3, body4, _, _, d7, sel8, d9, -⟩ := d0.matchValue_inv
  obtain ⟨l10, rfl, -⟩ := d7.var_inv
  simp at l10
  subst l10
  obtain ⟨rfl, rfl⟩ := RolesAux.selectArm_litTable ht sel8
  obtain ⟨rfl, rfl, -⟩ := d9.literal_inv
  exact ⟨rfl, rfl⟩

/-- The keys `64 * r + k` at which `eqns_conditional` answers 1. -/
def condKeys : List Nat := [4162, 4736, 4737, 5249, 5250, 6400, 6401, 6402, 6403, 6404]

set_option maxRecDepth 100000 in
theorem kind_lt (ro : Ix.Kernel.Role) : RoleVal.roleSpecKindNat ro < 7 := by
  cases ro <;> decide

set_option maxRecDepth 100000 in
theorem kind_of_equations {ro : Ix.Kernel.Role} (he : RoleVal.roleHasEquations ro = true) :
    RoleVal.roleSpecKindNat ro = 2 ∨ RoleVal.roleSpecKindNat ro = 5 := by
  cases ro <;> first | exact absurd he (by decide) | decide

set_option maxRecDepth 100000 in
/-- **An operation's evidence table** (decided): both tables answer, the count is positive, and
the kinds `evidenceAllowed` lists are the count's copies of the one kind `op_evidence_is_proof`
fixes. -/
theorem op_table (ro : Ix.Kernel.Role) :
    (RoleVal.roleSpecKindNat ro != 2 ||
      match RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body)
          (roleNum ro),
        RolesAux.evalLitTable (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body)
          (roleNum ro) with
      | some n, some p => decide (0 < n.val) &&
          (((Ix.Kernel.Role.spec (md := .anon)) ro).evidenceAllowed ==
            List.replicate n.val (some (decide (p = 0))))
      | _, _ => false) = true := by
  cases ro <;> decide +kernel

set_option maxRecDepth 100000 in
/-- **A definition role's evidence table** (decided): the count answers and is positive and the
length of `evidenceAllowed`; at every equation whose key is not a conditional one the kind is
`none`; no kind is `some true`. -/
theorem eqns_table (ro : Ix.Kernel.Role) :
    (RoleVal.roleSpecKindNat ro != 5 ||
      match RolesAux.evalLitTable
          (RolesAux.matchArms IxVM_A.KernelRoleSpec.eqns_equation_count.body) (roleNum ro) with
      | some n => decide (0 < n.val) &&
          (((Ix.Kernel.Role.spec (md := .anon)) ro).evidenceAllowed.length == n.val) &&
          (List.range n.val).all (fun k => decide (64 * ro.idx + k ∈ condKeys) ||
            (((Ix.Kernel.Role.spec (md := .anon)) ro).evidenceAllowed[k]? == some none)) &&
          ((Ix.Kernel.Role.spec (md := .anon)) ro).evidenceAllowed.all (· != some true)
      | none => false) = true := by
  cases ro <;> decide +kernel

theorem eqns_conditional_zero {ro : Ix.Kernel.Role} {k : Nat} (hk : k < 1000)
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "KernelRoleSpec::eqns_conditional" [.field (roleNum ro), .field (k : F)] h r h'
      cs)
    (hr : r = .field 0) : 64 * ro.idx + k ∉ condKeys := by
  have hv : ∀ x10 v1 : SourceValue F,
      evalBinOp .mul (.field 64) (.field (roleNum ro)) = .ok x10 →
      evalBinOp .add x10 (.field (k : F)) = .ok v1 →
      v1 = .field ((64 * ro.idx + k : Nat) : F) := by
    intro x10 v1 h1 h2
    simp only [evalBinOp, Except.ok.injEq] at h1
    subst h1
    simp only [evalBinOp, Except.ok.injEq] at h2
    subst h2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h10 : (Value.field (1 : F) : SourceValue F) ≠ .field 0 := by
    intro e
    exact one_ne_zero (Value.field.inj e)
  cases Obs.«KernelRoleSpec::eqns_conditional».obs ev with
  | n4162 _ _ _ he _ _ => exact absurd (he.symm.trans hr) h10
  | n4736 _ _ _ he _ _ => exact absurd (he.symm.trans hr) h10
  | n4737 _ _ _ he _ _ => exact absurd (he.symm.trans hr) h10
  | n5249 _ _ _ he _ _ => exact absurd (he.symm.trans hr) h10
  | n5250 _ _ _ he _ _ => exact absurd (he.symm.trans hr) h10
  | n6400 _ _ _ he _ _ => exact absurd (he.symm.trans hr) h10
  | n6401 _ _ _ he _ _ => exact absurd (he.symm.trans hr) h10
  | n6402 _ _ _ he _ _ => exact absurd (he.symm.trans hr) h10
  | n6403 _ _ _ he _ _ => exact absurd (he.symm.trans hr) h10
  | n6404 _ _ _ he _ _ => exact absurd (he.symm.trans hr) h10
  | other v1 x10 op25 op17 h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 _ _ _ =>
    have e := hv x10 v1 op25 op17
    subst e
    intro hmem
    simp only [condKeys, List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with e | e | e | e | e | e | e | e | e | e <;>
      rw [e] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h0 <;> simp at h1 h2 h3 h4 h5 h6 h7 h8 h9 h0

/-! ## The loops over an evidence list -/

theorem validate_op_equations_kinds {ro : Ix.Kernel.Role} {p : F}
    (hp : RolesAux.evalLitTable
      (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body) (roleNum ro) = some p) :
    ∀ {es : List (Ix.Kernel.Evidence _root_.Address)}
      {x_rc x_tbl x_a x_val x_ev x_k r : SourceValue F} {h h' : Heap F} {calls : List (Call F)},
      RepList evListEnum EvRep h es x_ev →
      ObsFn W "KernelRoles::validate_op_equations"
        [x_rc, x_tbl, .field (roleNum ro), x_a, x_val, x_ev, x_k] h r h' calls →
      ∀ e ∈ es, e.isDefeqKind (decide (p = 0)) = true
  | es, x_rc, x_tbl, x_a, x_val, x_ev, x_k, r, h, h', calls, hlist, ev => by
    cases Obs.«KernelRoles::validate_op_equations».obs ev with
    | Nil ld12 _ he23 _ =>
      rw [← evListEnum] at ld12
      obtain rfl := Lib.rep_nil_of_load hlist ld12
      intro e he
      cases he
    | Cons x_e x_rest v1048 m1049 cs1051 cs1060 v1069 ld12 sg1056 _ ev1062 hc1127 =>
      rw [← evListEnum] at ld12
      obtain ⟨e, rest, rfl, he_rep, hrest_rep⟩ := Lib.rep_cons_of_load hlist ld12
      have tailMember : (⟨"KernelRoles::validate_op_equations",
          [x_rc, x_tbl, .field (roleNum ro), x_a, x_val, x_rest, v1069], m1049⟩ : Call F) ∈
          calls := by
        rw [hc1127]; simp
      have ext1 : Heap.Extends h m1049 := (ev.call_heap_bounds tailMember).1
      have hhead : e.isDefeqKind (decide (p = 0)) = true := by
        match sg1056 with
        | .n0_Defeq (ev56 := ev56) (hv83 := hv83) .. =>
          obtain ⟨hp0, -⟩ := op_evidence_is_proof_val hp ev56
          have hp0' : p = 0 := (Value.field.inj hp0).symm
          rcases he_rep with ⟨rfl, -⟩ | ⟨_, _, _, hv, _⟩
          · simp [Ix.Kernel.Evidence.isDefeqKind, hp0']
          · rw [hv83] at hv
            exact (RolesAux.construct_ctor_ne (by decide) hv).elim
        | .n0_Proof (heq379 := heq) .. => exact (zero_ne_one (Value.field.inj heq)).elim
        | .other_Defeq (heq431 := heq) .. => exact (zero_ne_one (Value.field.inj heq)).elim
        | .other_Proof_Defn_other (heq1257 := heq) .. =>
          exact (zero_ne_one (Value.field.inj heq)).elim
        | .other_Proof_other (heq1904 := heq) .. =>
          exact (zero_ne_one (Value.field.inj heq)).elim
        | .other_Proof_Defn_Theorem (ev56 := ev56) (hne386 := hne) (hv442 := hv442) .. =>
          obtain ⟨hpv, -⟩ := op_evidence_is_proof_val hp ev56
          have hp0' : p ≠ 0 := fun e0 => hne (by rw [hpv, e0])
          rcases he_rep with ⟨rfl, hv⟩ | ⟨a, _, rfl, _, _⟩
          · rw [hv442] at hv
            exact (RolesAux.construct_ctor_ne (by decide) hv).elim
          · simp [Ix.Kernel.Evidence.isDefeqKind, hp0']
      have htail := validate_op_equations_kinds hp
        (repList_heapMono₂ evListEnum evRep_heapMono₂ ext1 hrest_rep) ev1062
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hhead
      · exact htail e' he'

theorem validate_eqns_equations_kinds {ro : Ix.Kernel.Role} :
    ∀ {es : List (Ix.Kernel.Evidence _root_.Address)} (k : Nat)
      {x_rc x_tbl x_ev r : SourceValue F} {h h' : Heap F} {calls : List (Call F)},
      k + es.length < 1000 →
      RepList evListEnum EvRep h es x_ev →
      ObsFn W "KernelRoles::validate_eqns_equations"
        [x_rc, x_tbl, .field (roleNum ro), x_ev, .field (k : F)] h r h' calls →
      ∀ i (hi : i < es.length), es[i] = .defeq → 64 * ro.idx + (k + i) ∉ condKeys
  | es, k, x_rc, x_tbl, x_ev, r, h, h', calls, hk, hlist, ev => by
    cases Obs.«KernelRoles::validate_eqns_equations».obs ev with
    | Nil ld12 _ _ _ =>
      rw [← evListEnum] at ld12
      obtain rfl := Lib.rep_nil_of_load hlist ld12
      intro i hi
      cases hi
    | Cons x_e x_rest v432 m433 cs435 cs444 v451 ld12 sg440 op493 ev446 hc =>
      rw [← evListEnum] at ld12
      obtain ⟨e, rest, rfl, he_rep, hrest_rep⟩ := Lib.rep_cons_of_load hlist ld12
      have tailMember : (⟨"KernelRoles::validate_eqns_equations",
          [x_rc, x_tbl, .field (roleNum ro), x_rest, v451], m433⟩ : Call F) ∈ calls := by
        rw [hc]; simp
      have ext1 : Heap.Extends h m433 := (ev.call_heap_bounds tailMember).1
      have hk0 : k < 1000 := by simp at hk; omega
      have hhead : e = .defeq → 64 * ro.idx + k ∉ condKeys := by
        intro hed
        match sg440 with
        | .Defeq (ev82 := ev82) (heq105 := heq105) .. =>
          exact eqns_conditional_zero hk0 ev82 heq105
        | .Proof (hne239 := hne239) .. =>
          subst hed
          rcases he_rep with ⟨-, hv⟩ | ⟨_, _, hpr, _, _⟩
          · exact (hne239 [] rfl hv).elim
          · cases hpr
      obtain rfl := Decl.evalBinOp_add_one k op493
      have htail := validate_eqns_equations_kinds (k + 1) (by simp at hk ⊢; omega)
        (repList_heapMono₂ evListEnum evRep_heapMono₂ ext1 hrest_rep) ev446
      intro i hi hdef
      cases i with
      | zero => simpa using hhead hdef
      | succ i =>
        have := htail i (by simp at hi; omega) hdef
        rwa [show k + (i + 1) = k + 1 + i by omega]

/-! ## A role's validation checks its evidence -/

/-- **The evidence of `ro` in `t` matches its equations.** -/
def EvidenceOk (t : Ix.Kernel.RoleTable) (ro : Ix.Kernel.Role) : Prop :=
  ∃ arr : Array (Ix.Kernel.Evidence _root_.Address), (ro, arr) ∈ t.evidence.toList ∧
    (arr.size == ((Ix.Kernel.Role.spec (md := .anon)) ro).evidenceAllowed.length &&
      (arr.toList.zip ((Ix.Kernel.Role.spec (md := .anon)) ro).evidenceAllowed).all
        (fun x => x.1.allowedBy x.2)) = true

private theorem evList_length {es : List (Ix.Kernel.Evidence _root_.Address)}
    {l r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W Obs.Names.«Lists::length<KernelRoles::RoleEvidence>» [l] h r h' cs)
    (hl : RepList evListEnum EvRep h es l) :
    r = .field (es.length : F) ∧ h' = h := by
  have ev' : ObsFn W (Instance.mk "Lists::length" [.named "KernelRoles::RoleEvidence" []]).symbol
      [l] h r h' cs := by
    rw [Obs.Names.«Lists::length<KernelRoles::RoleEvidence>».symbol]; exact ev
  have hl' : RepList (Instance.mk "Lists::Node" [.named "KernelRoles::RoleEvidence" []]).symbol
      EvRep h es l := by
    rw [Obs.Names.«Lists::Node<KernelRoles::RoleEvidence>».symbol]; exact hl
  exact Lib.Lists.length_spec ev' hl'

theorem all_zip_of_getElem :
    ∀ {es : List (Ix.Kernel.Evidence _root_.Address)} {ks : List (Option Bool)},
      (∀ i (h1 : i < es.length) (h2 : i < ks.length), es[i].allowedBy ks[i] = true) →
      (es.zip ks).all (fun x => x.1.allowedBy x.2) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | e :: es, k :: ks, h => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
    exact ⟨h 0 (by simp) (by simp),
      all_zip_of_getElem (fun i h1 h2 => h (i + 1) (by simp; omega) (by simp; omega))⟩

private theorem eq_of_mem_nodup_fst {α β : Type} :
    ∀ {l : List (α × β)} {k : α} {v₁ v₂ : β},
      (l.map (·.1)).Nodup → (k, v₁) ∈ l → (k, v₂) ∈ l → v₁ = v₂
  | [], _, _, _, _, h1, _ => by cases h1
  | (a, b) :: ls, k, v₁, v₂, hnd, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with heq1 | ht1
    · injection heq1 with hk hv1
      subst hk hv1
      rcases List.mem_cons.mp h2 with heq2 | ht2
      · injection heq2 with _ hv2
        exact hv2.symm
      · exact absurd (List.mem_map_of_mem (f := (·.1)) ht2) hnd.1
    · rcases List.mem_cons.mp h2 with heq2 | ht2
      · injection heq2 with hk _
        subst hk
        exact absurd (List.mem_map_of_mem (f := (·.1)) ht1) hnd.1
      · exact eq_of_mem_nodup_fst hnd.2 ht1 ht2

/-- The evidence the lookup found, with its length the count. -/
theorem found_of_len {t : Ix.Kernel.RoleTable} {ro : Ix.Kernel.Role}
    {es : List (Ix.Kernel.Evidence _root_.Address)} {n : F}
    (hsz : ∀ p ∈ t.evidence.toList, p.2.size < 256)
    (hes : es = [] ∨ ∃ arr, (ro, arr) ∈ t.evidence.toList ∧ arr.toList = es)
    (heq : (Value.field (es.length : F) : SourceValue F) = .field n) (hn0 : 0 < n.val) :
    ∃ arr, (ro, arr) ∈ t.evidence.toList ∧ arr.toList = es ∧ arr.size = n.val := by
  rcases hes with rfl | ⟨arr, hmem, harr⟩
  · exfalso
    have hz := congrArg ZMod.val (Value.field.inj heq)
    simp only [List.length_nil, Nat.cast_zero, ZMod.val_zero] at hz
    omega
  · refine ⟨arr, hmem, harr, ?_⟩
    have hz := congrArg ZMod.val (Value.field.inj heq)
    have hlt : arr.size < 256 := by simpa using hsz _ hmem
    rw [← harr, Array.length_toList, Claim.val_of_lt_u32 (by omega)] at hz
    exact hz

/-- **A role with equations: its observed validation checks its evidence.** -/
theorem validate_role_evidence {t : Ix.Kernel.RoleTable} {ro : Ix.Kernel.Role}
    {x_rc x_tbl r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    (htbl : TableRep t h x_tbl) (hsz : ∀ p ∈ t.evidence.toList, p.2.size < 256)
    (he : RoleVal.roleHasEquations ro = true)
    (ev : ObsFn W "KernelRoles::validate_role" [x_rc, x_tbl, .field (roleNum ro)] h r h'
      calls) :
    EvidenceOk t ro := by
  let c₀ : Ctx := { E := default, env := default, t := t, lim := none }
  have hk25 := kind_of_equations he
  have hkind : ∀ {c : Nat}, c < 7 →
      (Value.field (c : F) : SourceValue F) = .field (RoleVal.roleSpecKindNat ro : F) →
      RoleVal.roleSpecKindNat ro = c := fun hc hh =>
    (Claim.natCast_inj_of_lt_u32 (by omega) (by have := kind_lt ro; omega)
      (Value.field.inj hh)).symm
  cases Obs.«KernelRoles::validate_role».obs ev with
  | n0 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs140
      ev14 ev47 ld41 ev80 ev100 _ ev124 ev142 hc183 =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    have := hkind (c := 0) (by decide) (by simpa using hsk_f)
    omega
  | n1 v1 m2 cs12 v31 m32 p39 cs45 _ _ _ _ _ _ _ _ _ ev14 ev47 ld41 _ _ _ ev124 _ hc227 =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    have := hkind (c := 1) (by decide) (by simpa using hsk_f)
    omega
  | n3 v1 m2 cs12 v31 m32 p39 cs45 _ _ _ _ _ _ _ _ _ ev14 ev47 ld41 _ _ _ ev124 _ hc323 =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    have := hkind (c := 3) (by decide) (by simpa using hsk_f)
    omega
  | n6 v1 m2 cs12 v31 m32 p39 cs45 _ _ _ _ _ _ _ _ _ ev14 ev47 ld41 _ _ _ ev124 _ hc_wrap =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    have := hkind (c := 6) (by decide) (by simpa using hsk_f)
    omega
  | n4 v1 m2 cs12 v31 m32 p39 cs45 _ _ _ _ _ _ _ _ _ ev14 ev47 ld41 _ _ _ ev124 _ hc367 =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    have := hkind (c := 4) (by decide) (by simpa using hsk_f)
    omega
  | n2 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs236
      ev14 ev47 ld41 ev80 ev100 _ ev124 ev238 hc279 =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    have hsk : RoleVal.roleSpecKindNat ro = 2 := hkind (by decide) (by simpa using hsk_f)
    obtain ⟨ext_ba, a, ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htbl ev14
    have ext_m111 : Heap.Extends m2 m111 :=
      ev47.heap_extends.trans (ev80.heap_extends.trans
        (ev100.heap_extends.trans ev124.heap_extends))
    match Obs.«KernelRoles::validate_op».obs ev238 with
    | .other (heq575 := hbad) .. => exact (zero_ne_one (Value.field.inj hbad)).elim
    | .Defn (m2 := rawHeap) (m200 := m102_op) (m209 := m111_op) (m260 := m162)
        (m391 := m_sg2) (ev14 := rawLoad) (sg207 := sg109) (ev242 := ev144) (ev221 := ev123)
        (ev272 := ev174) (sg398 := sg2) (ev412 := ev204) (ev453 := ev245) (ev473 := ev265)
        (heq482 := heq274) (ev488 := ev280) .. =>
      have ext_safe : Heap.Extends rawHeap m102_op := by
        cases sg109 with
        | Safe _ _ he64 _ => rw [he64]
        | other _ heq95 _ _ _ => exact absurd (Value.field.inj heq95) zero_ne_one
      have ext_sg : Heap.Extends m111 m102_op := rawLoad.heap_extends.trans ext_safe
      have ext_sg2 : Heap.Extends m162 m_sg2 := by
        cases sg2 with
        | n1 _ _ _ _ _ _ _ _ _ e1 e2 e3 e4 _ =>
          exact e1.heap_extends.trans (e2.heap_extends.trans (e3.heap_extends.trans
            e4.heap_extends))
        | other _ _ _ e1 _ _ he' _ => rw [he']; exact e1.heap_extends
      have ext_w : Heap.Extends m111 m111_op :=
        ext_sg.trans (ev144.heap_extends.trans ev123.heap_extends)
      have htbl_sg2 : TableRep c₀.t m_sg2 x_tbl :=
        htbl.mono (ext_ba.trans (ext_m111.trans (ext_w.trans (ev174.heap_extends.trans ext_sg2))))
      obtain ⟨es, hlist, hes⟩ :=
        role_evidence_step (ScopedCtx.unrestricted c₀) ev204 x_tbl ro rfl htbl_sg2
      obtain ⟨rfl, rfl⟩ := evList_length ev245 hlist
      have htab := op_table ro
      rw [hsk] at htab
      cases hn : RolesAux.evalLitTable
          (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_equation_count.body) (roleNum ro) with
      | none => simp [hn] at htab
      | some n =>
        cases hpp : RolesAux.evalLitTable
            (RolesAux.matchArms IxVM_A.KernelRoleSpec.op_evidence_is_proof.body) (roleNum ro) with
        | none => simp [hn, hpp] at htab
        | some pp =>
          simp only [hn, hpp, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq] at htab
          obtain ⟨hn0, hkinds⟩ := htab
          obtain ⟨rfl, -⟩ := op_equation_count_val hn ev265
          obtain ⟨arr, hmem, harr, hsize⟩ := found_of_len hsz hes heq274 hn0
          have hk := validate_op_equations_kinds hpp
            (repList_heapMono₂ evListEnum evRep_heapMono₂
              (ev245.heap_extends.trans ev265.heap_extends) hlist) ev280
          refine ⟨arr, hmem, ?_⟩
          rw [hkinds, harr]
          simp only [Bool.and_eq_true, beq_iff_eq, List.length_replicate]
          refine ⟨hsize, all_zip_of_getElem (fun i h1 h2 => ?_)⟩
          rw [List.getElem_replicate]
          exact hk _ (List.getElem_mem h1)
  | n5 v1 m2 cs12 v31 m32 p39 cs45 v67 v68 m70 cs78 m90 cs98 m111 cs122 cs376
      ev14 ev47 ld41 ev80 ev100 _ ev124 ev378 hc419 =>
    obtain ⟨hsk_f, _⟩ := RoleVal.role_spec_kind_spec ev124
    have hsk : RoleVal.roleSpecKindNat ro = 5 := hkind (by decide) (by simpa using hsk_f)
    obtain ⟨ext_ba, a, ha_m2, had⟩ := RoleVal.role_bound_addr_uncond htbl ev14
    have ext_m111 : Heap.Extends m2 m111 :=
      ev47.heap_extends.trans (ev80.heap_extends.trans
        (ev100.heap_extends.trans ev124.heap_extends))
    obtain ⟨_, _, _, _, _, _, m101_eq, _, _, m130_eq, _, _, m151_eq, _, _, m182_eq, _,
      _, m_anc, _,
      v209, m210, cs220, v239, m240, cs250, v280, v281, m283, cs291, m303, cs311, cs326,
      _, sg108, ev140, _, ev192, ev163, ev_anc, ev222, ev252, ev293, ev313, heq322, ev328, hc368⟩ :=
      Obs.«KernelRoles::validate_eqns».obs ev378
    have ext_sg : Heap.Extends m111 m101_eq := by
      cases sg108 with
      | Safe _ _ he63 _ => rw [he63]
      | other _ heq94 _ _ _ => exact absurd (Value.field.inj heq94) zero_ne_one
    have ext_w : Heap.Extends m111 m_anc :=
      ext_sg.trans (ev140.heap_extends.trans (ev192.heap_extends.trans
        (ev163.heap_extends.trans ev_anc.heap_extends)))
    have htbl_m210 : TableRep c₀.t m210 x_tbl :=
      htbl.mono (ext_ba.trans (ext_m111.trans (ext_w.trans ev222.heap_extends)))
    obtain ⟨es, hlist, hes⟩ :=
      role_evidence_step (ScopedCtx.unrestricted c₀) ev252 x_tbl ro rfl htbl_m210
    obtain ⟨rfl, rfl⟩ := evList_length ev293 hlist
    have htab := eqns_table ro
    rw [hsk] at htab
    cases hn : RolesAux.evalLitTable
        (RolesAux.matchArms IxVM_A.KernelRoleSpec.eqns_equation_count.body) (roleNum ro) with
    | none => simp [hn] at htab
    | some n =>
      simp only [hn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne] at htab
      obtain ⟨⟨⟨hn0, hlen⟩, hcond⟩, hnot⟩ := htab
      obtain ⟨rfl, -⟩ := eqns_equation_count_val hn ev313
      obtain ⟨arr, hmem, harr, hsize⟩ := found_of_len hsz hes heq322 hn0
      have hlenes : es.length = n.val := by rw [← harr, Array.length_toList, hsize]
      have hlt256 : arr.size < 256 := by simpa using hsz _ hmem
      have hk := validate_eqns_equations_kinds 0 (by omega)
        (repList_heapMono₂ evListEnum evRep_heapMono₂
          (ev293.heap_extends.trans ev313.heap_extends) hlist)
        (by rw [Nat.cast_zero]; exact ev328)
      refine ⟨arr, hmem, ?_⟩
      rw [harr]
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨by rw [hsize, hlen], all_zip_of_getElem (fun i h1 h2 => ?_)⟩
      generalize hK : ((Ix.Kernel.Role.spec (md := .anon)) ro).evidenceAllowed = kinds at *
      cases hei : es[i] with
      | defeq =>
        have hnc := hk i h1 hei
        rw [Nat.zero_add] at hnc
        rcases hcond i (by omega) with hc | hc
        · exact absurd hc hnc
        · rw [List.getElem?_eq_getElem h2] at hc
          rw [Option.some.inj hc]
          rfl
      | proof thm =>
        have hne := hnot _ (List.getElem_mem h2)
        cases hk' : kinds[i] with
        | none => rfl
        | some b =>
          cases b with
          | false => rfl
          | true => exact absurd hk' hne

/-! ## The theorems -/

/-- **`ValidationsCheckEvidence` holds of every observed run.** -/
theorem validationsCheckEvidence : ValidationsCheckEvidence := by
  intro t x_tbl v r h₁ h₂ h' cs₂ cs₃ htrep hend hsz hallb ev_bound ev_admit
  have hraw : ∀ ro, ValidateRoleRaw h₂ x_tbl ro := fun ro =>
    admit_all_groups_raw 80 0 rfl (by rw [Nat.cast_zero]; exact ev_admit) _ (Nat.zero_le _)
      (RoleVal.groupOf_lt_80 ro) ro (RoleVal.mem_groupRoles_groupOf ro)
  have hok : ∀ ro, RoleVal.roleHasEquations ro = true → EvidenceOk t ro := by
    intro ro hro
    obtain ⟨rc, r', h, h'', cs, ext, ev⟩ := hraw ro
    exact validate_role_evidence (htrep.mono (ev_bound.heap_extends.trans ext)) hsz hro ev
  refine ⟨fun p hp hpe => ?_, fun ro hro => ?_⟩
  · obtain ⟨arr, harr, hcond⟩ := hok p.1 hpe
    have e : arr = p.2 := eq_of_mem_nodup_fst hend harr hp
    subst e
    exact hcond
  · obtain ⟨arr, harr, -⟩ := hok ro hro
    exact List.mem_map.mpr ⟨(ro, arr), harr, rfl⟩

/-- **The table a binding run loads is the admitted table of bytes the run hashed**, for every
observed run: the residual theorem's hypothesis `tableAdmits`. -/
theorem loadedTableAdmits : LoadedTableAdmits :=
  loadedTableAdmits_of_validations validationsCheckEvidence
end TableAdmitsValidate

section TableAdmitsPrelude
open IxVM.Consistency
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open IxVM.Refinement.Core

set_option linter.unusedVariables false

/-- **A loaded table that binds every role pins the prelude**, for every observed load. -/
theorem loadedTablePinsPrelude : LoadedTablePinsPrelude := by
  intro a x_a x_tbl h h₁ cs₁ t ev htf hall
  obtain ⟨hP, lb, v, cs', hpb, evpin⟩ := RoleVal.load_role_table_bindings ev
  have hpin := RoleVal.assert_basis_pinned_loop hpb 37 0 rfl (Heap.Extends.refl _)
    (by rw [Nat.cast_zero]; exact evpin)
  have hext : Heap.Extends hP h₁ := evpin.heap_extends
  obtain ⟨-, bp, byRole, byAddr, evm, hl, -, -, ⟨est, hbstt, -, hcov⟩, -⟩ := htf
  obtain ⟨-, bp', byRole', byAddr', evm', ents, es, hl', -, -, hbst, hidx⟩ := hpb.mono hext
  rw [hl] at hl'
  injection hl' with hv
  injection hv with _ _ hxs
  simp only [List.cons.injEq, and_true] at hxs
  obtain ⟨-, -, rfl, -⟩ := hxs
  have hes : est = es := RoleVal.rbtreeEntries_det hbstt.1 hbst.1
  subst hes
  obtain ⟨b₀, t₀, hdef, hadm, hdef_eq⟩ := StoreInhabit.preludePinned_default
  refine ⟨b₀, t₀, hdef, hadm, fun ro hro => ?_⟩
  obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp (hall ro)
  obtain ⟨b, hb, hmem⟩ := hcov ro a' (Claim.mem_bound_of_addressOf_eq_some ha')
  rcases (hidx b _).mp hmem with h0 | ⟨ro', hm', hw⟩
  · cases h0
  · obtain rfl := RolesAux.roleNum_add_one_inj (Value.field.inj hw)
    rw [ha', ← hdef_eq ro hro, hpin ro hro (Nat.zero_le _) b hm', hb]
end TableAdmitsPrelude

section ClaimDecode
open IxVM.Refinement.Claim
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Refinement.Core
open IxVM_A (F)
open Ix (Claim ClaimContext AssumptionTree)

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false

/-! ## Helpers -/

private theorem bd_blake3Pure_hash_size (b : ByteArray) :
    (Address.blake3Pure b).hash.size = 32 := by
  cases b with
  | mk arr =>
    have h := Ingress.blake3Pure_eq arr.toList
    simp only [Array.toArray_toList] at h
    rw [h]
    exact (Blake3.Pure.digest arr.toList).size_toArray

private theorem bd_getScope_ok_inv {variant : UInt64} {bs : List UInt8} {i : Nat}
    {fmt valByte : UInt8}
    (h1 : Ixon.getU8 { idx := i, bytes := ⟨bs.toArray⟩ } =
      .ok fmt { idx := i + 1, bytes := ⟨bs.toArray⟩ })
    (h2 : Ixon.getU8 { idx := i + 1, bytes := ⟨bs.toArray⟩ } =
      .ok valByte { idx := i + 2, bytes := ⟨bs.toArray⟩ })
    {w : UInt8} {st : Ixon.GetState}
    (hok : Claim.getScope variant { idx := i, bytes := ⟨bs.toArray⟩ } = .ok w st) :
    w = valByte ∧ st = { idx := i + 2, bytes := ⟨bs.toArray⟩ } := by
  unfold Claim.getScope at hok
  simp only [bind, EStateM.bind, pure, EStateM.pure, h1] at hok
  by_cases hfmt : (fmt == Ixon.Env.OBJECT_FORMAT) = true
  case neg =>
    simp [hfmt, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok
  simp only [hfmt, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, h2] at hok
  by_cases hc1 : (valByte == Claim.validatorForVariant variant) = true
  · simp only [hc1, ↓reduceIte] at hok
    obtain ⟨hw, hst⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    exact ⟨hw.symm, hst⟩
  simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc2 : (valByte == Claim.VALIDATOR_ERASED_LEAN_ASSUMED &&
      Claim.variantMayAssume variant) = true
  · simp only [hc2, ↓reduceIte] at hok
    obtain ⟨hw, hst⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    exact ⟨hw.symm, hst⟩
  simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc3 : (valByte == Claim.VALIDATOR_ERASED_LEAN_CLASS &&
      variant == Claim.VARIANT_CHECK_ENV_CLAIM) = true
  · simp only [hc3, ↓reduceIte] at hok
    obtain ⟨hw, hst⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    exact ⟨hw.symm, hst⟩
  simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc4 : (Claim.validatorForVariant variant == Claim.VALIDATOR_ERASED_LEAN &&
      valByte == Claim.VALIDATOR_ERASED_LEAN_RETIRED) = true
  · simp [hc4, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok
  simp only [hc4, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc5 : (Claim.validatorForVariant variant == Claim.VALIDATOR_COMPILE_V2 &&
      valByte == Claim.VALIDATOR_COMPILE_V1_RETIRED) = true
  · simp [hc5, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok
  simp only [hc5, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc6 : (valByte == Claim.VALIDATOR_RESOURCE_RETIRED) = true
  · simp [hc6, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok
  simp only [hc6, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc7 : (valByte == Claim.VALIDATOR_ERASED_LEAN_MODES_RESERVED ||
      valByte == Claim.VALIDATOR_COMPILE_V3_RESERVED) = true
  · simp [hc7, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok
  · simp [hc7, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok

/-- A `binding` claim's payload is read at variant `10`. -/
private theorem bd_getPayload_binding_variant {variant : UInt64} {valByte : UInt8}
    {s : Ixon.GetState} {spec a : _root_.Address} {st : Ixon.GetState}
    (hok : Claim.getPayload variant valByte s = .ok (Claim.binding spec a) st) :
    variant = 10 := by
  unfold Claim.getPayload at hok
  by_cases hv3 : (variant == Claim.VARIANT_EVAL_CLAIM) = true
  · simp only [hv3, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv3, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv4 : (variant == Claim.VARIANT_CHECK_CLAIM) = true
  · simp only [hv4, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv4, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv5 : (variant == Claim.VARIANT_CHECK_ENV_CLAIM) = true
  · simp only [hv5, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv5, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv6 : (variant == Claim.VARIANT_REVEAL_CLAIM) = true
  · simp only [hv6, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv6, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv7 : (variant == Claim.VARIANT_CONTAINS_CLAIM) = true
  · simp only [hv7, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv7, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv8 : (variant == Claim.VARIANT_CATALOG_CLAIM) = true
  · simp only [hv8, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv8, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv10 : (variant == Claim.VARIANT_BINDING_CLAIM) = true
  · exact beq_iff_eq.mp hv10
  simp only [hv10, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv13 : (variant == Claim.VARIANT_COMPILE_CLAIM) = true
  · simp only [hv13, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv13, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv19 : (variant == Claim.VARIANT_ELAB_CLAIM) = true
  · simp only [hv19, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp [hv19, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok

/-! ## `IxVM::verify_claim` on a binding claim -/

/-- **`IxVM::verify_claim` on a `binding spec a` claim**: the run hashed a collision with the
claim's bytes, or it called `KernelRoles::validate_binding` on the address `a`. -/
theorem verify_claim_decode_binding_spec
    {d : Digest} {value : SourceValue F} {heap : Heap F} {calls : List (Call F)}
    (ev : ObsFn W verifyClaim [digestValue d] [] value heap calls)
    {bytes : ByteArray} {c : Claim} (hde : Claim.de bytes = .ok c)
    (hpack : packDigest (Address.blake3Pure bytes) = d)
    {spec a : _root_.Address} (hcb : c = Claim.binding spec a) (V : View) :
    V.HashedCollision (bytes :: IxVM.Consistency.committedFootprint) calls ∨
      RoleVal.ValidateBindingIn calls a := by
  obtain ⟨cs_run, ev_run, hc_top⟩ := Obs.«IxVM::verify_claim».obs ev
  have hsub_run : ∀ cl ∈ cs_run, cl ∈ calls := fun cl hcl => by rw [hc_top]; simp [hcl]
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelClaim.run_claim.lookup
    (by simp [IxVM_A.KernelClaim.run_claim, ControlLower.hasControl]) ev_run
  simp only [IxVM_A.KernelClaim.run_claim] at d0
  -- 1. `let (idx, len) = hint::<(Field, Field)>("ixvm.io.claim", digest);`
  obtain ⟨v_hint, m_hint, bs_hint, c_hint, c1, d_hint, mt_hint, d1, rfl⟩ := d0.letValue_inv
  obtain ⟨_, _, d_harg, _, rfl⟩ := d_hint.hint_inv
  obtain ⟨_, rfl, rfl⟩ := d_harg.var_inv
  obtain ⟨_, -, -, ml_hint⟩ := matchPattern_tuple_inv mt_hint
  obtain ⟨x_idx, _, _, _, rfl, mt_idx, ml_hint1, rfl⟩ := matchListWith_cons_inv ml_hint
  obtain rfl := matchPattern_bind_inv mt_idx
  obtain ⟨x_len, _, _, _, rfl, mt_len, ml_hint2, rfl⟩ := matchListWith_cons_inv ml_hint1
  obtain rfl := matchPattern_bind_inv mt_len
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_hint2
  -- 2. `let bytes = IxByteStream::read_finite_byte_stream(0, idx, len);`
  obtain ⟨x_bytes, m_read, bs_read, c_read, c2, d_read, mt_read, d2, rfl⟩ := d1.letValue_inv
  obtain ⟨_, _, _, cs_read, a_read, ev_read, rfl⟩ := d_read.call_inv
  rw [instanceName_plain_some] at ev_read
  obtain ⟨_, _, _, _, _, rfl, d_r0, a_read1, rfl⟩ := a_read.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d_r0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d_r1, a_read2, rfl⟩ := a_read1.cons_inv
  obtain ⟨l_r1, rfl, rfl⟩ := d_r1.var_inv; simp at l_r1; subst l_r1
  obtain ⟨_, _, _, _, _, rfl, d_r2, a_read3, rfl⟩ := a_read2.cons_inv
  obtain ⟨l_r2, rfl, rfl⟩ := d_r2.var_inv; simp at l_r2; subst l_r2
  obtain ⟨rfl, rfl, rfl⟩ := a_read3.nil_inv
  obtain rfl := matchPattern_bind_inv mt_read
  obtain ⟨_, rawBytes, hraw_lt, -, hst_raw⟩ := Ingress.read_finite_byte_stream_spec ev_read
  -- 3. `let h = Blake3::hash(bytes);`
  obtain ⟨x_h, m_hash, bs_hash, c_hash, c3, d_hash, mt_hash, d3, rfl⟩ := d2.letValue_inv
  obtain ⟨_, _, _, cs_hash, a_hash, ev_hash, rfl⟩ := d_hash.call_inv
  rw [instanceName_plain_some] at ev_hash
  obtain ⟨_, _, _, _, _, rfl, d_h0, a_hash1, rfl⟩ := a_hash.cons_inv
  obtain ⟨l_h0, rfl, rfl⟩ := d_h0.var_inv; simp at l_h0; subst l_h0
  obtain ⟨rfl, rfl, rfl⟩ := a_hash1.nil_inv
  obtain rfl := matchPattern_bind_inv mt_hash
  obtain ⟨ext_hash, rfl, hcv_raw⟩ :=
    Ingress.hash_digest_spec hst_raw (Ingress.native_of_lt hraw_lt) ev_hash
  have hhashed_raw : Hashed calls ⟨rawBytes.toArray⟩ :=
    Ingress.hashed_of_call (hsub_run _ (by simp [instanceName_plain_some])) hst_raw
  -- 4. `assert_eq!(Blake3::pack_digest(h), digest, ...);`
  obtain ⟨_, m_eq1, bs_eq1, c_eq1, c4, d_eq1, mt_eq1, d4, rfl⟩ := d3.letValue_inv
  obtain ⟨_, a_eq1, ap_eq1⟩ := d_eq1.builtin_inv
  obtain ⟨v_pd, _, m_pd, _, _, rfl, d_pd, a_eq1', rfl⟩ := a_eq1.cons_inv
  obtain ⟨_, _, _, cs_pd, a_pd, ev_pd, rfl⟩ := d_pd.call_inv
  rw [instanceName_plain_some] at ev_pd
  obtain ⟨_, _, _, _, _, rfl, d_pd0, a_pd1, rfl⟩ := a_pd.cons_inv
  obtain ⟨l_pd0, rfl, rfl⟩ := d_pd0.var_inv; simp at l_pd0; subst l_pd0
  obtain ⟨rfl, rfl, rfl⟩ := a_pd1.nil_inv
  obtain ⟨_, _, _, _, _, rfl, d_dig, a_eq1'', rfl⟩ := a_eq1'.cons_inv
  obtain ⟨l_dig, rfl, rfl⟩ := d_dig.var_inv; simp at l_dig; subst l_dig
  obtain ⟨rfl, rfl, rfl⟩ := a_eq1''.nil_inv
  obtain ⟨heq_pd, rfl⟩ := Builtin.assertEq_inv ap_eq1
  obtain rfl := matchPattern_wildcard_inv mt_eq1
  obtain ⟨hv_pd, rfl⟩ := pack_digest_spec ev_pd
  rw [hv_pd, hcv_raw] at heq_pd
  have hblk_eq : Address.blake3Pure ⟨rawBytes.toArray⟩ = Address.blake3Pure bytes := by
    apply packDigest_inj (bd_blake3Pure_hash_size _) (bd_blake3Pure_hash_size _)
    have hp := digestValue_inj heq_pd
    rw [← hpack] at hp
    rw [Ingress.blake3Pure_eq]
    exact hp
  by_cases heq_bytes : (⟨rawBytes.toArray⟩ : ByteArray) = bytes
  case neg =>
    exact .inl (.inl ⟨Address.blake3Pure bytes, bytes, ⟨rawBytes.toArray⟩,
      .inr (.inl ⟨by simp, rfl⟩), hhashed_raw, heq_bytes, hblk_eq⟩)
  -- No collision on the claim's bytes: `⟨rawBytes.toArray⟩ = bytes`
  rw [← heq_bytes] at hde
  -- Unpack `Claim.de ⟨rawBytes.toArray⟩ = .ok c`
  have hget_top : ∃ st_end, Claim.get { idx := 0, bytes := ⟨rawBytes.toArray⟩ } = .ok c st_end := by
    unfold Claim.de Ixon.runGetExact EStateM.run at hde
    cases hres : Claim.get { idx := 0, bytes := ⟨rawBytes.toArray⟩ } with
    | error e s => simp [hres] at hde
    | ok c' s =>
      simp only [hres] at hde
      by_cases hidx : s.idx = (ByteArray.mk rawBytes.toArray).size
      · simp [hidx] at hde; subst hde; exact ⟨s, rfl⟩
      · simp [hidx] at hde
  obtain ⟨st_end, hget_claim⟩ := hget_top
  -- 5. `let (tag, s) = IxonDeserialize::get_tagn4(bytes);`
  obtain ⟨v_tagn, m_tagn, bs_tagn, c_tagn, c5, d_tagn, mt_tagn, d5, rfl⟩ := d4.letValue_inv
  obtain ⟨_, _, _, cs_tagn, a_tagn, ev_tagn, rfl⟩ := d_tagn.call_inv
  rw [instanceName_plain_some] at ev_tagn
  obtain ⟨_, _, _, _, _, rfl, d_tn0, a_tn1, rfl⟩ := a_tagn.cons_inv
  obtain ⟨l_tn0, rfl, rfl⟩ := d_tn0.var_inv; simp at l_tn0; subst l_tn0
  obtain ⟨rfl, rfl, rfl⟩ := a_tn1.nil_inv
  obtain ⟨_, hv_tagn, -, ml_tagn⟩ := matchPattern_tuple_inv mt_tagn
  subst hv_tagn
  obtain ⟨x_tag0, _, _, _, rfl, mt_tag0, ml_tagn1, rfl⟩ := matchListWith_cons_inv ml_tagn
  obtain rfl := matchPattern_bind_inv mt_tag0
  obtain ⟨x_s0, _, _, _, rfl, mt_s0, ml_tagn2, rfl⟩ := matchListWith_cons_inv ml_tagn1
  obtain rfl := matchPattern_bind_inv mt_s0
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_tagn2
  obtain ⟨rfl, tag, n1, restPtr1, hok_tag, hs_n1, htagn_tup⟩ :=
    TagN.getTagN4_refines_at (i := 0) (by simpa using Ingress.Stream.mono ext_hash hst_raw) ev_tagn.erase
  simp only [Nat.zero_add] at hok_tag hs_n1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htagn_tup
  obtain ⟨rfl, rfl⟩ := htagn_tup
  -- 6. `let (flag, size) = tag;`
  obtain ⟨v_ft, m_ft, bs_ft, c_ft, c6, d_ft, mt_ft, d6, rfl⟩ := d5.letValue_inv
  obtain ⟨l_ft, rfl, rfl⟩ := d_ft.var_inv; simp at l_ft
  obtain ⟨_, hv_ft, -, ml_ft⟩ := matchPattern_tuple_inv mt_ft
  rw [← l_ft] at hv_ft
  simp only [Value.tuple.injEq] at hv_ft
  subst hv_ft
  obtain ⟨x_flag, _, _, _, hxf, mt_flag, ml_ft1, rfl⟩ := matchListWith_cons_inv ml_ft
  obtain rfl := matchPattern_bind_inv mt_flag
  obtain ⟨x_size, _, _, _, hxs, mt_size, ml_ft2, rfl⟩ := matchListWith_cons_inv ml_ft1
  obtain rfl := matchPattern_bind_inv mt_size
  obtain ⟨_, rfl⟩ := matchListWith_nil_inv ml_ft2
  simp only [List.cons.injEq] at hxf
  obtain ⟨rfl, hxf'⟩ := hxf
  rw [← hxf'] at hxs
  simp only [List.cons.injEq] at hxs
  obtain ⟨rfl, _⟩ := hxs
  -- 7. `assert_eq!(flag, 14, ...);`
  obtain ⟨_, m_eq2, bs_eq2, c_eq2, c7, d_eq2, mt_eq2, d7, rfl⟩ := d6.letValue_inv
  have ext_eq2 := d_eq2.heap_extends
  obtain rfl := matchPattern_wildcard_inv mt_eq2
  -- 8. `let [_, sz1, sz2, sz3, sz4, sz5, sz6, sz7] = size;`
  obtain ⟨_, m_sz, bs_sz, c_sz, c8, d_sz, mt_sz, d8, rfl⟩ := d7.letValue_inv
  obtain ⟨l_sz0, rfl, rfl⟩ := d_sz.var_inv; simp at l_sz0
  obtain ⟨_, hv_sz, -, ml_sz0⟩ := matchPattern_array_inv mt_sz
  rw [← l_sz0, TagN.u64Value] at hv_sz
  simp only [Value.tuple.injEq] at hv_sz
  subst hv_sz
  obtain ⟨_, _, _, _, hsz0, mt_w0, ml_sz1, rfl⟩ := matchListWith_cons_inv ml_sz0
  obtain rfl := matchPattern_wildcard_inv mt_w0
  obtain ⟨sz1, _, _, _, hsz1, mt_w1, ml_sz2, rfl⟩ := matchListWith_cons_inv ml_sz1
  obtain rfl := matchPattern_bind_inv mt_w1
  obtain ⟨sz2, _, _, _, hsz2, mt_w2, ml_sz3, rfl⟩ := matchListWith_cons_inv ml_sz2
  obtain rfl := matchPattern_bind_inv mt_w2
  obtain ⟨sz3, _, _, _, hsz3, mt_w3, ml_sz4, rfl⟩ := matchListWith_cons_inv ml_sz3
  obtain rfl := matchPattern_bind_inv mt_w3
  obtain ⟨sz4, _, _, _, hsz4, mt_w4, ml_sz5, rfl⟩ := matchListWith_cons_inv ml_sz4
  obtain rfl := matchPattern_bind_inv mt_w4
  obtain ⟨sz5, _, _, _, hsz5, mt_w5, ml_sz6, rfl⟩ := matchListWith_cons_inv ml_sz5
  obtain rfl := matchPattern_bind_inv mt_w5
  obtain ⟨sz6, _, _, _, hsz6, mt_w6, ml_sz7, rfl⟩ := matchListWith_cons_inv ml_sz6
  obtain rfl := matchPattern_bind_inv mt_w6
  obtain ⟨sz7, _, _, _, hsz7, mt_w7, ml_sz8, rfl⟩ := matchListWith_cons_inv ml_sz7
  obtain rfl := matchPattern_bind_inv mt_w7
  obtain ⟨_, rfl⟩ := matchListWith_nil_inv ml_sz8
  -- 9. `assert_eq!(sz1 + ... + sz7, 0, ...);`
  obtain ⟨_, m_eq3, bs_eq3, c_eq3, c9, d_eq3, mt_eq3, d9, rfl⟩ := d8.letValue_inv
  have ext_eq3 := d_eq3.heap_extends
  obtain rfl := matchPattern_wildcard_inv mt_eq3
  -- 10. `let variant = size[0];`
  obtain ⟨x_variant, m_var, bs_var, c_var, c10, d_var, mt_var, d10, rfl⟩ := d9.letValue_inv
  obtain ⟨p_sz, d_szv, pr_sz0⟩ := d_var.index_inv
  obtain ⟨l_szv, rfl, rfl⟩ := d_szv.var_inv; simp at l_szv; subst l_szv
  obtain rfl := matchPattern_bind_inv mt_var
  -- 11. `let (format, s) = IxonDeserialize::read_byte(s);`
  obtain ⟨v_fmt, m_fmt, bs_fmt, c_fmt, c11, d_fmt, mt_fmt, d11, rfl⟩ := d10.letValue_inv
  obtain ⟨_, _, _, cs_fmt, a_fmt, ev_fmt, rfl⟩ := d_fmt.call_inv
  rw [instanceName_plain_some] at ev_fmt
  obtain ⟨_, _, _, _, _, rfl, d_f0, a_f1, rfl⟩ := a_fmt.cons_inv
  obtain ⟨l_f0, rfl, rfl⟩ := d_f0.var_inv; simp at l_f0; subst l_f0
  obtain ⟨rfl, rfl, rfl⟩ := a_f1.nil_inv
  obtain ⟨_, hv_fmt, -, ml_fmt⟩ := matchPattern_tuple_inv mt_fmt
  subst hv_fmt
  obtain ⟨x_fmt, _, _, _, rfl, mt_xfmt, ml_fmt1, rfl⟩ := matchListWith_cons_inv ml_fmt
  obtain rfl := matchPattern_bind_inv mt_xfmt
  obtain ⟨x_s1, _, _, _, rfl, mt_xs1, ml_fmt2, rfl⟩ := matchListWith_cons_inv ml_fmt1
  obtain rfl := matchPattern_bind_inv mt_xs1
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_fmt2
  obtain ⟨rfl, fmtByte, restFmt, _, hcons_fmt, hs_fmt, htup_fmt⟩ :=
    Deserialize.readByte_refines (Ingress.Stream.mono (ext_eq2.trans ext_eq3) hs_n1) ev_fmt.erase
  injection htup_fmt with htup_fmt'; simp only [List.cons.injEq, and_true] at htup_fmt'
  obtain ⟨rfl, rfl⟩ := htup_fmt'
  obtain ⟨hu8_fmt, hdrop_fmt, -⟩ := Deserialize.getU8_of_drop_cons hcons_fmt
  rw [← hdrop_fmt] at hs_fmt
  -- 12. `assert_eq!(UInt8::to_field(format), 4, ...);`
  obtain ⟨_, m_eq4, bs_eq4, c_eq4, c12, d_eq4, mt_eq4, d12, rfl⟩ := d11.letValue_inv
  have ext_eq4 := d_eq4.heap_extends
  obtain rfl := matchPattern_wildcard_inv mt_eq4
  -- 13. `let (validator, s) = IxonDeserialize::read_byte(s);`
  obtain ⟨v_val, m_val, bs_val, c_val, c13, d_val, mt_val, d13, rfl⟩ := d12.letValue_inv
  obtain ⟨_, _, _, cs_val, a_val, ev_val, rfl⟩ := d_val.call_inv
  rw [instanceName_plain_some] at ev_val
  obtain ⟨_, _, _, _, _, rfl, d_v0, a_v1, rfl⟩ := a_val.cons_inv
  obtain ⟨l_v0, rfl, rfl⟩ := d_v0.var_inv; simp at l_v0; subst l_v0
  obtain ⟨rfl, rfl, rfl⟩ := a_v1.nil_inv
  obtain ⟨_, hv_val, -, ml_val⟩ := matchPattern_tuple_inv mt_val
  subst hv_val
  obtain ⟨x_val, _, _, _, rfl, mt_xval, ml_val1, rfl⟩ := matchListWith_cons_inv ml_val
  obtain rfl := matchPattern_bind_inv mt_xval
  obtain ⟨x_s2, _, _, _, rfl, mt_xs2, ml_val2, rfl⟩ := matchListWith_cons_inv ml_val1
  obtain rfl := matchPattern_bind_inv mt_xs2
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_val2
  obtain ⟨rfl, valByte, restVal, _, hcons_val, hs_val, htup_val⟩ :=
    Deserialize.readByte_refines (Ingress.Stream.mono ext_eq4 hs_fmt) ev_val.erase
  injection htup_val with htup_val'; simp only [List.cons.injEq, and_true] at htup_val'
  obtain ⟨rfl, rfl⟩ := htup_val'
  obtain ⟨hu8_val, hdrop_val, -⟩ := Deserialize.getU8_of_drop_cons hcons_val
  rw [← hdrop_val] at hs_val
  rw [Nat.add_assoc] at hu8_val hs_val
  -- Align `Claim.get` through `getTagN 4` and `getScope`
  unfold Claim.get at hget_claim
  simp only [bind, EStateM.bind, pure, EStateM.pure, hok_tag] at hget_claim
  by_cases hflag_ne : (tag.flag != Claim.FLAG_CLAIM) = true
  · simp [hflag_ne, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hget_claim
  simp only [hflag_ne, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hget_claim
  by_cases hret9 : (tag.value == Claim.VARIANT_RESOURCE_CLAIM_RETIRED) = true
  · simp [hret9, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hget_claim
  simp only [hret9, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hget_claim
  obtain ⟨w_val, st_scope, hok_scope, hok_payload⟩ := Ixon.Verify.TagN.bind_ok_inv hget_claim
  obtain ⟨hw_val, rfl⟩ := bd_getScope_ok_inv hu8_fmt hu8_val hok_scope
  subst w_val
  subst hcb
  have htv10 : tag.value = 10 := bd_getPayload_binding_variant hok_payload
  -- 14. `match UInt8::to_field(variant) { ... }`
  obtain ⟨v_scrut, m_scrut, bs_arm, body_arm, c_scrut, c_arm, d_scrut, sel_arm, d_arm, rfl⟩ :=
    d13.matchValue_inv
  obtain ⟨_, _, _, cs_scrut, a_scrut, ev_scrut, rfl⟩ := d_scrut.call_inv
  rw [instanceName_plain_some] at ev_scrut
  obtain ⟨_, _, _, _, _, rfl, d_sc0, a_sc1, rfl⟩ := a_scrut.cons_inv
  obtain ⟨l_sc0, rfl, rfl⟩ := d_sc0.var_inv; simp at l_sc0; subst l_sc0
  obtain ⟨rfl, rfl, rfl⟩ := a_sc1.nil_inv
  obtain ⟨hv_scrut, hm_scrut⟩ := Ingress.u8_toField ev_scrut
  subst v_scrut m_scrut
  have hsub_arm : ∀ cl ∈ c_arm, cl ∈ calls := fun cl hcl =>
    hsub_run cl (by simp [hcl])
  rw [htv10] at pr_sz0 hok_payload
  change projectValue (TagN.u64Value 10) 0 = .ok x_variant at pr_sz0
  simp only [TagN.u64Value, projectValue, List.getElem?_cons_zero, pure, Except.pure,
    Except.ok.injEq] at pr_sz0
  subst x_variant
  -- Select arm `10`: skip `3`, `4`, `5`, `6`, `7`, `9`
  rcases selectArm_cons_inv sel_arm with ⟨mt3, _⟩ | ⟨_, sel_arm1⟩
  · obtain ⟨heq3, _⟩ := MatchesConst.some_inv (MatchesConst.literal 3) mt3
    simp at heq3
    exact absurd heq3 (by decide)
  rcases selectArm_cons_inv sel_arm1 with ⟨mt4, _⟩ | ⟨_, sel_arm2⟩
  · obtain ⟨heq4, _⟩ := MatchesConst.some_inv (MatchesConst.literal 4) mt4
    simp at heq4
    exact absurd heq4 (by decide)
  rcases selectArm_cons_inv sel_arm2 with ⟨mt5, _⟩ | ⟨_, sel_arm3⟩
  · obtain ⟨heq5, _⟩ := MatchesConst.some_inv (MatchesConst.literal 5) mt5
    simp at heq5
    exact absurd heq5 (by decide)
  rcases selectArm_cons_inv sel_arm3 with ⟨mt6, _⟩ | ⟨_, sel_arm4⟩
  · obtain ⟨heq6, _⟩ := MatchesConst.some_inv (MatchesConst.literal 6) mt6
    simp at heq6
    exact absurd heq6 (by decide)
  rcases selectArm_cons_inv sel_arm4 with ⟨mt7, _⟩ | ⟨_, sel_arm5⟩
  · obtain ⟨heq7, _⟩ := MatchesConst.some_inv (MatchesConst.literal 7) mt7
    simp at heq7
    exact absurd heq7 (by decide)
  rcases selectArm_cons_inv sel_arm5 with ⟨mt9, _⟩ | ⟨_, sel_arm6⟩
  · obtain ⟨heq9, _⟩ := MatchesConst.some_inv (MatchesConst.literal 9) mt9
    simp at heq9
    exact absurd heq9 (by decide)
  rcases selectArm_cons_inv sel_arm6 with ⟨mt10, rfl⟩ | ⟨nm10, _⟩
  case inr =>
    exact absurd rfl (MatchesConst.none_inv (MatchesConst.literal 10) nm10)
  obtain ⟨_, rfl⟩ := MatchesConst.some_inv (MatchesConst.literal 10) mt10
  -- Arm 10 body:
  -- `assert_eq!(UInt8::to_field(validator), 3, ...);`
  obtain ⟨_, m_b1, bs_b1, c_b1, cb1, d_b1, mt_b1, db1, rfl⟩ := d_arm.letValue_inv
  have ext_b1 := d_b1.heap_extends
  obtain rfl := matchPattern_wildcard_inv mt_b1
  -- `let (spec, s2) = IxonDeserialize::get_address(s);`
  obtain ⟨_, m_sp, bs_sp, c_sp, cb2, d_sp, mt_sp, db2, rfl⟩ := db1.letValue_inv
  obtain ⟨_, _, _, cs_sp, a_sp, ev_sp, rfl⟩ := d_sp.call_inv
  rw [instanceName_plain_some] at ev_sp
  obtain ⟨_, _, _, _, _, rfl, d_sp0, a_sp1, rfl⟩ := a_sp.cons_inv
  obtain ⟨l_sp0, rfl, rfl⟩ := d_sp0.var_inv; simp at l_sp0; subst l_sp0
  obtain ⟨rfl, rfl, rfl⟩ := a_sp1.nil_inv
  obtain ⟨_, hv_sp, -, ml_sp⟩ := matchPattern_tuple_inv mt_sp
  subst hv_sp
  obtain ⟨x_spec, _, _, _, rfl, mt_xsp, ml_sp1, rfl⟩ := matchListWith_cons_inv ml_sp
  obtain rfl := matchPattern_bind_inv mt_xsp
  obtain ⟨x_s3, _, _, _, rfl, mt_xs3, ml_sp2, rfl⟩ := matchListWith_cons_inv ml_sp1
  obtain rfl := matchPattern_bind_inv mt_xs3
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_sp2
  -- `assert_eq!(Bytes::address_eq(spec, KernelRoleSpec::spec_digest()), 1, ...);`
  obtain ⟨_, m_b3, bs_b3, c_b3, cb3, d_b3, mt_b3, db3, rfl⟩ := db2.letValue_inv
  have ext_b3 := d_b3.heap_extends
  obtain rfl := matchPattern_wildcard_inv mt_b3
  -- `let (binding, rest) = IxonDeserialize::get_address(s2);`
  obtain ⟨_, m_bd, bs_bd, c_bd, cb4, d_bd, mt_bd, db4, rfl⟩ := db3.letValue_inv
  obtain ⟨_, _, _, cs_bd, a_bd, ev_bd, rfl⟩ := d_bd.call_inv
  rw [instanceName_plain_some] at ev_bd
  obtain ⟨_, _, _, _, _, rfl, d_bd0, a_bd1, rfl⟩ := a_bd.cons_inv
  obtain ⟨l_bd0, rfl, rfl⟩ := d_bd0.var_inv; simp at l_bd0; subst l_bd0
  obtain ⟨rfl, rfl, rfl⟩ := a_bd1.nil_inv
  obtain ⟨_, hv_bd, -, ml_bd⟩ := matchPattern_tuple_inv mt_bd
  subst hv_bd
  obtain ⟨x_binding, _, _, _, rfl, mt_xbd, ml_bd1, rfl⟩ := matchListWith_cons_inv ml_bd
  obtain rfl := matchPattern_bind_inv mt_xbd
  obtain ⟨x_rest, _, _, _, rfl, mt_xrest, ml_bd2, rfl⟩ := matchListWith_cons_inv ml_bd1
  obtain rfl := matchPattern_bind_inv mt_xrest
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_bd2
  -- `let Lists::Node::Nil = (*(rest));`
  obtain ⟨_, m_nil, bs_nil, c_nil, cb5, d_nil, mt_nil, db5, rfl⟩ := db4.letValue_inv
  obtain ⟨_, d_nil_v, _⟩ := d_nil.load_inv
  obtain ⟨_, rfl, rfl⟩ := d_nil_v.var_inv
  obtain ⟨_, _, -, ml_nil⟩ := matchPattern_construct_inv mt_nil
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_nil
  -- `KernelRoles::validate_binding(binding)`
  obtain ⟨_, _, _, cs_vb, a_vb, ev_vb, rfl⟩ := db5.call_inv
  rw [instanceName_plain_some] at ev_vb
  obtain ⟨_, _, _, _, _, rfl, d_vb0, a_vb1, rfl⟩ := a_vb.cons_inv
  obtain ⟨l_vb0, rfl, rfl⟩ := d_vb0.var_inv; simp at l_vb0; subst l_vb0
  obtain ⟨rfl, rfl, rfl⟩ := a_vb1.nil_inv
  -- Align `getPayload 10 valByte` with the two `get_address` calls
  obtain ⟨ext_sp, hlen_sp, _, _, htup_sp, haddr_sp, hs_sp⟩ :=
    Deserialize.getAddress_refines (Ingress.Stream.mono ext_b1 hs_val) ev_sp.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup_sp
  obtain ⟨rfl, rfl⟩ := htup_sp
  rw [List.drop_drop] at hs_sp
  have hget_sp := getAddress_of_drop hlen_sp
  obtain ⟨ext_bd, hlen_bd, _, _, htup_bd, haddr_bd, hs_bd⟩ :=
    Deserialize.getAddress_refines (Ingress.Stream.mono ext_b3 hs_sp) ev_bd.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup_bd
  obtain ⟨rfl, rfl⟩ := htup_bd
  have hget_bd := getAddress_of_drop hlen_bd
  unfold Claim.getPayload at hok_payload
  have hv3_f : (10 == Claim.VARIANT_EVAL_CLAIM) = false := rfl
  have hv4_f : (10 == Claim.VARIANT_CHECK_CLAIM) = false := rfl
  have hv5_f : (10 == Claim.VARIANT_CHECK_ENV_CLAIM) = false := rfl
  have hv6_f : (10 == Claim.VARIANT_REVEAL_CLAIM) = false := rfl
  have hv7_f : (10 == Claim.VARIANT_CONTAINS_CLAIM) = false := rfl
  have hv8_f : (10 == Claim.VARIANT_CATALOG_CLAIM) = false := rfl
  have hv10_t : (10 == Claim.VARIANT_BINDING_CLAIM) = true := rfl
  simp only [hv3_f, hv4_f, hv5_f, hv6_f, hv7_f, hv8_f, hv10_t, Bool.false_eq_true, ↓reduceIte,
    bind, EStateM.bind, pure, EStateM.pure, hget_sp, hget_bd] at hok_payload
  obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok_payload
  injection hc with hspec_eq ha_eq
  subst ha_eq
  exact .inr ⟨_, _, x_binding, _, cs_vb, ⟨_, haddr_bd, rfl⟩, ev_vb,
    fun cl hcl => hsub_arm cl (by simp [instanceName_plain_some, hcl])⟩

theorem bindingClaimDecodes_of_run {d : Digest} {value : SourceValue F} {heap : Heap F}
    {calls : List (Call F)}
    (ev : ObsFn Core.W verifyClaim [digestValue d] [] value heap calls) :
    BindingClaimDecodes calls d :=
  fun _ _ _ hde hdig V => verify_claim_decode_binding_spec ev hde hdig rfl V
end ClaimDecode

end IxVM_A.Ordinary.BindingAux

set_option autoImplicit false

namespace IxVM_A.Ordinary

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open IxVM.Refinement.TableInhabit (basisEnv basisRoleOrder)
open IxVM.Refinement.StoreInhabit (basisStore basisRows)
open Ix.Kernel Ix.Kernel.Semantics

/-! ### Section 1: Concrete ordinary binding run predicate and group stores -/

/-- The records of `E` at the addresses of `S`, with every blob of `E`. -/
noncomputable def ordinaryRecordsAt (E : Ixon.Env) (S : _root_.Address → Prop) : Ixon.Env :=
  { consts := E.consts.filter fun x _ => @decide (S x) (Classical.propDecidable (S x))
    blobs := E.blobs }

private theorem ordinaryRecordsAt_consts {E : Ixon.Env} {S : _root_.Address → Prop}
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

/-- Group store sequence for `OrdinaryBindingRun`: `basisStore` for groups `0..6`, and the
run store `E₀` for groups `7..80`. -/
def ordinaryGroupStore (E₀ : Ixon.Env) (g : Nat) : Ixon.Env :=
  if g ≤ 6 then basisStore else E₀

/-- Collision-free run store witness for an accepted binding claim. -/
structure OrdinaryCollisionFree (calls : List (Call F)) (E₀ : Ixon.Env) : Prop where
  runStore : LoadedReads.RunStore calls E₀
  hashedStored : LoadedReads.HashedRecordsStored calls E₀
  committed : ∀ p ∈ committedRows, ∀ bytes, Hashed calls bytes →
    _root_.Address.blake3Pure bytes = p.1 → bytes = p.2
  noPadding : ∀ bytes, Hashed calls bytes →
    _root_.Address.blake3Pure bytes ≠ Ix.HostAdmission.Merkle.padding
  noCollision : ¬ View.HashedCollision { env := E₀ } [] calls

/-- Concrete binding-run predicate for `OrdinaryComposed.ordinary_circuitComposed`:
carries the admitted role table `t`, `AllBound t`, `PreludePinned t`, `OrdinaryCollisionFree`,
`ValidateRoleIn` for all groups `0..79`, `OrdinaryGroupClosure` and `OrdinaryGateAt` for all
groups `6..79`, and the basis store congruence at group 6. -/
structure OrdinaryBindingRun (calls : List (Call F)) (bAddr : _root_.Address)
    (t : Ix.Kernel.RoleTable) (E₀ : Ixon.Env) (Rs : Nat → Ixon.Env) : Prop where
  bounded : Bounded calls
  admitted : ∃ tb : ByteArray, Hashed calls tb ∧
    Ix.Kernel.Admission.admitBinding _root_.Address.admissionHash ⟨bAddr, tb⟩ = .ok t ∧
    E₀ = Claim.runEnv ⟨bAddr, tb⟩ (t := t) calls
  allBound : AllBound t
  preludePinned : PreludePinned t
  collisionFree : OrdinaryCollisionFree calls E₀
  validated : ∀ g, g < 80 → ∀ r ∈ RoleVal.groupRoles g, RoleVal.ValidateRoleIn calls bAddr t g r
  basisConsts : ∀ a, (Rs 6).consts.get? a = basisStore.consts.get? a
  basisBlobs : ∀ a, (Rs 6).blobs.get? a = basisStore.blobs.get? a
  closures : ∀ g, 6 ≤ g → g < 80 → ∃ recs, OrdinaryGroupClosure calls bAddr t E₀ g recs
  gates : ∀ g, 6 ≤ g → g < 80 → ∀ B rb,
    ordinaryFamOf calls bAddr t g B = some rb → OrdinaryGateAt calls t E₀ B rb

/-! ### Section 2: Hypothesis 1 (`bindingClaimExport`) and Hypothesis 2 (`groupClosures`) -/

private def emptyView : View := { env := {} }

private theorem emptyView_preimage_false {x : _root_.Address} {held : ByteArray}
    (h : emptyView.Preimage x held) : False := by
  rcases h with ⟨lc, hget, _⟩ | hblob | ⟨rb, hrb, _, _⟩ | ⟨tr, htr, _, _⟩
  · have hnone := TableInhabit.emptyStore_consts x
    rw [show emptyView.env = ({} : Ixon.Env) from rfl, hnone] at hget
    cases hget
  · have hnone := TableInhabit.emptyStore_blobs x
    rw [show emptyView.env = ({} : Ixon.Env) from rfl, hnone] at hblob
    cases hblob
  · cases hrb
  · simp [emptyView] at htr

private theorem emptyView_selfHashed : SelfHashed emptyView := by
  refine ⟨?_, ?_, ?_⟩
  · intro x lc hget
    have hnone := TableInhabit.emptyStore_consts x
    rw [show emptyView.env = ({} : Ixon.Env) from rfl, hnone] at hget
    cases hget
  · intro x b hblob
    have hnone := TableInhabit.emptyStore_blobs x
    rw [show emptyView.env = ({} : Ixon.Env) from rfl, hnone] at hblob
    cases hblob
  · intro rb hrb
    cases hrb

private theorem hashedCollision_of_emptyGenuine {V : View} {extra : List ByteArray}
    {calls : List (Call F)} (h : GenuineCollision emptyView [] calls) :
    V.HashedCollision extra calls := by
  rcases h with ⟨held, bytes, hsrc, hh, hne, hblk⟩ |
    ⟨held, image, hsrc, ⟨blk, cb, ms, hb, hdec, hms, himg⟩, hne, hblk⟩ |
    ⟨bytes, hsrc, hpad⟩
  · rcases hsrc with hp | hm | hh'
    · exact (emptyView_preimage_false hp).elim
    · cases hm
    · exact Or.inl ⟨_root_.Address.blake3Pure held, held, bytes,
        Or.inr (Or.inr ⟨hh', rfl⟩), hh, hne, hblk⟩
  · rcases hsrc with hp | hm | hh'
    · exact (emptyView_preimage_false hp).elim
    · cases hm
    · exact Or.inr (Or.inl ⟨_root_.Address.blake3Pure held, held, image, blk, cb, ms,
        Or.inr (Or.inr ⟨hh', rfl⟩), hb, hdec, hms, himg, hne, hblk⟩)
  · rcases hsrc with hp | hh
    · exact (emptyView_preimage_false hp).elim
    · exact Or.inr (Or.inr ⟨bytes, Or.inr hh, hpad⟩)

private theorem committedRows_mem_footprint {p : _root_.Address × ByteArray}
    (hp : p ∈ committedRows) : p.2 ∈ committedFootprint := by
  obtain ⟨row, hrow, _, hb⟩ := ClosedFacts.committedRows_inv hp
  refine List.mem_append.mpr (Or.inl (List.mem_filterMap.mpr ⟨row.2, ?_, hb⟩))
  refine List.mem_map.mpr ⟨row, ?_, rfl⟩
  rw [Array.toList_append, Array.toList_append]
  exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hrow)))

/-- **Hypothesis 1 of `OrdinaryComposed.ordinary_circuitComposed`**: discharges
`SourceSoundBounded (OrdinaryBindingExport OrdinaryBindingRun)` from
`BindingAux.bindingClaimDecodes_of_run`, `Binding.loadedTableAdmits`,
`BindingAux.loadedTablePinsPrelude`, `OrdinaryBinding.ordinaryRecordGate_source`, and
`OrdinaryBinding.ordinaryGroupClosure_of_binding`. -/
theorem ordinaryBindingClaimExport :
    SourceSoundBounded (OrdinaryBindingExport OrdinaryBindingRun) := by
  intro d value heap calls ev hb
  have hdecode := BindingAux.bindingClaimDecodes_of_run ev
  have hgate := ordinaryRecordGate_source d value heap calls ev hb
  have hfam := limitedFamilies_source d value heap calls ev hb
  intro bytes spec a hde hdig V
  rcases hdecode bytes spec a hde hdig V with hcol | hvb
  · exact Or.inl hcol
  obtain ⟨tb, t, x_a, x_tbl, h, h₁, cs₁, htb, hadm, ev_load, htbl, hall, hval⟩ :=
    BindingAux.validated_of_validateBinding BindingAux.loadedTableAdmits hvb
  have hpin : PreludePinned t :=
    BindingAux.loadedTablePinsPrelude a x_a x_tbl h h₁ cs₁ t ev_load htbl hall
  by_cases hcol : V.HashedCollision (bytes :: committedFootprint) calls
  · exact Or.inl hcol
  rcases hgate a tb t hadm hval emptyView [] emptyView_selfHashed with hgen | ⟨hload, hgates⟩
  · exact Or.inl (hashedCollision_of_emptyGenuine hgen)
  have hnoColl : ∀ b₁ b₂ : ByteArray, Hashed calls b₁ → Hashed calls b₂ →
      _root_.Address.blake3Pure b₁ = _root_.Address.blake3Pure b₂ → b₁ = b₂ := by
    rcases Claim.noColl_or_hashedCollision V (bytes :: committedFootprint) calls with hc | hnc
    · exact absurd hc hcol
    · exact hnc
  let E₀ := Claim.runEnv ⟨a, tb⟩ (t := t) calls
  have hw0 : Claim.WalkedClaim calls t E₀ [] :=
    Claim.walkedClaim_envOfRecs (seeds := []) hnoColl [] hadm (by simp) (by intro r hr; cases hr)
  have hS := LoadedReads.RunStore.of_walkedClaim hload hw0
  have hH := LoadedReads.hashedRecordsStored_of_walkedClaim hw0
  have hC : OrdinaryCollisionFree calls E₀ :=
    { runStore := hS
      hashedStored := hH
      committed := by
        intro p hp bs hh hbl
        by_contra hne
        exact hcol (Or.inl ⟨p.1, p.2, bs,
          Or.inr (Or.inl ⟨List.mem_cons_of_mem _ (committedRows_mem_footprint hp),
            ClosedFacts.committedRows_hashed p hp⟩), hh, hne, hbl⟩)
      noPadding := by
        intro bs hh hbl
        exact hcol (Or.inr (Or.inr ⟨bs, Or.inr hh, hbl⟩))
      noCollision := by
        have htbAddr : _root_.Address.blake3Pure tb = a :=
          ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).authentic
        have hpre : ∀ x held,
            ({ env := E₀ } : View).Preimage x held →
            Hashed calls held ∧ _root_.Address.blake3Pure held = x := by
          rintro x held (⟨lc, hlc, rfl⟩ | hbl | ⟨rb, hrb, rfl, rfl⟩ | ⟨tr, htr, _⟩)
          · exact hS.loaded.1 x lc hlc
          · exact hS.loaded.2 x held hbl
          · dsimp only [E₀, Claim.runEnv] at hrb
            injection hrb with hrb'; subst hrb'
            exact ⟨htb, htbAddr⟩
          · cases htr
        have hpre3 : ∀ x held,
            ({ env := E₀ } : View).Preimage x held ∨
              (held ∈ ([] : List ByteArray) ∧ _root_.Address.blake3Pure held = x) ∨
              (Hashed calls held ∧ _root_.Address.blake3Pure held = x) →
            Hashed calls held ∧ _root_.Address.blake3Pure held = x := by
          rintro x held (hp | ⟨hm, _⟩ | hh)
          · exact hpre x held hp
          · cases hm
          · exact hh
        rintro (⟨x, held, bs, hp, hh, hne, hx⟩ |
          ⟨x, held, img, blk, cb, ms, hp, hb', hex, hms, himg, hne, hx⟩ | ⟨bs, hp, hx⟩)
        · obtain ⟨hh', hx'⟩ := hpre3 x held hp
          exact hne (hnoColl bs held hh hh' (hx.trans hx'.symm))
        · obtain ⟨hh', hx'⟩ := hpre3 x held hp
          exact hcol (Or.inr (Or.inl ⟨x, held, img, blk, cb, ms,
            Or.inr (Or.inr ⟨hh', hx'⟩), hb', hex, hms, himg, hne, hx⟩))
        · rcases hp with hp | hh
          · obtain ⟨hh', _⟩ := hpre _ bs hp
            exact hcol (Or.inr (Or.inr ⟨bs, Or.inr hh', hx⟩))
          · exact hcol (Or.inr (Or.inr ⟨bs, Or.inr hh, hx⟩)) }
  let Rs := ordinaryGroupStore E₀
  have hRs80 : Rs 80 = E₀ := rfl
  refine Or.inr ⟨tb, t, htb, hadm, hall, E₀, Rs, hload,
    fun x lc hx => by rw [hRs80] at hx; exact hx,
    fun x b hx => by rw [hRs80] at hx; exact hx, ?_⟩
  exact
    { bounded := hb
      admitted := ⟨tb, htb, hadm, rfl⟩
      allBound := hall
      preludePinned := hpin
      collisionFree := hC
      validated := hval
      basisConsts := fun _ => rfl
      basisBlobs := fun _ => rfl
      closures := fun g _ _ => ordinaryGroupClosure_of_binding hfam hcol hadm hval
      gates := fun g hg6 hg => (hgates g hg6 hg).2 }

/-- **Hypothesis 2 of `OrdinaryComposed.ordinary_circuitComposed`**: discharges
`OrdinaryClosureChain OrdinaryBindingRun calls` for every `calls`. -/
theorem ordinaryGroupClosures (calls : List (Call F)) :
    OrdinaryClosureChain OrdinaryBindingRun calls :=
  fun _ _ _ _ hrun g hg6 hg => hrun.closures g hg6 hg

/-! ### Section 3: Hypothesis 3 (`basisGroups`) for the six pinned prelude basis groups `0..5` -/

private theorem basisDeclNonAux (kind : Ix.Kernel.BasisKind) :
    Decl.DeclNonAux (.basisDecl kind) :=
  ⟨Decl.basisDeclsA_nonAux kind, Decl.basisDeclsA_nodup kind⟩

/-- `Decl.Uniform.Inv` holds on the pinned basis environment `TableInhabit.basisEnv` in every
set theory `V`, via the six basis installs (`Eq`, `Nat`, `PUnit`, `Empty`, `False`, `Quot`). -/
theorem basisEnv_uniformInv (V : Type u) [Ix.Kernel.SetTheory V] :
    Decl.Uniform.Inv V basisEnv :=
  let h0 : Decl.Uniform.Inv V Ix.Kernel.Env.empty := .empty
  let h1 := h0.step (basisDeclNonAux .eqK) TableInhabit.basisRun_eq
  let h2 := h1.step (basisDeclNonAux .natK) TableInhabit.basisRun_nat
  let h3 := h2.step (basisDeclNonAux .punitK) TableInhabit.basisRun_punit
  let h4 := h3.step (basisDeclNonAux .emptyK) TableInhabit.basisRun_empty
  let h5 := h4.step (basisDeclNonAux .falseK) TableInhabit.basisRun_false
  h5.step (basisDeclNonAux .quotK) TableInhabit.basisRun_quot

/-- Model-free `UniformStoreInv` on the pinned basis environment `TableInhabit.basisEnv`. -/
theorem basisEnv_storeInv : Decl.Uniform.UniformStoreInv basisEnv :=
  let h0 : Decl.Uniform.UniformStoreInv Ix.Kernel.Env.empty := .empty
  let h1 := h0.step (basisDeclNonAux .eqK) TableInhabit.basisRun_eq
  let h2 := h1.step (basisDeclNonAux .natK) TableInhabit.basisRun_nat
  let h3 := h2.step (basisDeclNonAux .punitK) TableInhabit.basisRun_punit
  let h4 := h3.step (basisDeclNonAux .emptyK) TableInhabit.basisRun_empty
  let h5 := h4.step (basisDeclNonAux .falseK) TableInhabit.basisRun_false
  h5.step (basisDeclNonAux .quotK) TableInhabit.basisRun_quot

/-- `UniformEtaExtra` holds on `TableInhabit.basisEnv` via the six basis installs. -/
theorem basisEnv_etaExtra : UniformEtaExtra basisEnv :=
  let h0 := UniformEtaExtra.empty
  let h1 := h0.of_declBasisRun TableInhabit.basisRun_eq
  let h2 := h1.of_declBasisRun TableInhabit.basisRun_nat
  let h3 := h2.of_declBasisRun TableInhabit.basisRun_punit
  let h4 := h3.of_declBasisRun TableInhabit.basisRun_empty
  let h5 := h4.of_declBasisRun TableInhabit.basisRun_false
  h5.of_declBasisRun TableInhabit.basisRun_quot

/-- `Decl.AuxRootSynced` holds on `TableInhabit.basisEnv` via the six basis installs. -/
theorem basisEnv_auxSynced : Decl.AuxRootSynced basisEnv :=
  let h0 := Decl.AuxRootSynced.empty
  let h1 := auxRootSynced_of_declBasisRun h0 TableInhabit.basisRun_eq
  let h2 := auxRootSynced_of_declBasisRun h1 TableInhabit.basisRun_nat
  let h3 := auxRootSynced_of_declBasisRun h2 TableInhabit.basisRun_punit
  let h4 := auxRootSynced_of_declBasisRun h3 TableInhabit.basisRun_empty
  let h5 := auxRootSynced_of_declBasisRun h4 TableInhabit.basisRun_false
  auxRootSynced_of_declBasisRun h5 TableInhabit.basisRun_quot

private theorem basisEnv_names_eq :
    basisEnv.consts.map (·.name) = basisRoleOrder.map Ix.Kernel.Key.role := rfl

/-- `TableInhabit.basisEnv` has zero `.model` auxiliary entries: every constant is role-keyed. -/
theorem basisEnv_clean : Decl.Uniform.Clean basisEnv := by
  intro ci hci
  have hmem : ci.name ∈ basisRoleOrder.map Ix.Kernel.Key.role := by
    rw [← basisEnv_names_eq]
    exact List.mem_map.mpr ⟨ci, hci, rfl⟩
  obtain ⟨r, _, hname⟩ := List.mem_map.mp hmem
  unfold isModelAux
  rw [← hname]

private theorem wf_of_check {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ()) : t.wf = true := by
  unfold Ix.Kernel.RoleTable.wf
  rw [ht]
  rfl

private theorem committedTable_wf : RoleVal.committedDefaultRoleTable.wf = true :=
  wf_of_check RoleVal.committedDefaultRoleTable_check

private theorem basisRoles_prelude : ∀ r ∈ basisRoleOrder, r ∈ IxVM.Consistency.preludeRoles := by
  decide

private theorem basisRoles_rows :
    basisRoleOrder.all (fun r =>
      (RoleVal.committedDefaultRoleTable.addressOf? r).any StoreInhabit.hasKey) = true := by
  decide +kernel

private theorem addressOf_basis {t : Ix.Kernel.RoleTable} (hpre : PreludePinned t)
    {r : Ix.Kernel.Role} (hr : r ∈ basisRoleOrder) :
    t.addressOf? r = RoleVal.committedDefaultRoleTable.addressOf? r := by
  obtain ⟨b₀, t₀, hdef, hadm, hpin⟩ := hpre
  have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
    RoleVal.admitBinding_committedDefault hdef hadm
  rw [hpin r (basisRoles_prelude r hr), ht₀]

private theorem keyOf_basis {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ())
    (hpre : PreludePinned t) {r : Ix.Kernel.Role} (hr : r ∈ basisRoleOrder)
    {x : _root_.Address} :
    keyOf t x = .role r ↔ keyOf RoleVal.committedDefaultRoleTable x = .role r := by
  rw [← LoadedReads.keyOf_eq, ← LoadedReads.keyOf_eq]
  constructor
  · intro h
    have ha := Core.addressOf_of_keyOf (wf_of_check ht) h
    rw [addressOf_basis hpre hr] at ha
    exact Core.keyOf_of_addressOf committedTable_wf ha
  · intro h
    have ha := Core.addressOf_of_keyOf committedTable_wf h
    rw [← addressOf_basis hpre hr] at ha
    exact Core.keyOf_of_addressOf (wf_of_check ht) ha

private theorem basisEnv_find_role {k : Ix.Kernel.Key .anon} {ci : Ix.Kernel.ConstantInfo .anon}
    (h : basisEnv.find? k = some ci) : ∃ r ∈ basisRoleOrder, k = .role r := by
  have hmem : ci ∈ basisEnv.consts := Env.find?_mem h
  have hname : ci.name = k := Env.find?_name h
  have hmap : ci.name ∈ basisRoleOrder.map Ix.Kernel.Key.role := by
    rw [← basisEnv_names_eq]
    exact List.mem_map.mpr ⟨ci, hmem, rfl⟩
  obtain ⟨r, hr, hkr⟩ := List.mem_map.mp hmap
  exact ⟨r, hr, hname.symm.trans hkr.symm⟩

private theorem find_keyOf_basis {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ())
    (hpre : PreludePinned t) (x : _root_.Address) :
    basisEnv.find? (keyOf t x) = basisEnv.find? (keyOf RoleVal.committedDefaultRoleTable x) := by
  cases h1 : basisEnv.find? (keyOf t x) with
  | some ci =>
    obtain ⟨r, hr, hk⟩ := basisEnv_find_role h1
    have hk' := (keyOf_basis ht hpre hr).mp hk
    rw [hk', ← hk]
    exact h1.symm
  | none =>
    cases h2 : basisEnv.find? (keyOf RoleVal.committedDefaultRoleTable x) with
    | none => rfl
    | some ci =>
      obtain ⟨r, hr, hk⟩ := basisEnv_find_role h2
      have hk' := (keyOf_basis ht hpre hr).mpr hk
      rw [hk'] at h1
      rw [hk] at h2
      rw [h1] at h2
      cases h2

private theorem basisEnv_ind_reserved_ord :
    basisEnv.consts.all (fun ci => match ci with
      | .indInfo cv _ => Ix.Kernel.reservedBasisNames.contains cv.name
      | _ => true) = true := by
  decide +kernel

private theorem basisEnv_find_ind_reserved_ord {k : Key .anon} {cv : ConstantVal .anon}
    {caps : IndCaps .anon} (h : basisEnv.find? k = some (.indInfo cv caps)) :
    Ix.Kernel.reservedBasisNames.contains k = true := by
  have hmem := Env.find?_mem h
  have hname : cv.name = k := Env.find?_name h
  have hall := List.all_eq_true.mp basisEnv_ind_reserved_ord _ hmem
  rw [← hname]
  exact hall

/-- `UniformEnvInv` on `TableInhabit.basisEnv` for any well-formed role table `t`. -/
theorem uniformEnvInv_basis {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ()) :
    UniformEnvInv.{u} t basisEnv where
  reg := ⟨fun _ => False,
    fun V _ => Decl.Uniform.InvReg.ofInv_empty (basisEnv_uniformInv V),
    NativeCapsRegComplete.of_no_nativeCaps fun T cv caps hf hres _ => by
      have htr := basisEnv_find_ind_reserved_ord hf
      rw [htr] at hres; exact nomatch hres⟩
  storeInv := basisEnv_storeInv
  clean := basisEnv_clean
  nodup := TableInhabit.basisEnv_nodup
  tableWf := wf_of_check ht
  etaExtra := basisEnv_etaExtra
  auxSynced := basisEnv_auxSynced
  lvClauses := IxVM.Refinement.Typing.lvClauses_basisEnv

/-- `TableShape` at `basisStore` and `basisEnv` for any well-formed role table `t` that
pins the prelude and binds every role. -/
theorem tableShape_basis_at {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ())
    (hpre : PreludePinned t) (hall : AllBound t) :
    TableShape.{u} t (· < 6) basisStore basisEnv where
  needsClosed := fun g hg r hr => by
    have h1 : (groupNeeded g).all (fun r => decide (Ix.SpecDigest.groupOf r < 6)) = true :=
      List.all_eq_true.mp StoreInhabit.groups_closed g (List.mem_range.mpr hg)
    have h2 : decide (Ix.SpecDigest.groupOf r < 6) = true := List.all_eq_true.mp h1 r hr
    exact of_decide_eq_true h2
  bound := fun _ _ r _ => hall r
  prelude := hpre
  literals := fun _ r _ => hall r
  hashed := StoreInhabit.store_hashed
  usedClosed := StoreInhabit.store_usedClosed
  committed := StoreInhabit.store_committed
  zeroFree := StoreInhabit.store_zeroFree
  kept := fun _ _ _ hg hr _ _ => by
    obtain ⟨ci, hfind, hpin⟩ := StoreInhabit.basisEnv_find (StoreInhabit.groupRole_basis hg hr)
    exact ⟨ci, hfind, Or.inl hpin⟩
  reading := {
    nodup := TableInhabit.basisEnv_nodup
    provenance := fun ci hci => by
      rw [TableInhabit.basisEnv_claimed] at hci
      exact Or.inr (Or.inl (TableInhabit.basisEnv_pinned ci hci))
    stored := fun a hr => by
      obtain ⟨_, c, hc, hread⟩ := hr
      have hmem := StoreInhabit.store_record_inv hc
      have hF : (StoreInhabit.isMutsInfo c.info ||
          StoreInhabit.isBasisKey (keyOf RoleVal.committedDefaultRoleTable a)) = true :=
        List.all_eq_true.mp StoreInhabit.keys_pinned (a, c) hmem
      have key : ∃ r ∈ basisRoleOrder, keyOf RoleVal.committedDefaultRoleTable a = .role r := by
        generalize c.info = info at hread hF
        cases info <;> first
          | exact False.elim hread
          | exact StoreInhabit.isBasisKey_role (k := keyOf RoleVal.committedDefaultRoleTable a) hF
      obtain ⟨r, hrole, hkey⟩ := key
      obtain ⟨ci, hfind, hpin⟩ := StoreInhabit.basisEnv_find hrole
      rw [(keyOf_basis ht hpre hrole).mpr hkey]
      exact ⟨ci, hfind, Or.inl hpin⟩ }
  pins := TableInhabit.basisEnv_pins
  preludeKept := fun _ _ _ hg hr _ _ => by
    obtain ⟨ci, hfind, hpin⟩ := StoreInhabit.basisEnv_find (StoreInhabit.groupRole_basis hg hr)
    exact ⟨ci, hfind, Or.inl hpin⟩
  model := fun W _ => by
    rw [TableInhabit.basisEnv_claimed]
    exact TableInhabit.basisEnv_model W

/-- Block wholeness (`OrdinaryFacts.whole`) at `basisStore` and `basisEnv` for any well-formed
role table `t` that pins the prelude. -/
theorem basis_whole_ordinary {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ())
    (hpre : PreludePinned t) :
    ∀ (E : Ixon.Env), StoresAgree basisStore E →
      ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (basisEnv.find? (keyOf t a)).isSome = true → recordOf E a = some c →
        Ix.Cert.ownerOf a c = B → B ≠ a → recordOf E B = some cb → cb.info = .muts ms →
        BlockStored t basisEnv B ms := by
  intro E hagree a B c cb ms hst hrec hown _ hrecB hms
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hst
  have hci' : basisEnv.find? (keyOf RoleVal.committedDefaultRoleTable a) = some ci := by
    rw [← find_keyOf_basis ht hpre]
    exact hci
  obtain ⟨r, hr, hk⟩ := basisEnv_find_role hci'
  have ha : RoleVal.committedDefaultRoleTable.addressOf? r = some a :=
    Core.addressOf_of_keyOf committedTable_wf (by rwa [← LoadedReads.keyOf_eq] at hk)
  have hrows := List.all_eq_true.mp basisRoles_rows r hr
  simp only [ha] at hrows
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (StoreInhabit.isSome_of_hasKey hrows)
  have hmem₀ : (a, c₀) ∈ basisRows := StoreInhabit.store_record_inv hc₀
  have hc : c = c₀ := hagree.1 a c c₀ hrec hc₀
  subst hc
  have hownK := List.all_eq_true.mp StoreInhabit.owners_in _ hmem₀
  have hownK' : StoreInhabit.hasKey B = true := by simpa [hown] using hownK
  obtain ⟨cb₀, hcb₀⟩ := Option.isSome_iff_exists.mp (StoreInhabit.isSome_of_hasKey hownK')
  have hcbEq : cb = cb₀ := hagree.1 B cb cb₀ hrecB hcb₀
  subst hcbEq
  have hnonMutsStored : ∀ {x : _root_.Address} {p : Ixon.Constant},
      recordOf basisStore x = some p → StoreInhabit.isMutsInfo p.info = false →
      (basisEnv.find? (keyOf t x)).isSome = true := by
    intro x p hxp hnm
    have hF := List.all_eq_true.mp StoreInhabit.keys_pinned (x, p) (StoreInhabit.store_record_inv hxp)
    rw [hnm, Bool.false_or] at hF
    obtain ⟨r', hr', hk'⟩ := StoreInhabit.isBasisKey_role hF
    obtain ⟨ci', hfind', -⟩ := StoreInhabit.basisEnv_find hr'
    rw [(keyOf_basis ht hpre hr').mpr hk', hfind']
    rfl
  intro i m hm
  obtain ⟨hmemRec, hctorRec⟩ := StoreInhabit.store_usedClosed.2 B cb ms hcb₀ hms i m hm
  refine ⟨?_, fun ind j hmi hj => ?_⟩
  · have hnm : StoreInhabit.isMutsInfo (memberProjection B i m).info = false := by
      cases m <;> rfl
    exact hnonMutsStored hmemRec hnm
  · exact hnonMutsStored (hctorRec ind hmi j hj) rfl

private theorem recordOf_storeCongr {R R' : Ixon.Env}
    (hc : ∀ a, R.consts.get? a = R'.consts.get? a) : recordOf R = recordOf R' := by
  funext a
  unfold recordOf
  rw [hc a]

private theorem store_subst {R R' : Ixon.Env}
    (hc : ∀ a, R.consts.get? a = R'.consts.get? a)
    (hb : ∀ a, R.blobs.get? a = R'.blobs.get? a)
    (P : (_root_.Address → Option Ixon.Constant) → (_root_.Address → Option ByteArray) → Prop)
    (h : P (recordOf R) (fun x => R.blobs.get? x)) :
    P (recordOf R') (fun x => R'.blobs.get? x) :=
  Eq.subst (motive := fun s => P s (fun x => R'.blobs.get? x)) (recordOf_storeCongr hc)
    (Eq.subst (motive := fun b => P (recordOf R) b)
      (show (fun x => R.blobs.get? x) = (fun x => R'.blobs.get? x) from funext hb) h)

private theorem tableShape_storeCongr {t : Ix.Kernel.RoleTable} {G : Nat → Prop}
    {R R' : Ixon.Env} {env : Ix.Kernel.Env .anon}
    (hc : ∀ a, R.consts.get? a = R'.consts.get? a)
    (hb : ∀ a, R.blobs.get? a = R'.blobs.get? a)
    (h : TableShape.{u} t G R env) : TableShape.{u} t G R' env where
  needsClosed := h.needsClosed
  bound := h.bound
  prelude := h.prelude
  literals := h.literals
  hashed := ⟨fun a lc ha => h.hashed.1 a lc ((hc a).trans ha),
    fun a b ha => h.hashed.2 a b ((hb a).trans ha)⟩
  usedClosed := by
    have hu := h.usedClosed
    unfold UsedClosed at hu ⊢
    rw [recordOf_storeCongr hc] at hu
    exact hu
  committed := fun p hp lc h' => h.committed p hp lc ((hc p.1).trans h')
  zeroFree := ⟨(hc _).symm.trans h.zeroFree.1, (hb _).symm.trans h.zeroFree.2⟩
  kept := fun g r a hg hr hk ha => store_subst hc hb
    (fun s b => ∃ ci, env.find? (Ix.Kernel.Key.role r) = some ci ∧
      (PinnedBasis ci ∨ KeptIn t s b a ci))
    (h.kept g r a hg hr hk ha)
  reading := {
    nodup := h.reading.nodup
    provenance := store_subst hc hb
      (fun s b => ∀ ci ∈ (claimedEnv env).consts,
        (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨ ∃ a, KeptIn t s b a ci)
      h.reading.provenance
    stored := store_subst hc hb
      (fun s b => ∀ a, (∃ ci₀, ReadsIn t s b a ci₀) →
        ∃ ci, env.find? (keyOf t a) = some ci ∧
          (PinnedBasis ci ∨ ∃ ci₀, ReadsIn t s b a ci₀ ∧ StoredAs ci ci₀))
      h.reading.stored }
  pins := h.pins
  preludeKept := fun g r a hg hr hp ha => store_subst hc hb
    (fun s b => ∃ ci, env.find? (Ix.Kernel.Key.role r) = some ci ∧
      (PinnedBasis ci ∨ KeptIn t s b a ci))
    (h.preludeKept g r a hg hr hp ha)
  model := h.model

private theorem storesAgree_storeCongr {R R' E : Ixon.Env}
    (hc : ∀ a, R.consts.get? a = R'.consts.get? a)
    (hb : ∀ a, R.blobs.get? a = R'.blobs.get? a)
    (h : StoresAgree R' E) : StoresAgree R E :=
  ⟨fun x c c' hE hR => h.1 x c c' hE (by rw [← recordOf_storeCongr hc]; exact hR),
   fun x b b' hE hR => h.2 x b b' hE ((hb x).symm.trans hR)⟩

private theorem orElse_ne_true_bd : ∀ {x y : Option Bool}, x ≠ some true → y ≠ some true →
    IxVM.Refinement.Route.orElse x y ≠ some true
  | none, _, _, _ => fun h => nomatch h
  | some true, _, hx, _ => absurd rfl hx
  | some false, _, _, hy => hy

private theorem foldr_orElse_ne_true_bd : ∀ (l : List (Option Bool)),
    (∀ x ∈ l, x ≠ some true) →
    l.foldr IxVM.Refinement.Route.orElse (some false) ≠ some true
  | [], _ => fun h => nomatch h
  | x :: l, h => orElse_ne_true_bd (h x List.mem_cons_self)
      (foldr_orElse_ne_true_bd l fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem hereOf_ne_true_bd {isInd : _root_.Address → Option Bool} {M : List _root_.Address}
    {H : IxVM.Refinement.Route.ScanTree} {m : Bool} {w : Option Bool}
    (hH : ∀ a, H.constAddr? = some a → a ∈ M) (hw : w ≠ some true) :
    IxVM.Refinement.Route.hereOf isInd M H m w ≠ some true := by
  unfold IxVM.Refinement.Route.hereOf
  cases hc : H.constAddr? with
  | none => exact hw
  | some a =>
    show IxVM.Refinement.Route.hereConst isInd a (IxVM.Refinement.Route.memB M a) m ≠ some true
    rw [IxVM.Refinement.Route.memB_pos (hH a hc)]
    exact fun h => nomatch h

private def leafInBd (a : _root_.Address) : IxVM.Refinement.Route.ScanTree → Prop
  | .atom => False
  | .const b => a = b
  | .app f x => leafInBd a f ∨ leafInBd a x
  | .lam t b => leafInBd a t ∨ leafInBd a b
  | .all t b => leafInBd a t ∨ leafInBd a b
  | .letE t v b => leafInBd a t ∨ leafInBd a v ∨ leafInBd a b
  | .proj x => leafInBd a x

private theorem leafInBd_constAddr {a : _root_.Address} :
    ∀ {T : IxVM.Refinement.Route.ScanTree}, T.constAddr? = some a → leafInBd a T
  | .const _, h => (Option.some.inj h).symm
  | .atom, h | .app _ _, h | .lam _ _, h | .all _ _, h | .letE _ _ _, h | .proj _, h => nomatch h

private theorem leafInBd_head {a : _root_.Address} :
    ∀ {T : IxVM.Refinement.Route.ScanTree}, leafInBd a T.head → leafInBd a T
  | .app _ _, h => Or.inl (leafInBd_head h)
  | .atom, h | .const _, h | .lam _ _, h | .all _ _, h | .letE _ _ _, h | .proj _, h => h

private theorem leafInBd_args {a : _root_.Address} :
    ∀ {T A : IxVM.Refinement.Route.ScanTree}, A ∈ T.args → leafInBd a A → leafInBd a T
  | .app _ _, _, hA, ha => by
    rcases List.mem_append.mp hA with h1 | h2
    · exact Or.inl (leafInBd_args h1 ha)
    · rw [List.mem_singleton] at h2; subst h2; exact Or.inr ha
  | .atom, _, hA, _ | .const _, _, hA, _ | .lam _ _, _, hA, _ | .all _ _, _, hA, _
  | .letE _ _ _, _, hA, _ | .proj _, _, hA, _ => nomatch hA

private theorem leafInBd_peel {a : _root_.Address} :
    ∀ {n : Nat} {T Bd : IxVM.Refinement.Route.ScanTree},
      T.peel n = some Bd → leafInBd a Bd → leafInBd a T
  | 0, _, _, h, ha => by cases h; exact ha
  | _ + 1, .all _ _, _, h, ha => Or.inr (leafInBd_peel h ha)
  | _ + 1, .atom, _, h, _ | _ + 1, .const _, _, h, _ | _ + 1, .app _ _, _, h, _
  | _ + 1, .lam _ _, _, h, _ | _ + 1, .letE _ _ _, _, h, _ | _ + 1, .proj _, _, h, _ => nomatch h

private theorem exprTree_leaves_bd {refs M : List _root_.Address} {sharing : List Ixon.Expr}
    {bound : Nat} {e : Ixon.Expr} {T : IxVM.Refinement.Route.ScanTree}
    (h : IxVM.Refinement.Route.ExprTree refs M sharing bound e T) :
    ∀ a, leafInBd a T → a ∈ refs ∨ a ∈ M := by
  induction h with
  | var | sort | str | nat => intro _ ha; exact False.elim ha
  | ref hr => intro a ha; subst ha; exact Or.inl (List.mem_of_getElem? hr)
  | recur hr => intro a ha; subst ha; exact Or.inr (List.mem_of_getElem? hr)
  | prj _ ih => exact ih
  | app _ _ ih1 ih2 => intro a ha; rcases ha with h1 | h2; exact ih1 a h1; exact ih2 a h2
  | lam _ _ ih1 ih2 => intro a ha; rcases ha with h1 | h2; exact ih1 a h1; exact ih2 a h2
  | all _ _ ih1 ih2 => intro a ha; rcases ha with h1 | h2; exact ih1 a h1; exact ih2 a h2
  | letE _ _ _ ih1 ih2 ih3 =>
    intro a ha; rcases ha with h1 | h2 | h3
    · exact ih1 a h1
    · exact ih2 a h2
    · exact ih3 a h3
  | share _ _ _ ih => exact ih

private theorem nestedN_ne_true_bd {isInd : _root_.Address → Option Bool} {M : List _root_.Address} :
    ∀ (n : Nat) (T : IxVM.Refinement.Route.ScanTree),
      (∀ a, leafInBd a T → a ∈ M) →
      IxVM.Refinement.Route.nestedN isInd M n T ≠ some true
  | 0, _, _ => fun h => nomatch h
  | _ + 1, .atom, _ => fun h => nomatch h
  | _ + 1, .const _, _ => fun h => nomatch h
  | n + 1, .lam t b, hT =>
    orElse_ne_true_bd (nestedN_ne_true_bd n t fun a ha => hT a (Or.inl ha))
      (nestedN_ne_true_bd n b fun a ha => hT a (Or.inr ha))
  | n + 1, .all t b, hT =>
    orElse_ne_true_bd (nestedN_ne_true_bd n t fun a ha => hT a (Or.inl ha))
      (nestedN_ne_true_bd n b fun a ha => hT a (Or.inr ha))
  | n + 1, .letE t v b, hT =>
    orElse_ne_true_bd (nestedN_ne_true_bd n t fun a ha => hT a (Or.inl ha))
      (orElse_ne_true_bd (nestedN_ne_true_bd n v fun a ha => hT a (Or.inr (Or.inl ha)))
        (nestedN_ne_true_bd n b fun a ha => hT a (Or.inr (Or.inr ha))))
  | n + 1, .proj x, hT => nestedN_ne_true_bd n x hT
  | n + 1, .app f x, hT =>
    orElse_ne_true_bd
      (hereOf_ne_true_bd
        (fun a hc => hT a (leafInBd_head (leafInBd_constAddr hc)))
        (nestedN_ne_true_bd n _ fun a ha => hT a (leafInBd_head ha)))
      (foldr_orElse_ne_true_bd _ fun y hy => by
        obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hy
        exact nestedN_ne_true_bd n A fun a ha => hT a (leafInBd_args hA ha))

private theorem exprTree?_spec_bd {refs M : List _root_.Address} {sharing : List Ixon.Expr}
    {e : Ixon.Expr} {T : IxVM.Refinement.Route.ScanTree}
    (h : IxVM.Refinement.Route.exprTree? refs M sharing e = some T) :
    IxVM.Refinement.Route.ExprTree refs M sharing 4294967295 e T := by
  by_cases hex : ∃ T, IxVM.Refinement.Route.ExprTree refs M sharing 4294967295 e T
  · unfold IxVM.Refinement.Route.exprTree? at h
    rw [dite_eq_left hex] at h
    exact (Option.some.inj h) ▸ Classical.choose_spec hex
  · unfold IxVM.Refinement.Route.exprTree? at h
    rw [dite_eq_right hex] at h
    cases h

private theorem ctorAnswer_ne_true_bd {isInd : _root_.Address → Option Bool}
    {M : List _root_.Address} {sharing : List Ixon.Expr} {ct : Ixon.Constructor} :
    IxVM.Refinement.Route.ctorAnswer isInd M [] sharing ct ≠ some true := by
  unfold IxVM.Refinement.Route.ctorAnswer
  split
  · exact fun h => nomatch h
  · next T hT =>
    have hleaf : ∀ a, leafInBd a T → a ∈ M := by
      intro a ha
      rcases exprTree_leaves_bd (exprTree?_spec_bd hT) a ha with hnil | hm
      · cases hnil
      · exact hm
    split
    · exact fun h => nomatch h
    · next Bd hp =>
      unfold IxVM.Refinement.Route.ctorBody
      split
      · exact nestedN_ne_true_bd _ Bd fun a ha => hleaf a (leafInBd_peel hp ha)
      · exact fun h => nomatch h

private def basisBlockClosedBd (c : Ixon.Constant) : Bool :=
  match c.info with
  | .muts ms =>
    decide (c.refs.toList = [] ∧ (ms.toList.filter Core.Specs.Callees.isIndc).length ≤ 1)
  | _ => true

set_option maxRecDepth 100000 in
private theorem basisRows_blocksClosed_bd :
    basisRows.all (fun e => basisBlockClosedBd e.2) = true := by
  decide +kernel

private theorem blockRoute_basisStore_ne_true_bd (B : _root_.Address) :
    IxVM.Refinement.Route.blockRoute basisStore B ≠ some true := by
  unfold IxVM.Refinement.Route.blockRoute
  cases hB : recordOf basisStore B with
  | none => exact fun h => nomatch h
  | some cb =>
    show IxVM.Refinement.Route.recordRoute basisStore B cb ≠ some true
    have hok : basisBlockClosedBd cb = true :=
      List.all_eq_true.mp basisRows_blocksClosed_bd (B, cb) (StoreInhabit.store_record_inv hB)
    cases hi : cb.info with
    | muts ms =>
      have hok' : decide (cb.refs.toList = [] ∧
          (ms.toList.filter Core.Specs.Callees.isIndc).length ≤ 1) = true := by
        unfold basisBlockClosedBd at hok
        rw [hi] at hok
        exact hok
      obtain ⟨hrefs, hone⟩ := of_decide_eq_true hok'
      simp only [IxVM.Refinement.Route.recordRoute, hi, IxVM.Refinement.Route.mutsRoute]
      cases hlen : (ms.toList.filter Core.Specs.Callees.isIndc).length with
      | zero => simp
      | succ k =>
        cases k with
        | zero =>
          simp only [IxVM.Refinement.Route.oneRoute]
          split
          · rw [hrefs]
            exact foldr_orElse_ne_true_bd _ fun y hy => by
              obtain ⟨ct, -, rfl⟩ := List.mem_map.mp hy
              exact ctorAnswer_ne_true_bd
          · exact fun h => nomatch h
        | succ _ => omega
    | defn _ | axio _ | quot _ | recr _ | dPrj _ | iPrj _ | cPrj _ | rPrj _ =>
      simp [IxVM.Refinement.Route.recordRoute, hi]

private theorem blockRoute_storeCongr_bd {R R' : Ixon.Env}
    (hc : ∀ a, R.consts.get? a = R'.consts.get? a) (B : _root_.Address) :
    IxVM.Refinement.Route.blockRoute R' B = IxVM.Refinement.Route.blockRoute R B := by
  have hrec : recordOf R' = recordOf R := (recordOf_storeCongr hc).symm
  have hisInd : IxVM.Refinement.Route.isIndAt R' = IxVM.Refinement.Route.isIndAt R := by
    funext x
    unfold IxVM.Refinement.Route.isIndAt
    rw [hrec]
  unfold IxVM.Refinement.Route.blockRoute IxVM.Refinement.Route.recordRoute
    IxVM.Refinement.Route.mutsRoute IxVM.Refinement.Route.oneRoute
  rw [hrec, hisInd]

private theorem storeLevelsParams_storeCongr_bd {t : Ix.Kernel.RoleTable} {R R' : Ixon.Env}
    (hc : ∀ a, R.consts.get? a = R'.consts.get? a)
    (h : IxVM.Refinement.Binding.StoreLevelsParams t R) :
    IxVM.Refinement.Binding.StoreLevelsParams t R' := by
  intro E hE
  have hrec : recordOf R = recordOf R' := recordOf_storeCongr hc
  have hheld : IxVM.Refinement.Binding.FamilyFlat.Held R' =
      IxVM.Refinement.Binding.FamilyFlat.Held R := by
    funext x
    unfold IxVM.Refinement.Binding.FamilyFlat.Held
    rw [hrec]
  rw [hheld]
  exact h E (fun y c hy => hE y c (hrec ▸ hy))

private theorem opsAdmitted_basisEnv :
    ∀ r ∈ IxVM.Refinement.RoleOps.opRoles,
      (basisEnv.find? (.role r)).isSome = true → Ix.SpecDigest.groupOf r < 6 := by
  intro r hr hs
  have hnone : ∀ r' ∈ IxVM.Refinement.RoleOps.opRoles, (basisEnv.find? (.role r')).isSome = false := by
    decide +kernel
  rw [hnone r hr] at hs
  cases hs

private theorem storedOrdinaryFamilies_basis_at (t : Ix.Kernel.RoleTable) {R : Ixon.Env}
    (hc : ∀ a, basisStore.consts.get? a = R.consts.get? a) :
    StoredOrdinaryFamilies t R basisEnv (fun _ => none) where
  selected := fun B _ _ hr _ => by
    rw [blockRoute_storeCongr_bd hc B] at hr
    exact absurd hr (blockRoute_basisStore_ne_true_bd B)
  family := fun _ _ h => nomatch h
  blockStored := fun _ _ _ h => nomatch h
  recStored := fun _ _ _ h => nomatch h
  flat := fun _ _ h => nomatch h
  form := fun _ _ h => nomatch h
  recs := fun _ _ _ _ h => nomatch h

/-- `UniformPrefixFacts` at `basisStore` and `basisEnv` for any well-formed role table `t` that
pins the prelude and binds every role. -/
theorem uniformPrefixFacts_basis_at {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ())
    (hpre : PreludePinned t) (hall : AllBound t) :
    UniformPrefixFacts.{u} t (· < 6) basisStore basisEnv := by
  intro E hE lim hlim
  have hp := IxVM.Refinement.Binding.prefixInv_basis_at.{u} ht hpre hall hE hlim
  exact {
    envInv := uniformEnvInv_basis ht
    unresolved := hp.unresolved
    companions := {
      natLit := hp.companions.natLit
      strLit := hp.companions.strLit
      natOps := hp.companions.natOps
      natAdd := hp.companions.natAdd
      eqStored := hp.companions.eqStored
      primEqn := hp.companions.primEqn
      quotBasis := hp.companions.quotBasis
      recMajorRecord := hp.companions.recMajorRecord
      recRulesNodupAndProj := hp.companions.recRulesNodupAndProj }
    loads := hp.loads }

private theorem allStored_basis_at {t : Ix.Kernel.RoleTable} {R : Ixon.Env}
    (ht : t.check = .ok ()) (hpre : PreludePinned t)
    (hc : ∀ a, basisStore.consts.get? a = R.consts.get? a) :
    ∀ a c, recordOf R a = some c → (∀ ms, c.info ≠ .muts ms) → StoredAt t basisEnv a := by
  intro a c ha hnm
  have haB : recordOf basisStore a = some c := by
    rw [recordOf_storeCongr hc]
    exact ha
  have hF := List.all_eq_true.mp StoreInhabit.keys_pinned (a, c) (StoreInhabit.store_record_inv haB)
  have hnotMuts : StoreInhabit.isMutsInfo c.info = false := by
    cases hi : c.info with
    | muts ms => exact absurd hi (hnm ms)
    | _ => rfl
  rw [hnotMuts, Bool.false_or] at hF
  obtain ⟨r, hr, hk⟩ := StoreInhabit.isBasisKey_role hF
  obtain ⟨ci, hfind, -⟩ := StoreInhabit.basisEnv_find hr
  have hkT : keyOf t a = .role r := (keyOf_basis ht hpre hr).mpr hk
  exact ⟨ci, Env.find?_mem hfind, (Env.find?_name hfind).trans hkT.symm⟩

/-- `OrdinaryFacts` at `basisStore` and `basisEnv` for any well-formed role table `t` that
pins the prelude. -/
theorem ordinaryFacts_basis_at {t : Ix.Kernel.RoleTable} (ht : t.check = .ok ())
    (hpre : PreludePinned t) :
    OrdinaryFacts.{u} t (· < 6) basisStore basisEnv where
  envInv := uniformEnvInv_basis ht
  whole := basis_whole_ordinary ht hpre
  opsAdmitted := opsAdmitted_basisEnv
  levelsParams := OrdinaryLevelsParams.of_storeLevelsParams
    (IxVM.Refinement.Binding.storeLevelsParams_basis t)
  storedFams := ⟨fun _ => none, storedOrdinaryFamilies_basis_at t (fun _ => rfl)⟩
  allStored := allStored_basis_at ht hpre (fun _ => rfl)

/-- `OrdinaryBnd` below group 6 at any store congruent to `basisStore`, for any well-formed
role table `t` that pins the prelude and binds every role. -/
theorem ordinaryBnd_basis_at {t : Ix.Kernel.RoleTable} {R : Ixon.Env}
    (ht : t.check = .ok ()) (hpre : PreludePinned t) (hall : AllBound t)
    (hc : ∀ a, basisStore.consts.get? a = R.consts.get? a)
    (hb : ∀ a, basisStore.blobs.get? a = R.blobs.get? a) :
    OrdinaryBnd.{u} t (· < 6) R basisEnv where
  shape := tableShape_storeCongr hc hb (tableShape_basis_at ht hpre hall)
  facts := {
    envInv := uniformEnvInv_basis ht
    whole := fun E hagree => basis_whole_ordinary ht hpre E (storesAgree_storeCongr hc hb hagree)
    opsAdmitted := opsAdmitted_basisEnv
    levelsParams := OrdinaryLevelsParams.of_storeCongr hc
      (OrdinaryLevelsParams.of_storeLevelsParams
        (IxVM.Refinement.Binding.storeLevelsParams_basis t))
    storedFams := ⟨fun _ => none, storedOrdinaryFamilies_basis_at t hc⟩
    allStored := allStored_basis_at ht hpre hc }

/-- **Hypothesis 3 of `OrdinaryComposed.ordinary_circuitComposed`**: discharges
`OrdinaryBasisBase.{u} OrdinaryBindingRun calls` for every `calls`. -/
theorem ordinaryBasisGroups (calls : List (Call F)) :
    OrdinaryBasisBase.{u} OrdinaryBindingRun calls := by
  intro bAddr t E₀ Rs hrun hall
  obtain ⟨tb, _, hadm, _⟩ := hrun.admitted
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  exact ⟨basisEnv, ordinaryBnd_basis_at ht hrun.preludePinned hall
    (fun a => (hrun.basisConsts a).symm) (fun a => (hrun.basisBlobs a).symm)⟩

/-- `OrdinaryComposed.ordinary_circuitComposed` with hypotheses 1, 2, and 3 discharged
unconditionally over `OrdinaryBindingRun`; only `groupSteps` and `typingSteps` remain. -/
theorem ordinary_circuitComposed_discharged123
    (groupSteps : ∀ calls, OrdinaryGroupStep.{u} OrdinaryBindingRun calls)
    (typingSteps : ∀ calls, OrdinaryTypingSteps.{u} calls) :
    CircuitComposed.{u} :=
  ordinary_circuitComposed
    ordinaryBindingClaimExport
    ordinaryBasisGroups
    ordinaryGroupClosures
    groupSteps
    typingSteps

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.ordinaryBindingClaimExport [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryGroupClosures [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.basisEnv_uniformInv [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.basisEnv_etaExtra [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.basisEnv_auxSynced [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.basisEnv_clean [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformEnvInv_basis [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tableShape_basis_at [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.basis_whole_ordinary [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.uniformPrefixFacts_basis_at [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryFacts_basis_at [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryBnd_basis_at [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryBasisGroups [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinary_circuitComposed_discharged123 [propext, Classical.choice, Quot.sound]
