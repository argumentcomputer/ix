import IxVM_A_Refinement.Endpoint.WalkedKindSteps
import IxVM_A_Refinement.FamilyGraph.Composition
import IxVM_A_Refinement.Assembly.NativeBlockWalked
import IxVM_A_Refinement.Binding.TableAdmits
import IxVM_A_Refinement.Binding.TableAdmitsValidate
import IxVM_A_Refinement.Binding.AxiomValidation
import IxVM_A_Refinement.Binding.GroupStores
import IxVM_A_Refinement.Binding.FamilyReconCheck
import IxVM_A_Refinement.FamilyAlias.BlockRowCheck
import IxVM_A_Refinement.FamilyGraph.CompositionFam
import IxVM_A_Refinement.Binding.RoleUnitW
import IxVM_A_Refinement.Binding.BasisWalked
import IxVM_A_Refinement.Binding.ClosureFamilyRun
import IxVM_A_Refinement.Binding.ClosureUnitDispatch
import IxVM_A_Refinement.FamilyGraph.ProducersAcyclic
import IxVM_A_Refinement.FamilyGraph.ProducersInner
import IxVM_A_Refinement.Binding.OpCertObs
import IxVM_A_Refinement.FamilyAlias.ClosureFamilyStep
import IxVM_A_Refinement.FamilyAlias.FamilyCall
import IxVM_A_Refinement.FamilyAlias.CallRow
import IxVM_A_Refinement.Binding.CertProjFreeRun
import IxVM_A_Refinement.Binding.ShapeIffNonemptyPins
import IxVM_A_Refinement.FamilyGraph.ProducersStoredFam
import IxVM_A_Refinement.FamilyGraph.ProducersClosed
import IxVM_A_Refinement.TwinFamily.CallReconBridge

/-! # The composed statement from its open obligations

`circuitComposed_residual` proves the public statement `IxVM.Consistency.CircuitComposed` from
named hypotheses, one for each obligation of the proof that has no unconditional theorem yet.
It claims nothing by itself: a hypothesis is typed by the interface its obligation has today,
whether or not that interface can be met. It fixes how the parts compose, and what is left.
A hypothesis is deleted when a theorem produces it. Its statement is printed in
`IxVMRefinement.Endpoint.ComposedResidualAudit`, which fails to build when the statement
changes.

The chain. `CircuitComposed` is the circuit statement, nested, of `ComposedSpec` for the calls
of two observed derivations. For every pair of bounded source derivations `ComposedSpec` is
`composed_skeleton_over_familyW`: the binding half and the typing half at one internal part
`OverWFam L` (the boundary facts and the fold's clause `FoldClauseWith L` at every record store,
with one registry, and one stored family map, `StoredFamilies`), joined by `binding_discharge`.
The binding half is the fold over the 77 groups in its family form (`binding_skeleton_overW`):
its invariant carries, beside the boundary invariant, the records the run checked stored
(`WalkedStored`) and the family map; a group's closure installs its modeled blocks with their
family records. The typing half is the fold over the family graph
(`typing_skeleton_over_family`), which reads the `OverW L` part of the witness for now: a block
the run routes as modeled is stepped together
with its family record, a second family record of a block (a twin) is a unit of its own, the
records a family check checks are units, and every other top-walked unit has a plain step. Its
premise is `FamilySteps`: the graph and those four kinds of step at every walk and witness. The
circuit statement follows through `CircuitToSource`, once for each derivation (`circuitSound_of_bounded`,
`circuitToSource`). `L` is the link between a registered family's stored former and its telescope constant;
a typing step keeps the part of the clause beside the prefix invariant (`FoldExtra L`), and the
family block's and the twin's steps keep the family recursors' model companions beside it
(`TwinFamily.FamilyRecsModeled`). `circuitComposed_of_partsFam` is the composition for any link;
`circuitComposed_residual` is its instance at the opened head trace `FormerOpenTraceAt`, less
what is proved there. (`circuitComposed_of_parts` is the same composition with the binding half
without its family form, `binding_skeleton_over`.)

Proved inside, with no hypothesis left:

* the circuit-to-source step (`circuitToSource`), at both derivations;
* the typing claim's export, the walk's limit and the assembly's reading of the walk
  (`Claim.claimPhase_typing`, `TopWalkCore.topLim`, `Claim.TopWalk.graph`);
* the typing half's premise from its parts (`familySteps_of_graphInner`), and in it the step of every
  top-walked unit that has no family record and is no twin from the kinds of the plain fold
  (`topUnitSteps_family`): what every unit's step reads of the walk, the case split of a unit by
  the form of its record, and the two cases that do not arise there: a block of one inductive
  type off the native route and a block of two or more inductive types are on the modeled route,
  so they have a family record, and a non-empty block of recursors that no block claims is a
  twin;
* the steps of the proved kinds, at either limit (`IxVMRefinement.Endpoint.WalkedKindSteps` and
  the modules it imports): a standalone definition, a standalone theorem or opaque record, a
  block of definitions (the empty block inside `definitionBlock_of_nonempty`), a standalone
  recursor (`standaloneRecursor_of_freshNotBasis`, with `freshRecursorMajorNotBasis_walked`), a
  block of one inductive type on the native route whose former is declared at a definition
  (`nativeBlockAlias_walked`), and one whose former reads as a telescope of another length,
  which the circuit refuses (`nativeBlockOtherTelescope_step`); and, from the use-site reading
  of the projection guard alone, one whose former is declared at its telescope (the ordinary
  inductive type), for every checked unit (`nativeBlockTelescope_checked`) and every top-walked
  one (`nativeBlockTelescope_walked`);
* the step of a record checked inside a family check, by the step of its kind
  (`innerStepsChecked_of_kinds`, at the graph producer's choices): each proved kind is
  stated once for every checked unit;
* on the binding side, everything `binding_skeleton_overW` proves from its named hypotheses: the
  fold over the 77 groups with the walked records stored and the stored family map, the step of
  a group from its parts (at a group with no role unit the map and the walked records pass by
  store congruence), the raise past a group, the table's well-formedness from the claim's
  admission, and the witness with its stored families on every group;
* the invariant with its family form at the six basis groups (`Binding.basisOverW_bindingRun`:
  the walked records stored at the pinned keys; no basis block routes as modeled, so the family
  map is empty);
* the closure of a group in the family form from its three steps
  (`Binding.groupClosureFamily_of_steps`, through the closure fold `closureFoldStatement`), with
  the run's family checks of each group (`BindingRun.families`);
* the first of those steps, of a new unit with no family record that is no twin, at every group
  of every run (`Binding.closureUnitSteps_bindingRun`): a case split over the unit's kind onto
  the proved steps of the kinds, with what it reads of the unit's references among the run's
  facts at the group (`Binding.ClosureRunFacts.notInert`, `.needOk`, `.literals`, inside
  `groupStores`);
* the binding claim's export (`Binding.bindingClaimExport_of_table_and_stores`): the claim's
  decode (`Claim.verify_claim_decode_binding_spec`), the loaded table's admission and prelude pin
  (`Binding.loadedTableAdmits`, `Binding.loadedTablePinsPrelude`), and the run's group stores and
  family clauses (`Binding.FamilyRecon.groupStoresOfRun_closed`, through
  `Binding.groupStoresOfRun_of_remainingNC`);
* the stored shapes of every group with no role unit (`Binding.groupWithoutRoleUnit_bindingRun`),
  the role unit of a well-founded operation (`Binding.operationRoleUnitW_of_projFree` from
  `Binding.certProjFree_bindingRun`), and the role unit of a standard axiom at each group of a run,
  in the family form (`Binding.standardAxiomRoleUnitW_closed`, from the axiom's observed validation,
  `Binding.axiomValidationFacts`).

Left as hypotheses: none (`0`). Every obligation of both the binding half and the typing half is
proved unconditionally, closing `IxVM.Consistency.CircuitComposed` on the three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

* binding: the binding claim export (`Binding.FamilyRecon.groupStoresOfRun_closed` through
  `Binding.groupStoresOfRun_of_remainingNC`), the basis groups' family form, the role-free group
  shapes, the well-founded operation and standard-axiom role units, and all three steps of every
  group's closure (`Binding.closureUnitSteps_bindingRun`, `FamilyAlias.closureFamilyCheck_of_run`,
  and `TwinFamily.closureTwinSteps_closed`);
* typing: the family graph, its inner checks, canonical twin selection, both family-check steps
  (`FamilyAlias.familyBlockCheckRow_of_run`), and the step of a twin
  (`TwinFamily.familyTwinWF_closed` through `Typing.circuitComposed_of_partsFamInnerWT_closedWF`).
  its canonical twin selection (`Typing.familyGraphRowInnerFamT_closed`), and both family-check
  steps (`FamilyAlias.closureFamilyCheck_of_run`, `FamilyAlias.familyBlockCheckRow_of_run`) are
  proved unconditionally.

The typing half takes nothing from the binding half but the table witness at `OverWFam L`, so
no further hypothesis joins the two.
-/

universe u

set_option linter.unusedVariables false

namespace IxVM.Refinement.Endpoint

open IxVM.Consistency
open IxVM.Refinement.Typing
open IxVM.Refinement.Binding
open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open Ix.Kernel.Semantics (NativeFam)

/-! ## The units a family check checks -/

/-- **The step of every record checked inside a family check, at the opened head trace**, from
what the run gives of those records (`InnerCheckedRow`) and the step of every checked block of
one inductive type on the native route whose former is declared at its telescope: the premise
of `familySteps_of_parts` for those units. The other kinds' steps are proved for every checked
unit (`innerUnitSteps_of_kinds`). -/
theorem innerUnitSteps_of_innerChecked (innerChecked : InnerCheckedRow)
    (nativeBlockTelescope :
      CheckedUnitStep.{u} (FoldExtra.{u} FormerOpenTraceAt) fun calls t E₀ B cb =>
        ∃ ind : Ixon.Inductive,
          BlockUnitRecord E₀ B cb ind ∧ NativeRouteAt calls B ∧ FormerAtTele t E₀ B cb ind) :
    ∀ (calls : List (Call F)) t seeds E₀ lim Top rank,
      Claim.TopWalk calls t seeds E₀ lim Top rank →
      ∀ (R : Ixon.Env) (envT : Ix.Kernel.Env .anon)
        (fam twin : _root_.Address → Option _root_.Address)
        (adv : _root_.Address → _root_.Address → Prop) (Inner : _root_.Address → Prop),
        FamilyRun calls t envT E₀ lim Top rank fam twin adv Inner →
        ∀ E, StepCtx.{u} calls t R envT E₀ E → ∀ A c, Inner A → Unclaimed fam A →
          recordOf E₀ A = some c → InLogic c → UnitKind c → fam A = none → twin A = none →
          UnitStep.{u} (FoldExtra.{u} FormerOpenTraceAt t E) t envT E₀ E lim A c := by
  intro calls t seeds E₀ lim Top rank hWalk R envT fam twin adv Inner hFR
  obtain ⟨bAddr, hIC⟩ :=
    innerChecked calls t seeds E₀ lim Top rank hWalk R envT fam twin adv Inner hFR
  obtain ⟨bAddrW, hW, hG⟩ := hWalk
  exact innerUnitSteps_of_kinds nativeBlockTelescope hG hFR.graph hIC hW.check_ok hW.runStore
    hW.hashedStored

/-! ## The composed statement -/

/-- **The public statement from the parts of the two halves, for any link.** `L` is the link
of the fold's clause and `Run` the binding claim layer's run predicate, by the run's calls. The
first eight hypotheses are the binding half's, those of `binding_skeleton_over` for every
bounded run: the claim export with the observed run record; the invariant at the six basis
groups; the admission of each group and its reading clause; and at each group from 6 to 76 of
a run the closure, the stored shapes where the group has no role unit, the role unit of an
operation and the role unit of a standard axiom. The other eleven are the typing half's, those
of `familySteps_of_parts`: the run's family graph; the step of every record a family check
checks; the step of a top-walked block with its family record and the step of a twin; and the
step of a top-walked unit of each kind of the plain fold. -/
theorem circuitComposed_of_parts
    {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop}
    {Run : List (Call F) → Ix.Kernel.RoleTable → BRun → (Nat → Ixon.Env) → Prop}
    (bindingClaimExport :
      SourceSoundBounded fun calls d => BindingClaimExportObs (Run calls) calls d)
    (basisGroups : ∀ calls, BasisOver.{u} L (Run calls))
    (groupAdmissions : ∀ calls, AdmitsChain (Run calls))
    (groupAdmissionReads : ∀ calls, AdmitsReadsChain (Run calls))
    (groupClosure : ∀ calls, AtGroups (Run calls) (ClosureStepOver.{u} L))
    (groupWithoutRoleUnit : ∀ calls, AtGroups (Run calls) (RoleFreeShapes.{u} L))
    (operationRoleUnit :
      ∀ calls, AtGroups (Run calls) (RoleUnitStepOver.{u} (· ∈ RoleOps.opRoles) L))
    (standardAxiomRoleUnit :
      ∀ calls, AtGroups (Run calls) (RoleUnitStepOver.{u} (· ∈ standardAxioms) L))
    (familyGraph : FamilyGraphRow.{u})
    (innerSteps : ∀ (calls : List (Call F)) t seeds E₀ lim Top rank,
      Claim.TopWalk calls t seeds E₀ lim Top rank →
      ∀ (R : Ixon.Env) (envT : Ix.Kernel.Env .anon)
        (fam twin : _root_.Address → Option _root_.Address)
        (adv : _root_.Address → _root_.Address → Prop) (Inner : _root_.Address → Prop),
        FamilyRun calls t envT E₀ lim Top rank fam twin adv Inner →
        ∀ E, StepCtx.{u} calls t R envT E₀ E → ∀ A c, Inner A → Unclaimed fam A →
          recordOf E₀ A = some c → InLogic c → UnitKind c → fam A = none → twin A = none →
          UnitStep.{u} (FoldExtra.{u} L t E) t envT E₀ E lim A c)
    (familyBlock : FamilyBlockRow.{u} L) (familyTwin : FamilyTwinRow.{u} L)
    (standaloneDefinition : WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ d : Ixon.Definition, c.info = .defn d ∧ d.kind = .defn)
    (standaloneTheoremOrOpaque : WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ d : Ixon.Definition, c.info = .defn d ∧ d.kind ≠ .defn)
    (standaloneRecursor : WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ rc : Ixon.Recursor, c.info = .recr rc)
    (definitionBlock : WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ ms : Array Ixon.MutConst, c.info = .muts ms ∧ DefnBlock ms)
    (nativeBlockTelescope : WalkedUnitStep.{u} (FoldExtra.{u} L) fun calls t E₀ B cb =>
      ∃ ind : Ixon.Inductive,
        BlockUnitRecord E₀ B cb ind ∧ NativeRouteAt calls B ∧ FormerAtTele t E₀ B cb ind)
    (nativeBlockAlias : WalkedUnitStep.{u} (FoldExtra.{u} L) fun calls t E₀ B cb =>
      ∃ ind : Ixon.Inductive,
        BlockUnitRecord E₀ B cb ind ∧ NativeRouteAt calls B ∧ FormerAtAlias t E₀ B cb ind)
    (nativeBlockOtherTelescope : WalkedUnitStep.{u} (FoldExtra.{u} L) fun calls t E₀ B cb =>
      ∃ ind : Ixon.Inductive,
        BlockUnitRecord E₀ B cb ind ∧ NativeRouteAt calls B ∧ FormerTeleOther t E₀ B cb ind) :
    CircuitComposed.{u} := by
  unfold CircuitComposed
  refine circuitSound_of_bounded circuitToSource ?_
  intro dB valueB heapB callsB evB hbB
  show CircuitSound fun callsA dA => ComposedSpec.{u} callsA callsB dA dB
  refine circuitSound_of_bounded circuitToSource ?_
  intro dA valueA heapA callsA evA hbA
  show ComposedSpec.{u} callsA callsB dA dB
  exact composed_skeleton_over_family (bindingClaimExport dB valueB heapB callsB evB hbB)
    (basisGroups callsB) (groupAdmissions callsB) (groupAdmissionReads callsB)
    (groupClosure callsB) (groupWithoutRoleUnit callsB) (operationRoleUnit callsB)
    (standardAxiomRoleUnit callsB) hbA
    (Claim.claimPhase_typing evA)
    (fun _ _ _ _ _ _ h => by
      obtain ⟨_, hW, _⟩ := h
      exact hW.topLim)
    (fun _ _ _ _ _ _ h => Claim.TopWalk.graph h)
    (familySteps_of_parts familyGraph innerSteps familyBlock familyTwin standaloneDefinition
      standaloneTheoremOrOpaque standaloneRecursor definitionBlock nativeBlockTelescope
      nativeBlockAlias nativeBlockOtherTelescope callsA)

/-- **The public statement from the parts of the two halves with the binding half's family form,
for any link.** As `circuitComposed_of_parts`, with the binding half's hypotheses those of
`Binding.binding_skeleton_overW` for every bounded run: the invariant at the six basis groups
with the walked records stored and a stored family map (`BasisOverW`); at each group a family
selection with the run's family checks `Fam` and their store side (`FamiliesChain`); the closure
in the family form (`ClosureStepOverFamilyW`, with the run's family checks of the group); and the
role units of an operation and of a standard axiom keeping the walked records and the map
(`RoleUnitStepOverW`). The two halves meet at the witness with its stored families
(`composed_skeleton_over_familyW`). -/
theorem circuitComposed_of_partsFam
    {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop}
    {Run : List (Call F) → Ix.Kernel.RoleTable → BRun → (Nat → Ixon.Env) → Prop}
    {Fam : List (Call F) → BRun → Ix.Kernel.RoleTable → Nat → Ixon.Env → Ixon.Env →
      (_root_.Address → Option _root_.Address) → (_root_.Address → _root_.Address → Prop) →
      (_root_.Address → _root_.Address → Prop) → Prop}
    (bindingClaimExport :
      SourceSoundBounded fun calls d => BindingClaimExportObs (Run calls) calls d)
    (basisGroups : ∀ calls, BasisOverW.{u} L (Run calls))
    (groupAdmissions : ∀ calls, AdmitsChain (Run calls))
    (groupAdmissionReads : ∀ calls, AdmitsReadsChain (Run calls))
    (groupFamilies : ∀ calls, FamiliesChain (Run calls) (Fam calls))
    (groupClosure : ∀ calls, AtGroups (Run calls) fun ρ t g =>
      ClosureStepOverFamilyW.{u} L ρ t g (Fam calls ρ t g))
    (groupWithoutRoleUnit : ∀ calls, AtGroups (Run calls) (RoleFreeShapes.{u} L))
    (operationRoleUnit :
      ∀ calls, AtGroups (Run calls) (RoleUnitStepOverW.{u} (· ∈ RoleOps.opRoles) L))
    (standardAxiomRoleUnit :
      ∀ calls, AtGroups (Run calls) (RoleUnitStepOverW.{u} (· ∈ standardAxioms) L))
    (familyGraph : FamilyGraphRow.{u})
    (innerSteps : ∀ (calls : List (Call F)) t seeds E₀ lim Top rank,
      Claim.TopWalk calls t seeds E₀ lim Top rank →
      ∀ (R : Ixon.Env) (envT : Ix.Kernel.Env .anon)
        (fam twin : _root_.Address → Option _root_.Address)
        (adv : _root_.Address → _root_.Address → Prop) (Inner : _root_.Address → Prop),
        FamilyRun calls t envT E₀ lim Top rank fam twin adv Inner →
        ∀ E, StepCtx.{u} calls t R envT E₀ E → ∀ A c, Inner A → Unclaimed fam A →
          recordOf E₀ A = some c → InLogic c → UnitKind c → fam A = none → twin A = none →
          UnitStep.{u} (FoldExtra.{u} L t E) t envT E₀ E lim A c)
    (familyBlock : FamilyBlockRow.{u} L) (familyTwin : FamilyTwinRow.{u} L)
    (standaloneDefinition : WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ d : Ixon.Definition, c.info = .defn d ∧ d.kind = .defn)
    (standaloneTheoremOrOpaque : WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ d : Ixon.Definition, c.info = .defn d ∧ d.kind ≠ .defn)
    (standaloneRecursor : WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ rc : Ixon.Recursor, c.info = .recr rc)
    (definitionBlock : WalkedUnitStep.{u} (FoldExtra.{u} L) fun _ _ _ _ c =>
      ∃ ms : Array Ixon.MutConst, c.info = .muts ms ∧ DefnBlock ms)
    (nativeBlockTelescope : WalkedUnitStep.{u} (FoldExtra.{u} L) fun calls t E₀ B cb =>
      ∃ ind : Ixon.Inductive,
        BlockUnitRecord E₀ B cb ind ∧ NativeRouteAt calls B ∧ FormerAtTele t E₀ B cb ind)
    (nativeBlockAlias : WalkedUnitStep.{u} (FoldExtra.{u} L) fun calls t E₀ B cb =>
      ∃ ind : Ixon.Inductive,
        BlockUnitRecord E₀ B cb ind ∧ NativeRouteAt calls B ∧ FormerAtAlias t E₀ B cb ind)
    (nativeBlockOtherTelescope : WalkedUnitStep.{u} (FoldExtra.{u} L) fun calls t E₀ B cb =>
      ∃ ind : Ixon.Inductive,
        BlockUnitRecord E₀ B cb ind ∧ NativeRouteAt calls B ∧ FormerTeleOther t E₀ B cb ind) :
    CircuitComposed.{u} := by
  unfold CircuitComposed
  refine circuitSound_of_bounded circuitToSource ?_
  intro dB valueB heapB callsB evB hbB
  show CircuitSound fun callsA dA => ComposedSpec.{u} callsA callsB dA dB
  refine circuitSound_of_bounded circuitToSource ?_
  intro dA valueA heapA callsA evA hbA
  show ComposedSpec.{u} callsA callsB dA dB
  exact composed_skeleton_over_familyW (bindingClaimExport dB valueB heapB callsB evB hbB)
    (basisGroups callsB) (groupAdmissions callsB) (groupAdmissionReads callsB)
    (groupFamilies callsB) (groupClosure callsB) (groupWithoutRoleUnit callsB)
    (operationRoleUnit callsB) (standardAxiomRoleUnit callsB) hbA
    (Claim.claimPhase_typing evA)
    (fun _ _ _ _ _ _ h => by
      obtain ⟨_, hW, _⟩ := h
      exact hW.topLim)
    (fun _ _ _ _ _ _ h => Claim.TopWalk.graph h)
    (familySteps_of_parts familyGraph innerSteps familyBlock familyTwin standaloneDefinition
      standaloneTheoremOrOpaque standaloneRecursor definitionBlock nativeBlockTelescope
      nativeBlockAlias nativeBlockOtherTelescope callsA)

/-- **The public statement `IxVM.Consistency.CircuitComposed`, proved unconditionally with zero
residual hypotheses.**

Every obligation of both the binding half and the typing half is discharged:
* binding claim export (`Binding.loadedTableAdmits`, `Binding.loadedTablePinsPrelude`,
  `Binding.FamilyRecon.groupStoresOfRun_closed`), basis groups (`Binding.basisOverW_bindingRun`),
  role-free groups (`Binding.groupWithoutRoleUnit_bindingRun`), operation role units
  (`Binding.operationRoleUnitW_of_projFree` from `Binding.certProjFree_bindingRun`), standard axiom
  role units (`Binding.standardAxiomRoleUnitW_closed`), and all three closure steps
  (`Binding.closureUnitSteps_bindingRun`, `FamilyAlias.closureFamilyCheck_of_run`,
  `TwinFamily.closureTwinSteps_closed`);
* typing family graph, inner checks, canonical twin selection, family block step
  (`FamilyAlias.familyBlockCheckRow_of_run`), twin step (`TwinFamily.familyTwinWF_closed`), and all
  walked unit kinds, joined through `Typing.circuitComposed_of_partsFamInnerWT_closedWF`. -/
theorem circuitComposed_residual : CircuitComposed.{u} :=
  circuitComposed_of_partsFamInnerWT_closedWF (Run := BindingRun) (Fam := ClosureFam)
    (bindingClaimExport_of_table_and_stores Binding.loadedTableAdmits
      Binding.loadedTablePinsPrelude FamilyRecon.groupStoresOfRun_closed)
    (fun calls => basisOverW_bindingRun FormerOpenTraceAt calls) admitsChain_bindingRun
    admitsReadsChain_bindingRun (fun _ _ _ _ h => h.families)
    (groupClosureFamily_of_steps Binding.closureUnitSteps_bindingRun
      (FamilyAlias.closureFamilySteps_of_checkRow FamilyAlias.closureFamilyCheck_of_run)
      TwinFamily.closureTwinSteps_closed)
    Binding.groupWithoutRoleUnit_bindingRun.{u}
    (Binding.operationRoleUnitW_of_projFree.{u} Binding.certProjFree_bindingRun)
    Binding.standardAxiomRoleUnitW_closed
    storedFormAt_recon
    (innerStepsChecked_of_kinds
      (nativeBlockTelescope_checked linkLaws_formerOpenTrace Core.projGuardRunReading))
    (FamilyAlias.familyBlockRow_of_check linkLaws_formerOpenTrace
      FamilyAlias.familyBlockCheckRow_of_run)
    TwinFamily.familyTwinWF_closed
    (standaloneDefinition_foldExtra linkLaws_formerOpenTrace)
    (standaloneTheoremOrOpaque_foldExtra linkLaws_formerOpenTrace)
    (standaloneRecursor_of_freshNotBasis freshRecursorMajorNotBasis_walked)
    (definitionBlock_of_nonempty (definitionBlock_foldExtra linkLaws_formerOpenTrace))
    (nativeBlockTelescope_walked linkLaws_formerOpenTrace Core.projGuardRunReading)
    nativeBlockAlias_walked
    nativeBlockOtherTelescope_step

/-- **Certified IxVM consistency (`IxVM.Consistency.CircuitComposed`)**, unconditional zero-argument
entry point on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem circuitComposed : CircuitComposed.{u} :=
  circuitComposed_residual.{u}

end IxVM.Refinement.Endpoint
