import IxVM_A_Refinement.Endpoint.WalkedKindSteps
import IxVM_A_Refinement.Assembly.CheckedUnit
import IxVM_A_Refinement.Assembly.NativeBlockWalked
import IxVM_A_Refinement.Assembly.PlainTypingUse
import IxVM_A_Refinement.Assembly.ModeledBlockStep
import IxVM_A_Refinement.Assembly.ModeledRecsStep
import IxVM_A_Refinement.Binding.TableAdmits
import IxVM_A_Refinement.Binding.TableAdmitsValidate
import IxVM_A_Refinement.Binding.AxiomValidation
import IxVM_A_Refinement.Binding.GroupStores
import IxVM_A_Refinement.Binding.RoleUnitW
import IxVM_A_Refinement.Binding.BasisWalked
import IxVM_A_Refinement.Binding.ClosureUnitDispatch
import IxVM_A_Refinement.Binding.OpCertObs
import IxVM_A_Refinement.Binding.CertProjFreeRun
import IxVM_A_Refinement.Binding.ShapeIffNonemptyPins

/-! # The composed statement on the checked inductive route

`circuitComposed_residual` and `circuitComposed` prove the public statement
`IxVM.Consistency.CircuitComposed` unconditionally on the three standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero residual hypotheses.

The chain joins the two bounded source derivations through `Typing.composed_skeleton_overWLP`
at the unified witness `Binding.OverWLP FormerOpenTraceAt` (carrying boundary facts,
`FoldClauseOver FormerOpenTraceAt`, and `StoreLevelsParams`):

* **Binding half (`bindingSpecOn_overWLP`):** `Binding.binding_skeleton_overWLP` over the 77
  validation groups using `Binding.loadedTableAdmits`, `Binding.loadedTablePinsPrelude`,
  `Binding.groupStoresOfRun_closed`, `Binding.basisOverW_bindingRun`, `Binding.admitsChain_bindingRun`,
  `Binding.admitsReadsChain_bindingRun`, `Binding.plainClosureFactsChain_bindingRun`,
  `Binding.plainClosureStepOverW_of_modeled` (instantiated with `Binding.modeledBlockOverStep_of_run`
  and `Binding.modeledRecsOverStep_of_run`), `Binding.groupWithoutRoleUnit_bindingRun`,
  `Binding.operationRoleUnitW_of_projFree` (from `Binding.certProjFree_bindingRun`), and
  `Binding.standardAxiomRoleUnitW_closed`.
* **Typing half (`unitSteps_checked`):** `Typing.typing_skeleton_overLP` +
  `Typing.unitSteps_of_checkedKinds` dispatching every top-walked unit directly by its kind:
  standalone definitions, standalone theorems/opaques, standalone recursors, definition blocks,
  native single-inductive blocks (telescope, alias, other), checked modeled inductive blocks
  (`Typing.walkedUnitStep_modeledBlock`), and checked modeled recursor blocks
  (`Typing.walkedUnitStep_modeledRecs`), preserving `Typing.FoldExtraUse FormerOpenTraceAt`.
* **Circuit lift:** `circuitSound_of_bounded circuitToSource` at both derivations.

The statement and axiom closure are audited in `IxVM_A_Refinement.Endpoint.ComposedResidualAudit`.
-/

universe u

set_option linter.unusedVariables false

namespace IxVM.Refinement.Endpoint

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Consistency
open IxVM.Refinement.Typing
open IxVM.Refinement.Binding
open IxVM_A (F)
open Ix.Kernel.Semantics (NativeFam)

/-- **Unconditional binding half over `OverWLP FormerOpenTraceAt`**: discharges any bounded
observed `IxVM::verify_claim` binding run into a full 77-group `TableWitness (OverWLP FormerOpenTraceAt)`. -/
theorem bindingSpecOn_overWLP
    {dB : Digest} {valueB : SourceValue F} {heapB : Heap F} {callsB : List (Call F)}
    (evB : ObsFn Obs.W verifyClaim [digestValue dB] [] valueB heapB callsB)
    (hbB : Bounded callsB) :
    BindingSpecOn.{u} (Binding.OverWLP.{u} FormerOpenTraceAt) callsB dB :=
  binding_skeleton_overWLP (Run := BindingRun callsB)
    (bindingClaimExport_of_table_and_stores Binding.loadedTableAdmits
      Binding.loadedTablePinsPrelude Binding.groupStoresOfRun_closed
      dB valueB heapB callsB evB hbB)
    (basisOverW_bindingRun FormerOpenTraceAt callsB)
    (admitsChain_bindingRun callsB)
    (admitsReadsChain_bindingRun callsB)
    (plainClosureFactsChain_bindingRun callsB)
    (plainClosureStepOverW_of_modeled.{u}
      Binding.modeledBlockOverStep_of_run.{u}
      Binding.modeledRecsOverStep_of_run.{u} callsB)
    (Binding.groupWithoutRoleUnit_bindingRun.{u} callsB)
    (Binding.operationRoleUnitW_of_projFree.{u} Binding.certProjFree_bindingRun callsB)
    (Binding.standardAxiomRoleUnitW_closed.{u} linkLaws_formerOpenTrace callsB)

/-- **Unconditional checked-route step for every top-walked unit**: dispatches all 7 plain kinds
plus checked modeled inductive blocks (`walkedUnitStep_modeledBlock`) and checked modeled recursor
blocks (`walkedUnitStep_modeledRecs`), preserving `FoldExtraUse FormerOpenTraceAt`. -/
theorem unitSteps_checked (calls : List (Call F)) :
    ∀ t seeds E₀ lim Top rank, Claim.TopWalk calls t seeds E₀ lim Top rank →
      ∀ R envT E, StepCtx.{u} calls t R envT E₀ E → StoreLevelsParams t R →
        ∀ A c, Top A → recordOf E₀ A = some c → InLogic c → UnitKind c →
          UnitStep.{u} (FoldExtraUse.{u} FormerOpenTraceAt t R E₀ Top E) t envT E₀ E lim A c :=
  Typing.unitSteps_of_checkedKinds
    (standaloneDefinition_foldExtra linkLaws_formerOpenTrace)
    (standaloneTheoremOrOpaque_foldExtra linkLaws_formerOpenTrace)
    (standaloneRecursor_of_freshNotBasis freshRecursorMajorNotBasis_walked)
    (definitionBlock_of_nonempty (definitionBlock_foldExtra linkLaws_formerOpenTrace))
    (nativeBlockTelescope_walked linkLaws_formerOpenTrace Core.projGuardRunReading)
    nativeBlockAlias_walked
    nativeBlockOtherTelescope_step
    walkedUnitStep_modeledBlock.{u}
    walkedUnitStep_modeledRecs.{u}

/-- **Initial `FoldExtraUse` at `envT`** from a binding witness `TableWitness (OverWLP L)` at any
merged store `E` satisfying `RecordsFor R E` and carried limit `lim`. -/
theorem foldExtraUse_of_overWLP {L : Ix.Kernel.Env .anon → NativeFam .anon → Prop}
    {t : Ix.Kernel.RoleTable} {R E₀ E : Ixon.Env} {Top : _root_.Address → Prop}
    {envT : Ix.Kernel.Env .anon} {lim : Option Nat}
    (ht : t.check = .ok ()) (hW : TableWitness.{u} (Binding.OverWLP.{u} L) t (fun _ => True) R envT)
    (hc : Carried lim) (hE : RecordsFor R E) :
    FoldExtraUse.{u} L t R E₀ Top E envT := by
  have htwf : t.wf = true := by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  obtain ⟨Reg, h⟩ := hW.facts.1.2.clauseAt hE hc (limWithin_all t lim)
  refine ⟨h.extra, fun x hx => ?_, fun ci hci => ?_⟩
  · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hx
    have hR_E : ∀ a c', recordOf R a = some c' → recordOf E a = some c' :=
      fun a c' h' => (recordOf_eq_recordAt_of_decoded hE.1 a).trans (hE.2.1 a c' h')
    have hBas_E : ∀ a c', recordOf StoreInhabit.basisStore a = some c' → recordOf E a = some c' :=
      fun a c' h' => (recordOf_eq_recordAt_of_decoded hE.1 a).trans (recordAt_E_of_basisStore hE h')
    obtain ⟨ci', -, hBx | ⟨-, ci₀, ⟨cx, hcx, -⟩, -⟩⟩ :=
      storedAt_provenance_plain hW.shape ht htwf (storedAt_of_find hci)
    · obtain ⟨cx, hcx⟩ := Option.isSome_iff_exists.mp hBx
      exact Option.isSome_iff_exists.mpr
        ⟨cx, (Binding.recordOf_restrict (fun _ => Binding.recordsAt_consts) cx).mpr
          ⟨Or.inr (Or.inl hBx), hBas_E x cx hcx⟩⟩
    · exact Option.isSome_iff_exists.mpr
        ⟨cx, (Binding.recordOf_restrict (fun _ => Binding.recordsAt_consts) cx).mpr
          ⟨Or.inl (Option.isSome_iff_exists.mpr ⟨cx, hcx⟩), hR_E x cx hcx⟩⟩
  · have hR_U : ∀ y c', recordOf R y = some c' →
        recordOf (plainTypingUseStore R E₀ E Top) y = some c' := fun y c' hy =>
      (Binding.recordOf_restrict (fun _ => Binding.recordsAt_consts) c').mpr
        ⟨Or.inl (Option.isSome_iff_exists.mpr ⟨c', hy⟩),
         (recordOf_eq_recordAt_of_decoded hE.1 y).trans (hE.2.1 y c' hy)⟩
    have hR_bU : ∀ y b, R.blobs.get? y = some b →
        (plainTypingUseStore R E₀ E Top).blobs.get? y = some b := fun y b hb =>
      hE.2.2.1 y b hb
    rcases hW.shape.reading.provenance ci hci with h1 | h2 | ⟨a, hax, ci₀, hr, hst⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ⟨a, ?_, ci₀, IxVM.Consistency.ReadsIn.mono hR_U hR_bU hr, hst⟩)
      obtain ⟨c₀, hc₀, -⟩ := hr
      intro c' ax hc' hinfo
      have hc'_eq : c' = c₀ := Option.some.inj (hc'.symm.trans (hR_U a c₀ hc₀))
      exact hax c₀ ax hc₀ (hc'_eq ▸ hinfo)

/-- **The public statement `IxVM.Consistency.CircuitComposed`, proved unconditionally with zero
residual hypotheses on the checked inductive route.** -/
theorem circuitComposed_residual : CircuitComposed.{u} := by
  unfold CircuitComposed
  refine circuitSound_of_bounded circuitToSource ?_
  intro dB valueB heapB callsB evB hbB
  show CircuitSound fun callsA dA => ComposedSpec.{u} callsA callsB dA dB
  refine circuitSound_of_bounded circuitToSource ?_
  intro dA valueA heapA callsA evA hbA
  show ComposedSpec.{u} callsA callsB dA dB
  exact binding_discharge
    (bindingSpecOn_overWLP.{u} evB hbB)
    (typing_skeleton_overLP hbA
      (Claim.claimPhase_typing evA)
      (fun _ _ _ _ _ _ h => by
        obtain ⟨_, hW, _⟩ := h
        exact hW.topLim)
      (fun _ _ _ _ _ _ h => Claim.TopWalk.graph h)
      (unitSteps_checked.{u} callsA))

/-- **Certified IxVM consistency (`IxVM.Consistency.CircuitComposed`)**, unconditional zero-argument
entry point on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem circuitComposed : CircuitComposed.{u} :=
  circuitComposed_residual.{u}

end IxVM.Refinement.Endpoint
