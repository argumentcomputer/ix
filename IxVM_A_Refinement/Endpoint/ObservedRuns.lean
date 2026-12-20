import IxVM_A_Refinement.Endpoint.Companions
import IxVM_A_Refinement.Endpoint.FamilyOrder
import IxVM_A_Refinement.Endpoint.EvalSound

/-! # Companion facts for the same two observations

Two applications of circuit soundness can produce different observations.
The circuit proof supplies the ROM carrying its chosen calls. Its address
bound lets every source-level companion apply to those exact observations.
-/

set_option autoImplicit false

namespace IxVM.Refinement.Endpoint

open IxVM.Consistency
open Aiur.Generic.SourceSemantics (Call ObsFn)
open IxVM_A (F)

/-- Consequences of the two runs, before choosing displayed claim bytes.
The evaluation clause requires an in-scope evaluation claim. -/
structure ObservedFacts (callsA callsB : List (Call F)) (dA dB : Digest) : Prop where
  composed : ComposedSpec.{0} callsA callsB dA dB
  boundedA : Bounded callsA
  boundedB : Bounded callsB
  wrappers : WrapperBindingSpec callsB dB
  families : BindingFamilyOrderSpec callsB dB
  reconstructionA : NativeReplay.ReconstructionTrace callsA dA
  reconstructionB : NativeReplay.ReconstructionTrace callsB dB
  orderA : FamilyOrderTrace callsA dA
  orderB : FamilyOrderTrace callsB dB
  eval : ComposedEvalSpec.{0} callsA callsB dA dB

/-- Retain the bound from the very ROM witnessing the circuit statement. -/
private theorem retainObservation {P Q : List (Call F) → Digest → Prop}
    (h : CircuitSound P)
    (step : ∀ d value heap calls,
      ObsFn IxVM_A.source.world verifyClaim [digestValue d] [] value heap calls →
      Bounded calls → P calls d → Q calls d) : CircuitSound Q := by
  intro id specialized compiled physical cfg certified bits plan activated rom valid small d wires
    output result signed root rooted outside rows bound checked arguments decoded
  obtain ⟨value, heap, calls, observed, carried, post⟩ :=
    h compiled physical certified bits plan activated valid small d signed rooted outside
      bound checked arguments decoded
  obtain ⟨addrs, few, cover⟩ := compiled.traceROM_addresses rom
  exact ⟨value, heap, calls, observed, carried,
    step d value heap calls observed ⟨compiled.traceROM rom,
      Aiur.WireROM.decode_valid (Aiur.WidthROM.toWireROM_valid valid _ _),
      ⟨addrs, few.trans small, cover⟩, carried⟩ post⟩

theorem circuit_observed_facts :
    CircuitSound fun callsB dB =>
      CircuitSound fun callsA dA => ObservedFacts callsA callsB dA dB := by
  have paired : CircuitComposed.{0} := circuitComposed.{0}
  unfold CircuitComposed at paired
  refine @retainObservation _ _ paired ?_
  intro dB vb hb cb ob bb typing
  refine @retainObservation _ _ typing ?_
  intro dA va ha ca oa ba composed
  exact ⟨composed, ba, bb, bindingClaim_wrappers_source dB vb hb cb ob bb,
    binding_family_order_source dB vb hb cb ob bb,
    NativeReplay.native_reconstruction_source dA va ha ca oa ba,
    NativeReplay.native_reconstruction_source dB vb hb cb ob bb,
    replayed_family_order_source dA va ha ca oa ba,
    replayed_family_order_source dB vb hb cb ob bb,
    verify_claim_eval_sound dB vb hb cb ob bb dA va ha ca oa ba⟩

end IxVM.Refinement.Endpoint

#guard_kernel_axioms IxVM.Refinement.Endpoint.circuit_observed_facts [propext, Classical.choice, Quot.sound]
