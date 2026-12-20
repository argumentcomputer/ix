import IxVM_A_Refinement.Ordinary.OrdinaryBinding
import IxVM_A_Refinement.Ordinary.OrdinaryBindingDischarge
import Ix.IxVM_A.Consistency.CircuitToSource
import IxCK.Kernel.Audit.Axioms

/-! # The uniform record gate on an accepted binding

Role validation checks every member of each newly selected block.
The selected recursor record and the block checks share a store and the
group's validation limit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IxVM.Refinement.Endpoint

open Aiur.Generic.SourceSemantics (Call)
open IxVM_A (F)
open IxVM.Consistency
open IxVM_A.Ordinary

/-- A selected block and its recursor record satisfy the wire, stored, and
declared record gate in the run store. -/
abbrev GateAt (calls : List (Call F)) (t : Ix.Kernel.RoleTable) (E : Ixon.Env)
    (B rb : Address) : Prop :=
  OrdinaryGateAt calls t E B rb

def BindingRecordGate (calls : List (Call F)) (d : IxVM.Refinement.Digest) : Prop :=
  ∀ (bytes : ByteArray) (spec a : Address), Ix.Claim.de bytes = .ok (.binding spec a) →
    packDigest (Address.blake3Pure bytes) = d →
    ∀ V : View, SelfHashed V →
    GenuineCollision V (bytes :: committedFootprint) calls ∨
    ∃ tb t, Hashed calls tb ∧
      Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨a, tb⟩ = .ok t ∧ AllBound t ∧
      let E := Claim.runEnv ⟨a, tb⟩ (t := t) calls
      LoadedBy calls E ∧
      ∀ g, 6 ≤ g → g < 80 →
        (∃ recs, OrdinaryGroupClosure calls a t E g recs) ∧
        ∀ B rb, ordinaryFamOf calls a t g B = some rb → GateAt calls t E B rb

theorem binding_recordGate_source : SourceSoundBounded BindingRecordGate := by
  intro d value heap calls run bound bytes spec a decoded digest V self
  rcases BindingAux.bindingClaimDecodes_of_run run bytes spec a decoded digest V with col | checked
  · exact .inl (hashedCollision_genuine self col)
  obtain ⟨tb, t, _, _, _, _, _, hash, admitted, _, _, allBound, validations⟩ :=
    BindingAux.validated_of_validateBinding BindingAux.loadedTableAdmits checked
  rcases ordinaryRecordGate_source d value heap calls run bound a tb t admitted validations
      V (bytes :: committedFootprint) self with col | ⟨loaded, groups⟩
  · exact .inl col
  · exact .inr ⟨tb, t, hash, admitted, allBound, loaded, groups⟩

theorem circuit_binding_recordGate : CircuitSound BindingRecordGate :=
  circuitSound_of_bounded circuitToSource binding_recordGate_source

end IxVM.Refinement.Endpoint

#guard_kernel_axioms IxVM.Refinement.Endpoint.circuit_binding_recordGate [propext, Classical.choice, Quot.sound]
