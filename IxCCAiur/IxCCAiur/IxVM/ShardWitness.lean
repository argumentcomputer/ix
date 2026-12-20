import IxCCAiur.IxVM.ShardAudit
import IxCCAiur.IxVM.WitnessParams

/-! # Checking a producer's binding and shard witnesses

The public digest is checked before a witness is used as a frame. The
frame verifier also checks the witness's claim bytes, the binding and
typing claims, and the manifest itself.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Wire WireLift WitnessParams
open _root_.IxVM.ClaimHarness (ClaimWitness)

abbrev LeafWitness := Ix.Claim × ClaimWitness

def publicWords (claim : Ix.Claim) : List Nat :=
  let d := digestWordsOfAddress (Address.blake3Pure claim.ser)
  [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

def frameOf (w : LeafWitness) : Frame :=
  ((paramsOfWitness w.2).1, w.1.ser)

def wordsMatch (w : LeafWitness) : Bool :=
  (paramsOfWitness w.2).2 == publicWords w.1

def verifyWitnesses (env : Ixon.Env) (statement : _root_.Aggr.CheckEnvTrees)
    (policy : Bool) (binding : LeafWitness) (leaves : List LeafWitness) :
    Option (Nat × List PartitionGlue.ShardLeafInput) :=
  if wordsMatch binding && leaves.all wordsMatch then
    verifyAudited env statement policy (frameOf binding).1 binding.1.ser (leaves.map frameOf)
  else none

theorem verifyWitnesses_spec {env : Ixon.Env} {statement : _root_.Aggr.CheckEnvTrees}
    {policy : Bool} {binding : LeafWitness} {leaves : List LeafWitness}
    {count : Nat} {ss : List PartitionGlue.ShardLeafInput}
    (h : verifyWitnesses env statement policy binding leaves = some (count, ss)) :
    (paramsOfWitness binding.2).2 = publicWords binding.1 ∧
    (∀ w ∈ leaves, (paramsOfWitness w.2).2 = publicWords w.1) ∧
    verifyAudited env statement policy (frameOf binding).1 binding.1.ser (leaves.map frameOf) =
      some (count, ss) := by
  unfold verifyWitnesses at h
  split at h
  · rename_i inputs
    simp only [wordsMatch, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at inputs
    exact ⟨inputs.1, inputs.2, h⟩
  · contradiction


end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.verifyWitnesses_spec
  [propext, Classical.choice, Quot.sound]
