import IxCCAiur.Compression.Refine.EndToEnd.ShardEvent
import IxCCAiur.IxVM.EnvironmentTheorems

/-! # The full Ixon environment at a public aggregate root

The public replay checks every storage window against the supplied leaf
inputs. The routes must match the very tree extracted at the displayed
claim. A proof need not disclose the same private inputs as the replay.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Wire WireLift PartitionGlue
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim Extracted)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.Wire (Key)
open AggregateSpec AggregatePure

universe u

def ProvedEnvironment (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (env : Ixon.Env) (statement : _root_.Aggr.CheckEnvTrees)
    (p : VerifyParams) (binding : ByteArray) (frames : List Frame)
    (ss : List ShardLeafInput) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  LinkedLeaves hΩ p binding ss ∧
  EnvironmentResult Ix.Kernel.VSet.{u} env statement p binding frames ss ∧
  TheoremsAt Ix.Kernel.VSet.{u} env statement p binding frames ss

variable {hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}}
    {kA kV : Key} {idxA idxV : Nat} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n : ByteNode} {depth : Nat} {l : Log ByteAns}
    {env : Ixon.Env} {statement : _root_.Aggr.CheckEnvTrees} {policy : Bool}
    {p : VerifyParams} {binding : ByteArray} {frames : List Frame} {ss : List ShardLeafInput}
    {allowed : StarkWire.Digest32Words}

theorem extracted_environment
    (run : verifyEnvironment env statement policy p binding frames = some ss)
    (root : BoundClaim idxA n allowed (publicDigest statement.claim.ser))
    (proof : Extracted hΩ kA kV idxA idxV ch l n depth) :
    ∃ t, verifyAggregateRoot allowed (publicDigest statement.claim.ser) t = 1 ∧
      SubtreesAccepted allowed t ∧
      PcdAggrTreeLeavesInPcd kA kV idxV ch n depth l allowed t ∧
      (∀ rs, checkTreeRoutes t allowed binding ss rs = true →
        ProvedEnvironment hΩ env statement p binding frames ss) := by
  let _ : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨_, manifest⟩ := verifyAudited_spec (verifyEnvironment_spec run).2.2.1
  obtain ⟨t, accepted, sub, paths, linked⟩ := extracted_root manifest root proof
  have result := verifyEnvironment_sound Ix.Kernel.VSet.{u} run
  exact ⟨t, accepted, sub, paths, fun _ h =>
    ⟨(linked _ h).2, result, result.theorems⟩⟩

def EnvironmentFailure (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxA idxV : Nat) (ch : Log ByteAns → ByteNode → List ByteNode)
    (n : ByteNode) (depth : Nat) (l : Log ByteAns) : Prop :=
  ∃ env statement policy p binding frames ss allowed tree routes,
    verifyEnvironment env statement policy p binding frames = some ss ∧
    BoundClaim idxA n allowed (publicDigest statement.claim.ser) ∧
    verifyAggregateRoot allowed (publicDigest statement.claim.ser) tree = 1 ∧
    PcdAggrTreeLeavesInPcd kA kV idxV ch n depth l allowed tree ∧
    checkTreeRoutes tree allowed binding ss routes = true ∧
    ¬ ProvedEnvironment hΩ env statement p binding frames ss

theorem environmentFailure_implies_manifestFailure
    (bad : EnvironmentFailure hΩ kA kV idxA idxV ch n depth l) :
    ManifestFailure hΩ kA kV idxA idxV ch n depth l := by
  let _ : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨env, statement, policy, p, b, fs, ss, a, t, rs, run, bound, root, paths, uses, fail⟩ := bad
  obtain ⟨_, manifest⟩ := verifyAudited_spec (verifyEnvironment_spec run).2.2.1
  refine ⟨_, p, b, fs, ss, a, t, rs, ?_, ?_, paths, uses, manifest, fun ok => ?_⟩
  · exact bound
  · exact root
  · have result := verifyEnvironment_sound Ix.Kernel.VSet.{u} run
    exact fail ⟨ok.1, result, result.theorems⟩

theorem prob_environmentFailure_le {A : Type} (idxA : Nat) (root : A → ByteNode)
    (run : OracleComp ByteAns (A × Bool)) (initial : Log ByteAns) {loss : ℝ}
    (bound : prob (fun r log => r.2 = true ∧
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (root r.1) depth log) run initial ≤ loss) :
    prob (fun r log => r.2 = true ∧
      EnvironmentFailure hΩ kA kV idxA idxV ch (root r.1) depth log) run initial ≤ loss := by
  refine le_trans (b := prob _ run initial) ?_ bound
  apply prob_mono
  rintro r log ⟨accepted, bad⟩
  exact ⟨accepted, manifestFailure_implies_leafFailure (environmentFailure_implies_manifestFailure bad)⟩

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.extracted_environment
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.prob_environmentFailure_le
  [propext, Classical.choice, Quot.sound]
