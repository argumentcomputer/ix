import IxCCAiur.Compression.Refine.EndToEnd.ShardRoot

/-! # The probability event for an aggregate with a checked public replay

An aggregate root commits to the displayed claim. Each replayed frame
has to occur among the children of that very aggregate. Failing the
combined conclusion then implies a failed compiled leaf conclusion.
No topological hypothesis about undisclosed frames enters this event.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Wire WireLift PartitionGlue
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionIx
open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.Wire (Key)
open AggregatePure

universe u

def ManifestResult (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (m : Manifest) (p : VerifyParams) (binding : ByteArray) (frames : List Frame)
    (ss : List ShardLeafInput) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  LinkedLeaves hΩ p binding ss ∧ Covers m ss ∧
  VerifiedPartition p binding m.ctx.binding ss ∧
  ss.map (fun s => (s.params, s.claimBytes)) = frames ∧
  (ActuallyHashedCollision p binding m.ctx.binding frames ∨
    ∃ rt X, Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} X) ∧ Ix.Kernel.Consistent X ∧
      ∀ a ∈ m.expected, ∃ j : Fin ss.length, ∃ st seeds res,
        ShardPreparedAt rt m.ctx.binding ss[j] st seeds res ∧ Ix.Kernel.EnvExtCoherent res.2 X ∧
        digestWordsOfAddress a ∈ seeds ∧
        ConditionalSound.SeedStoredInEnv rt blake3PureWords st X (digestWordsOfAddress a) ∧
        SeedSingletonByteTied rt st ss[j].params X (digestWordsOfAddress a))

def ManifestFailure (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxA idxV : Nat) (ch : Log ByteAns → ByteNode → List ByteNode)
    (n : ByteNode) (depth : Nat) (l : Log ByteAns) : Prop :=
  ∃ m : Manifest, ∃ p binding frames ss allowed tree routes,
    BoundClaim idxA n allowed (publicDigest m.claim) ∧
    verifyAggregateRoot allowed (publicDigest m.claim) tree = 1 ∧
    PcdAggrTreeLeavesInPcd kA kV idxV ch n depth l allowed tree ∧
    checkTreeRoutes tree allowed binding ss routes = true ∧
    verifyManifest m p binding frames = some ss ∧
    ¬ ManifestResult hΩ m p binding frames ss

variable {hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}}
    {kA kV : Key} {idxA idxV : Nat} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n : ByteNode} {depth : Nat} {l : Log ByteAns}

theorem manifestFailure_implies_leafFailure
    (bad : ManifestFailure hΩ kA kV idxA idxV ch n depth l) :
    CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n depth l := by
  classical
  by_contra good
  obtain ⟨m, p, binding, frames, ss, allowed, tree, _, _, _, paths, uses, run, failed⟩ := bad
  let _ : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact failed ⟨linked_of_reachable run good (reachable_of_tree run paths (checkTreeRoutes_sound uses)),
    verifyManifest_sound Ix.Kernel.VSet.{u} run⟩

/-- The bound keeps the original experiment, root, traversal depth and loss. -/
theorem prob_manifestFailure_le
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : _root_.IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {A : Type} (idxA : Nat) (root : A → ByteNode)
    (run : OracleComp ByteAns (A × Bool)) (initial : Log ByteAns) {loss : ℝ}
    (bound : prob (fun r log => r.2 = true ∧
      PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b entries Dep
        kA kV idxV ch (root r.1) depth log) run initial ≤ loss) :
    prob (fun r log => r.2 = true ∧
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b entries Dep
        kA kV idxV ch (root r.1) depth log ∨
       ManifestFailure hΩ kA kV idxA idxV ch (root r.1) depth log)) run initial ≤ loss := by
  refine le_trans (b := prob _ run initial) ?_ bound
  apply prob_mono
  rintro r log ⟨accepted, bad | bad⟩
  · exact ⟨accepted, bad⟩
  · exact ⟨accepted, .inl (manifestFailure_implies_leafFailure bad)⟩

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.manifestFailure_implies_leafFailure
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.prob_manifestFailure_le
  [propext, Classical.choice, Quot.sound]
