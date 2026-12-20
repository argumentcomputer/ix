import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import IxCK.Kernel.Audit.Axioms

/-! # Root-linked consequence of the sharded probability bound

The conditional event quantifies over root and leaf witnesses for the same
PCD outcome. The witnesses include the checked aggregate tree and its
reachable leaves. The implication does not manufacture those witnesses
from a bare root digest.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMAggrE2E

open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.Wire (Key)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth

universe u

variable {hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}}
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}

theorem topoRootFails_implies_leafFails
    (bad : PcdCompiledLeafShardedTopoRootFails hΩ cfg view hashedBlobs refs b₀ entries Dep
      kA kV idxV ch n₀ d l) :
    CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l := by
  by_contra good
  apply not_pcdCompiledLeafShardedCoherentRootFails_of_not_fullFails
    (cfg := cfg) (view := view) (hashedBlobs := hashedBlobs) (refs := refs)
    (b₀ := b₀) (entries := entries) (Dep := Dep) hΩ good
  obtain ⟨assumed, S, mode, allowed, out, tbl, tree, ctx, dis, part, subjects,
    role, seeds, ctors, topo, rest⟩ := bad
  refine ⟨assumed, S, mode, allowed, out, tbl, tree, ctx, dis, part, subjects,
    role, seeds, ctors, ?_, rest⟩
  let := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  intro p binding shards order accepted
  exact IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered _
    (topo p binding shards order accepted)

/-- The same adversary, child map, transcript, root, depth and loss as the
leaf-and-shard theorem suffice. Adding the conditional root event costs no
second union bound. -/
theorem prob_topoRootFails_le {A : Type} (root : A → ByteNode)
    (run : OracleComp ByteAns (A × Bool)) (initial : Log ByteAns) {loss : ℝ}
    (bound : prob (fun r log => r.2 = true ∧
      PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
        kA kV idxV ch (root r.1) d log) run initial ≤ loss) :
    prob (fun r log => r.2 = true ∧
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
        kA kV idxV ch (root r.1) d log ∨
       PcdCompiledLeafShardedTopoRootFails hΩ cfg view hashedBlobs refs b₀ entries Dep
        kA kV idxV ch (root r.1) d log)) run initial ≤ loss := by
  refine le_trans (b := prob _ run initial) ?_ bound
  apply prob_mono
  rintro r log ⟨accepted, bad | bad⟩
  · exact ⟨accepted, bad⟩
  · exact ⟨accepted, .inl (topoRootFails_implies_leafFails bad)⟩

end Refine.EndToEnd.CompiledIxVMAggrE2E

#guard_kernel_axioms Refine.EndToEnd.CompiledIxVMAggrE2E.prob_topoRootFails_le
  [propext, Classical.choice, Quot.sound]
