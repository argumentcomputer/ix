import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E

/-!
# The four depth-`d` aggregation failure events are one event

`CompiledIxVMAggrE2E` defines four failure events for an accepted depth-`d` compiled-IxVM PCD tree:

* `PcdCompiledLeafShardedTopoFails` (shape-agnostic),
* `PcdCatalogVSetFails` (shape 16, `.ixc` catalog),
* `PcdDynamicLinkVSetFails` (shape 17, dynamic link),
* `PcdLinkedCheckEnvVSetFails` (shape 18, linked `CheckEnv`).

Since the root-context disjunct was dropped from each of them, all four have the same body: the
leaf event `CompiledIxVMVSetFullConsumerFails` or the sharded-partition gluing event. The
parameters that used to distinguish them (the leaf configuration, the aggregation semantics, the
batch-claim relation, the per-shape validity relation, the trace relation) are not read.

This file states that as theorems, so that a document citing any of the four names can say exactly
what the name adds: nothing. In particular a bound on `PcdCatalogVSetFails`,
`PcdDynamicLinkVSetFails` or `PcdLinkedCheckEnvVSetFails` is a bound on the leaf-and-partition
event, not a statement about the shape-16, shape-17 or shape-18 aggregate statement.

No existing declaration is changed.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMAggrEventEq

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire (Key)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Refine.EndToEnd.CompiledIxVMAggrE2E

universe u

/-- The shape-agnostic event does not read its leaf-configuration parameters: any two choices of
`(cfg, view, hashedBlobs, refs, b₀, entries, Dep)` give the same event. -/
theorem pcdCompiledLeafShardedTopoFails_params_irrelevant
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg cfg' : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view view' : IxVM.Refinement.View) (hashedBlobs hashedBlobs' refs refs' : List ByteArray)
    (b₀ b₀' : _root_.Address)
    (entries entries' : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep Dep' : _root_.Address → _root_.Address → Prop) :
    PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep =
    PcdCompiledLeafShardedTopoFails hΩ cfg' view' hashedBlobs' refs' b₀' entries' Dep' := rfl

/-- The shape-16 catalog event is the shape-agnostic event, for every choice of the parameters
neither of them reads. -/
theorem pcdCatalogVSetFails_eq_shardedTopoFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop)
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    PcdCatalogVSetFails hΩ sem batchClaim ValidElem =
    PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep := rfl

/-- The shape-17 dynamic-link event is the shape-agnostic event, for every choice of the parameters
neither of them reads. -/
theorem pcdDynamicLinkVSetFails_eq_shardedTopoFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (accepts : Ix.DynamicLink.TraceRelation)
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    PcdDynamicLinkVSetFails hΩ accepts sem batchClaim =
    PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep := rfl

/-- The shape-18 linked-`CheckEnv` event is the shape-agnostic event, for every choice of the
parameters neither of them reads. -/
theorem pcdLinkedCheckEnvVSetFails_eq_shardedTopoFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop)
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked =
    PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep := rfl

/-- What every one of the four names unfolds to: the leaf event, or a sharded partition witnessed in
the tree whose shards are topologically ordered and whose gluing outcome fails. No aggregate
statement, of any shape, occurs in it. -/
theorem pcdCompiledLeafShardedTopoFails_iff
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    (kA kV : Key) (idxV : Nat)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : Nat) (l : Log ByteAns) :
    PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV ch n₀ d l ↔
    (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l ∨
      ∃ (bindRef : ByteArray) (b : _root_.Address) (shardSpecs : List (ByteArray × Ix.Claim)),
        PcdShardedPartitionWitness kA kV idxV ch n₀ d l bindRef b shardSpecs ∧
        (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
            (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
          shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
          IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
          @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u}
            (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
        ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs) :=
  Iff.rfl

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrEventEq.pcdCompiledLeafShardedTopoFails_params_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdCompiledLeafShardedTopoFails_params_irrelevant

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrEventEq.pcdCatalogVSetFails_eq_shardedTopoFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdCatalogVSetFails_eq_shardedTopoFails

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrEventEq.pcdDynamicLinkVSetFails_eq_shardedTopoFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdDynamicLinkVSetFails_eq_shardedTopoFails

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrEventEq.pcdLinkedCheckEnvVSetFails_eq_shardedTopoFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdLinkedCheckEnvVSetFails_eq_shardedTopoFails

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrEventEq.pcdCompiledLeafShardedTopoFails_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdCompiledLeafShardedTopoFails_iff

end Refine.EndToEnd.CompiledIxVMAggrEventEq
