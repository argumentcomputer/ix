import Ix.Cert.Aggr.EndToEnd
import Ix.Cert.Aggr.HandwrittenConditionalShardBridge

/-! # Aggregation → Handwritten-`IxVM` Set-Theoretic Model Bridge (`Ix.Cert.Aggr.HandwrittenIxvmBridge`)

Isolated handwritten-`IxVM` model corollaries conjoining `Ix.Cert.Aggr.AcceptedAggrTree`
invariants with single-run `IxVM.Consistency.ComposedSpec` and sharded `ShardedComposedSpec`
(discharged in `IxVMRefinement.Endpoint.ConditionalShards`). Separated from `Ix.Cert.Aggr.EndToEnd`
so that generic 19-shape aggregation, `AiurCompression`, `Security128`, and compiled-leaf
certification modules do not transitively import the handwritten `IxVM` package.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

universe u

namespace Ix.Cert.Aggr

open Ix.Cert.MultiStark
open Ix.DynamicLink
open IxVM.Consistency IxVM.Refinement
open _root_.Aggr

/-- **Conjunction of Accepted Tree Invariants and Single-Run `ComposedSpec` Model
(`aggregated_root_checkEnv_no_axioms_model`):**
Conjoins the tree-level invariants of an accepted 19-shape aggregation tree `t` (with
`Ax = ∅`, `A = ∅`, `EvalA = ∅`, `Linked = ∅`, `validator = 3` / `.validated b`) with the
set-theoretic model conclusion of a single unconditional in-scope typing run `cA`
(`hsc : InScopeTyping cA`, requiring `asm = none`) paired with its `.binding spec b` run under
`hComp : ComposedSpec`, linked by `hba : ctx.binding = b` and `hS : ∀ x, S x ↔ x ∈ seeds`.

**Scope note:** The model conclusion (`SeedsNotFalse` / `ComposedWith`) for this single-run
theorem comes from `hComp`, not from `t`, and requires `asm = none`. For roots aggregated from
multiple conditional shards carrying non-empty assumption trees, see
`aggregated_root_sharded_checkEnv_no_axioms_model` below (discharged unconditionally in
`IxVMRefinement.Endpoint.ConditionalShards.aggregated_root_sharded_checkEnv_model_unconditional`). -/
theorem aggregated_root_checkEnv_no_axioms_model (W : Type u) [Ix.Kernel.SetTheory W]
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {b : Address} {S : Address → Prop}
    {callsA callsB : List (Aiur.Generic.SourceSemantics.Call IxVM.F)}
    {dA dB : IxVM.Refinement.Digest}
    (hComp : ComposedSpec.{u} callsA callsB dA dB)
    {bytesB : ByteArray} {spec : Address}
    (hdeB : Ix.Claim.de bytesB = .ok (.binding spec b))
    (hdB : packDigest (Address.blake3Pure bytesB) = dB)
    {bytesA : ByteArray} {cA : Ix.Claim}
    (hdeA : Ix.Claim.de bytesA = .ok cA)
    (hdA : packDigest (Address.blake3Pure bytesA) = dA)
    (hsc : InScopeTyping cA)
    {ctx : Ix.ClaimContext} (hctx : cA.context? = some ctx) (hba : ctx.binding = b)
    {V : View} {seeds : List Address} (hseeds : ClaimSeeds cA V seeds)
    (hS : ∀ x, S x ↔ x ∈ seeds)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.validated b) S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∀ x, S x → sem.Checked b (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    (∀ x, S x ↔ x ∈ seeds) ∧
    t.dynamicLinkDischarges = 0 ∧
    (t.HasTreeCollision ∨
      ∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
    (V.HashedCollision (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
      ComposedWith.{u} (fun tRole R _ => SeedsNotFalse callsA tRole R seeds) callsB b) := by
  obtain ⟨hDeriv, hChildOk⟩ := acceptedAggrTree_refines_derivation19 t
  obtain ⟨hChk, hCl, _⟩ := aggrDerivation19_invariant hDeriv
  have hMod := composedModelConclusion_of_composedSpec hComp hdeB hdB hdeA hdA hsc hctx hba hseeds
  exact ⟨hChk trivial, fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    hS, acceptedAggrTree_unlinked_zero_dynamicLinkDischarges rfl t,
    hChildOk, composedModelConclusion_no_false W hMod⟩

/-- **Sharded Aggregated Root Set-Theoretic Model & No-`False` Theorem
(`aggregated_root_sharded_checkEnv_no_axioms_model`):**
Generalizes `aggregated_root_checkEnv_no_axioms_model` to sharded roots aggregated from a finite
closed DAG partition (`ClosedShardPartition`) of conditional shard runs (`check` / `checkEnv`
with arbitrary assumption trees `asm : Option Address` discharged by earlier shards in the
partition, no user axioms, no literal class, uniform validation mode under binding `b`), backed
by `ShardedComposedSpec` (discharged unconditionally at the circuit level by
`IxVM.Refinement.Endpoint.circuitShardedComposed`):
1. Every root subject `x ∈ S` satisfies `sem.Checked` and `S` is `sem.Dep`-closed;
2. `S` coincides with the union `ShardClaimEntry.allSeeds entries` across all shards;
3. **Zero** Shape 18 Mode 3a external dynamic-circuit discharges occurred (`t.dynamicLinkDischarges = 0`);
4. Either a child verification in `t` (including every Shape `10` range-leaf shard verification)
   hashed a concrete BLAKE3 collision, or every child proof in `t.childProofs` passes
   `verifyBatchBytes = true`; AND
5. Either the shard runs and binding run exhibited a BLAKE3 collision, OR the binding table `tRole`
   admits and validates on all 77 groups and the union of all shards' claimed environments satisfies
   BOTH `ConsistentReadOver` (has an `Ix.Kernel.Model W` in every `SetTheory W`) AND
   `SeedsNotFalse` (no claimed constant across any shard has type `False`)! -/
theorem aggregated_root_sharded_checkEnv_no_axioms_model (W : Type u) [Ix.Kernel.SetTheory W]
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {b : Address} {S : Address → Prop}
    {shardCalls : List (List (Aiur.Generic.SourceSemantics.Call IxVM.F))}
    {callsB : List (Aiur.Generic.SourceSemantics.Call IxVM.F)}
    {ds : List IxVM.Refinement.Digest} {dB : IxVM.Refinement.Digest}
    (hComp : ShardedComposedSpec.{u} shardCalls callsB ds dB)
    {bytesB : ByteArray} {spec : Address}
    (hdeB : Ix.Claim.de bytesB = .ok (.binding spec b))
    (hdB : packDigest (Address.blake3Pure bytesB) = dB)
    {assumed : Bool} {V : View} {entries : List ShardClaimEntry}
    (hPart : ClosedShardPartition ds b assumed V entries)
    (hNoBlk : NoBlockAssumedRef shardCalls.flatten (ShardClaimEntry.allAsms entries))
    (hS : ∀ x, S x ↔ x ∈ ShardClaimEntry.allSeeds entries)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.validated b) S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∀ x, S x → sem.Checked b (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    (∀ x, S x ↔ x ∈ ShardClaimEntry.allSeeds entries) ∧
    t.dynamicLinkDischarges = 0 ∧
    (t.HasTreeCollision ∨
      ∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
    (V.HashedCollision (ShardClaimEntry.allBytes entries ++ bytesB :: committedFootprint)
        (shardCalls.flatten ++ callsB) ∨
      ComposedWith.{u}
        (fun tRole R envT =>
          ConsistentReadOver.{u} shardCalls.flatten tRole R envT
            (ShardClaimEntry.allSeeds entries) ∧
          SeedsNotFalse shardCalls.flatten tRole R (ShardClaimEntry.allSeeds entries))
        callsB b) := by
  obtain ⟨hDeriv, hChildOk⟩ := acceptedAggrTree_refines_derivation19 t
  obtain ⟨hChk, hCl, _⟩ := aggrDerivation19_invariant hDeriv
  have hMod := shardedModelConclusion_of_shardedComposedSpec hComp hdeB hdB hPart hNoBlk
  refine ⟨hChk trivial, fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    hS, acceptedAggrTree_unlinked_zero_dynamicLinkDischarges rfl t, hChildOk, ?_⟩
  rcases hMod with hCol | hOk
  · exact Or.inl hCol
  · exact Or.inr (ComposedWith.imp
      (fun _ _ _ hr => ⟨hr, ConsistentReadOver.seeds_not_false W hr⟩) hOk)

/-- **Sharded Aggregated Root `SeedsInhabited` Theorem
(`aggregated_root_sharded_checkEnv_seeds_inhabited`):**
Companion to `aggregated_root_sharded_checkEnv_no_axioms_model` concluding `SeedsInhabited`
across the union of all shards' claimed seeds (every covered seed's stored type is inhabited in
every `Ix.Kernel.SetTheory` model of the combined claimed environment), without fixing a single
`SetTheory W`. -/
theorem aggregated_root_sharded_checkEnv_seeds_inhabited
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {b : Address} {S : Address → Prop}
    {shardCalls : List (List (Aiur.Generic.SourceSemantics.Call IxVM.F))}
    {callsB : List (Aiur.Generic.SourceSemantics.Call IxVM.F)}
    {ds : List IxVM.Refinement.Digest} {dB : IxVM.Refinement.Digest}
    (hComp : ShardedComposedSpec.{u} shardCalls callsB ds dB)
    {bytesB : ByteArray} {spec : Address}
    (hdeB : Ix.Claim.de bytesB = .ok (.binding spec b))
    (hdB : packDigest (Address.blake3Pure bytesB) = dB)
    {assumed : Bool} {V : View} {entries : List ShardClaimEntry}
    (hPart : ClosedShardPartition ds b assumed V entries)
    (hNoBlk : NoBlockAssumedRef shardCalls.flatten (ShardClaimEntry.allAsms entries))
    (hS : ∀ x, S x ↔ x ∈ ShardClaimEntry.allSeeds entries)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.validated b) S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∀ x, S x → sem.Checked b (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    (∀ x, S x ↔ x ∈ ShardClaimEntry.allSeeds entries) ∧
    t.dynamicLinkDischarges = 0 ∧
    (t.HasTreeCollision ∨
      ∀ vp ∈ t.childProofs, ∃ proofBytes,
        verifyBatchBytes vp.vkBytes vp.claimsBytes proofBytes = true) ∧
    (V.HashedCollision (ShardClaimEntry.allBytes entries ++ bytesB :: committedFootprint)
        (shardCalls.flatten ++ callsB) ∨
      ComposedWith.{u}
        (fun tRole R _ =>
          SeedsInhabited.{u} shardCalls.flatten tRole R (ShardClaimEntry.allSeeds entries))
        callsB b) := by
  obtain ⟨hDeriv, hChildOk⟩ := acceptedAggrTree_refines_derivation19 t
  obtain ⟨hChk, hCl, _⟩ := aggrDerivation19_invariant hDeriv
  have hMod := shardedModelConclusion_of_shardedComposedSpec hComp hdeB hdB hPart hNoBlk
  exact ⟨hChk trivial, fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    hS, acceptedAggrTree_unlinked_zero_dynamicLinkDischarges rfl t,
    hChildOk, shardedModelConclusion_seeds_inhabited hMod⟩

end Ix.Cert.Aggr
