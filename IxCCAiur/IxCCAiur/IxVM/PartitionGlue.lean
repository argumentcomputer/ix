import IxCCAiur.IxVM.PartitionGlue.Core
import IxCCAiur.IxVM.PartitionGlue.Move1Base
import IxCCAiur.IxVM.PartitionGlue.Induction
import IxCCAiur.IxVM.PartitionGlue.GluedPrim
import IxCCAiur.IxVM.PartitionGlue.Move1
import IxCCAiur.IxVM.PartitionGlue.Move1Constructive
import IxCK.Kernel.Audit.Axioms

/-! # Real Closed-Ordered-Partition Gluing for `IxCCAiur.IxVM.verify` (`S2`, `A1`, `A3`, `A4`, `A5`, `S7-4`)

Constructive multi-leaf gluing over a verified `Binding` leaf and a topologically ordered list of
verified `Check` / `CheckEnv` leaves (supporting both self-contained `runCertifiedKernelTrie` and
compositional `runInterleavedWith` shards) accepted by `IxCCAiur.IxVM.verify`:

1. **Strictly Verifier-Hashed Run-Scoped BLAKE3 Collisions (`§1`, closing `A4`):**
   - `leafClaimRoleHashedBytes` & `partitionRunHashedBytes`: ONLY the byte arrays that
     `verifyClaimStore` / `loadRoleTableStore` actually authenticate via `b2m16PureAddr64`
     (`p.claim` and, when loaded, `p.index.readRole (addr64OfAddress b)`). Never includes
     `advice`, `trees`, `hints`, `consts`, `blobs`, or unread `roles` entries.
   - `ActuallyHashedCollision`: refines `Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision` directly
     over `partitionRunHashedBytes` vs `bindRef :: shards.map Prod.snd`, with explicit anti-padding
     invariance theorems (`actuallyHashedCollision_pad_{advice,trees,consts,blobs,hints}_irrel`)
     and implication into legacy `HashedCollision (partitionHashedBytes ...)`.
2. **Collector Provenance, Collector-Pinned Witnesses, & Seed-to-Byte Tie (`§2`, closing `N1`, `A3d-1`, `A3`):**
   - `BindingLeafWitness` (`N1` fix): pins `stB` directly via `collectStoreFuel ... = some stB`,
     making `(rtB, stB, dsB, evB, preB, resB)` uniquely determined by `(pB, b)`
     (`bindingLeafWitness_unique`), and derives unconditional `Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals`
     + `∀ X, EnvExt resB.2 X → ∀ p, PrimEnableValidND p X ∧ PrimEnableValid p X`
     (`bindingLeafWitness_primEqnEnv`).
   - `ShardCollectorExec` & `ShardPreparedAt` (`A3d-1` fix): pins ALL 9 fields of `st : LoadedEnv`,
     `seeds`, the execution mode (`selfContained` vs `compositional`), and the exact native-prim
     flag `validatorAllowsNativePrims hdr.validator` deterministically to `prepareCheckStore` /
     `prepareCheckEnvStore` (`shardPreparedAt_unique`).
   - `ConstTrieAuthBoth`, `collectStoreFuel_owned_seed_provenance`, and `SeedSingletonByteTied`:
     tie every owned singleton seed's stored `ConstantInfo` in `X_final` back to the authenticated
     wire bytes `raw`.
3. **Universe-Free Execution-Coupled Gluing Chain (`§3–§4`, closing `A1`, `N4`, `N5`, `B1d-2`, `B2`):**
   - `ShardGluesFrom` & `ShardExecChain`: couple concrete `ShardExec` runs directly to
     `DeclsGlueFrom` / `InterleavedStepsGlue` on the actual accumulated environment sequence
     `resB.2 = X₀ → X₁ → ... → Xₙ` (keeping the public signature of `PartitionOrderedCoherent`
     backwards-compatible with `IxVMCertChain.lean`).
   - `gluePartition_actually_hashed_byte_tied` (`N4` + `B2`): exposes content-tied bound `rtB`,
     `BindingLeafWitness`, `PrimEqnEnv resB.2.eraseThmVals`, `∀ p, PrimEnableValidND p X_final ∧ PrimEnableValid p X_final`,
     collector-pinned `ShardPreparedAt` per shard, `SeedStoredInEnv`, and `SeedSingletonByteTied`.
   - `gluePartition_no_False_seed` (`N5`): pins `rtB` (bound & content-tied to `b`) and every
     `leafSts j` via `BindingLeafWitness` & `ShardPreparedAt`.
   - `partitionScheduleFrom_const_origin` & `gluePartition_no_assumed_only_const_in_glued` (`B1d-2`):
     proves that `PartitionStep.assumed` never modifies `X`, so every constant in `X_final.consts`
     originates either in `resB.2.consts` or in a checked owned `checkDeclTrieFinal` step (never
     smuggled solely via an unchecked assumed `.axio`).
   - Backwards-compatible wrappers `gluePartition_schedule_and_model` & `gluePartition_discharges_coherence`.
4. **Synthetic 2-Shard Non-Vacuity Positive Control & Execution-Coupled `CompiledPartitionCoherence` Bridge (`§5`, closing `N3`):**
   - `partitionGluesChain_inhabited_two_shard`: synthetic 2-shard compositional positive control on
     `witnessStDefn` + `witnessStAssumedAndOwned` under `default` role table and `PrimEnable.none`
     (demonstrating `ShardExecChain` non-vacuity; NOT a full `VerifiedPartition` / native-prim shard).
   - `RoleTableRefinesSpec`, `seedStoredAt_of_seedStoredInEnv`, and
     `compiledPartitionCoherence_of_partitionGlue` (`N3` fix): constructs
     `Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u}` directly from execution-coupled
     `PartitionOrderedCoherent` on the actual unpacked `VerifiedPartition` (no false universal
     step-local `hStepCoh` over arbitrary `env_k`, and `hCidx` scoped to verified shard `p`s).
5. **Honest Scope Notes (`N8`, `B1d-2`, `B2`):**
   - `ClaimVerify.stepAssumedAt` does not itself cross-check assumed `.axio` entries against the
     shard's axioms tree; `gluePartition_no_assumed_only_const_in_glued` proves only that no
     assumed-only constant can enter `X_final` in a closed partition satisfying `PartitionOrderedCoherent`.
   - For partial compositional leaves whose `envLeaf` omits `envB`'s certificate theorems (e.g.
     `Int.pow` equation witnesses in `envB ⊆ X`), eliminating `AssumedBatchCoherent.primValid`
     requires generalizing `IxCK/Kernel/Verify/{CoreFast,Circuit,CoreFastThmBlind}` outside this module.
6. **Axiom Hygiene Fences (`§6`):**
   - Whole-module `#guard_module_axioms IxCCAiur.IxVM.ConditionalSound` plus
     `#guard_msgs #print axioms` on every headline theorem (`[propext, Classical.choice, Quot.sound]`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/


set_option autoImplicit false

namespace IxCCAiur.IxVM.PartitionGlue

/-! ## Section 6: Whole-Module & Headline Axiom Hygiene Fences -/

#guard_module_axioms IxCCAiur.IxVM.ConditionalSound

/--
info: 'IxCCAiur.IxVM.PartitionGlue.bindingLeafWitness_primEqnEnv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bindingLeafWitness_primEqnEnv

/--
info: 'IxCCAiur.IxVM.PartitionGlue.partitionScheduleFrom_envModelT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms partitionScheduleFrom_envModelT

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_actually_hashed_byte_tied' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_actually_hashed_byte_tied

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_no_False_seed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_no_False_seed

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_no_assumed_only_const_in_glued' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_no_assumed_only_const_in_glued

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_schedule_and_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_schedule_and_model

/--
info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_discharges_coherence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_discharges_coherence

/--
info: 'IxCCAiur.IxVM.PartitionGlue.partitionGluesChain_inhabited_two_shard' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms partitionGluesChain_inhabited_two_shard

/--
info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_of_partitionGlue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms compiledPartitionCoherence_of_partitionGlue

/--
info: 'IxCCAiur.IxVM.PartitionGlue.checkShardAssumedAxioCrossCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms checkShardAssumedAxioCrossCheck_sound

/--
info: 'IxCCAiur.IxVM.PartitionGlue.stepAssumedAt_axio_crossCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stepAssumedAt_axio_crossCheck_sound

/--
info: 'IxCCAiur.IxVM.PartitionGlue.stepAssumedAt_axio_coherent_in_glued' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms stepAssumedAt_axio_coherent_in_glued

/--
info: 'IxCCAiur.IxVM.PartitionGlue.assumedBatchCoherent_of_glued_nonPrim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms assumedBatchCoherent_of_glued_nonPrim

/--
info: 'IxCCAiur.IxVM.PartitionGlue.assumedBatchCoherent_of_glued_binding_per_family' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms assumedBatchCoherent_of_glued_binding_per_family


/-! ### 7.6 Axiom Hygiene Fences for Section 7 (`#guard_msgs in #print axioms`) -/

/-- info: 'IxCCAiur.IxVM.PartitionGlue.checkDeclTrieFinal_keptIn_gluedPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checkDeclTrieFinal_keptIn_gluedPrim

/-- info: 'IxCCAiur.IxVM.PartitionGlue.checkDeclsTrieFinalLoop_leafSchedule_gluedPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checkDeclsTrieFinalLoop_leafSchedule_gluedPrim

/-- info: 'IxCCAiur.IxVM.PartitionGlue.execInterleavedFinalLoop_leafSchedule_gluedPrim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms execInterleavedFinalLoop_leafSchedule_gluedPrim

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionScheduleFromGluedPrim_envModelT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionScheduleFromGluedPrim_envModelT

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionScheduleFromGluedPrim_const_origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionScheduleFromGluedPrim_const_origin

/-- info: 'IxCCAiur.IxVM.PartitionGlue.shardGluesFromCompositional_advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shardGluesFromCompositional_advance

/-- info: 'IxCCAiur.IxVM.PartitionGlue.shardExecChainCompositional_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shardExecChainCompositional_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_compositional_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_compositional_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_compositional_no_assumed_only_const_in_glued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_compositional_no_assumed_only_const_in_glued

/-- info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_compositional_of_partitionGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compiledPartitionCoherence_compositional_of_partitionGlue

/-- info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_compositional_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compiledPartitionCoherence_compositional_VSet

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_compositional_VSet_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_compositional_VSet_no_False

/-- info: 'IxCCAiur.IxVM.PartitionGlue.assumedBatchCoherentGlued_strictly_weaker_than_assumedBatchCoherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assumedBatchCoherentGlued_strictly_weaker_than_assumedBatchCoherent

/-- info: 'IxCCAiur.IxVM.PartitionGlue.execInterleavedFinalLoop_compositional_primAll_no_leaf_primValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms execInterleavedFinalLoop_compositional_primAll_no_leaf_primValid

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionGluesChainCompositional_inhabited_two_shard_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionGluesChainCompositional_inhabited_two_shard_VSet

/-- info: 'IxCCAiur.IxVM.PartitionGlue.interleavedStepsGlue_toCompositional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms interleavedStepsGlue_toCompositional

/-- info: 'IxCCAiur.IxVM.PartitionGlue.LeafScheduleGluedPrim.liftToPartitionFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms LeafScheduleGluedPrim.liftToPartitionFrom

/-- info: 'IxCCAiur.IxVM.PartitionGlue.ShardGluesFrom.toCompositional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ShardGluesFrom.toCompositional

/-- info: 'IxCCAiur.IxVM.PartitionGlue.ShardExecChain.toCompositional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ShardExecChain.toCompositional

/-- info: 'IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent.toCompositional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PartitionOrderedCoherent.toCompositional

/-- info: 'IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherentCompositional.toExplicit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PartitionOrderedCoherentCompositional.toExplicit



/-! ### 8.5 Axiom Hygiene Fences for Section 8 (`#guard_msgs in #print axioms`) -/

/-- info: 'IxCCAiur.IxVM.PartitionGlue.convertMutsIndBlock_nonTwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms convertMutsIndBlock_nonTwin

/-- info: 'IxCCAiur.IxVM.PartitionGlue.buildOwnedDeclsAt_nonTwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms buildOwnedDeclsAt_nonTwin

/-- info: 'IxCCAiur.IxVM.PartitionGlue.buildDeclsFromLoaded_nonTwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms buildDeclsFromLoaded_nonTwin

/-- info: 'IxCCAiur.IxVM.PartitionGlue.planInterleavedLoop_nonTwin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms planInterleavedLoop_nonTwin

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partition_owned_step_envModelT_move1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partition_owned_step_envModelT_move1

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionScheduleFromMove1_envModelT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionScheduleFromMove1_envModelT

/-- info: 'IxCCAiur.IxVM.PartitionGlue.checkDeclsTrieFinalLoop_move1_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms checkDeclsTrieFinalLoop_move1_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.execInterleavedFinalLoop_move1_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms execInterleavedFinalLoop_move1_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionMove1DAG_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionMove1DAG_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_move1_sound

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_no_assumed_only_const_in_glued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_move1_no_assumed_only_const_in_glued

/-- info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_move1_of_partitionGlue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compiledPartitionCoherence_move1_of_partitionGlue

/-- info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_move1_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compiledPartitionCoherence_move1_VSet

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_VSet_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms gluePartition_move1_VSet_no_False

/-- info: 'IxCCAiur.IxVM.PartitionGlue.move1_prod_nonProp_coherence_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms move1_prod_nonProp_coherence_witness

/-- info: 'IxCCAiur.IxVM.PartitionGlue.move1_validator3_assumed_natAdd_no_natOpGuard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms move1_validator3_assumed_natAdd_no_natOpGuard

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionMove1_two_shard_VSet_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms partitionMove1_two_shard_VSet_witness



/-! ### 8.6.6 Axiom Hygiene Fences for Section 8.6 (`#guard_msgs in #print axioms`) -/

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionMove1Closed_of_verifiedPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partitionMove1Closed_of_verifiedPartition

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionMove1Closed_of_verifiedPartition_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partitionMove1Closed_of_verifiedPartition_canonical

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_of_verifiedPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gluePartition_move1_of_verifiedPartition

/-- info: 'IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_move1_of_verifiedPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledPartitionCoherence_move1_of_verifiedPartition

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_VSet_of_verifiedPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gluePartition_move1_VSet_of_verifiedPartition

/-- info: 'IxCCAiur.IxVM.PartitionGlue.gluePartition_move1_VSet_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gluePartition_move1_VSet_canonical

/-- info: 'IxCCAiur.IxVM.PartitionGlue.partitionMove1DAG_of_dagClosed_two_shard_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partitionMove1DAG_of_dagClosed_two_shard_witness


end IxCCAiur.IxVM.PartitionGlue
