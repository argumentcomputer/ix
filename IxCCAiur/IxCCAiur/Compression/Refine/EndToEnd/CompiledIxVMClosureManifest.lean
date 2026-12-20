import IxCCAiur.Compression.Refine.EndToEnd.PinnedAcceptance
import IxCCAiur.Compression.Refine.EndToEnd.ShardEnvironment
import IxCCAiur.Compression.Refine.EndToEnd.SelectedSoundness
import IxCCAiur.Compression.Refine.EndToEnd.ShardEvent
import IxCCAiur.Compression.Refine.EndToEnd.CliAcceptanceEvent
import IxCCAiur.Compression.Refine.EndToEnd.RootCoverage
import IxCCAiur.Compression.Refine.EndToEnd.DisplayedClaims
import IxCCAiur.IxVM.ShippedTranslation
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedRootedE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E
import IxCCAiur.Compression.Refine.Aggr.FixedRangeTree
import IxCCAiur.Compression.Refine.Aggr.FixedDynamicBridge
import IxCCAiur.Compression.Refine.Aggr.FixedTraversalControls
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrE2E
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMRecursiveBounds
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedGate
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrExecution
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMRecursiveChoice
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrWitness
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrLocal
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverChecked
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterAggrExtract
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMRecursiveDecode
import IxCK.Kernel.Audit.ClosureManifest
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVM128
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowCompressWrapRefines
import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowFixedHopRefines
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMQrom
import IxCCAiur.Compression.Refine.EndToEnd.FrontendOuterE2E
import IxCCAiur.Compression.Refine.EndToEnd.ConstructiveMultiHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.FrontendTiling2E2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMDlcOuterE2E
import IxCCAiur.Compression.Refine.EndToEnd.FrontendMultiHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMDlcWitness
import IxCCAiur.Compression.Refine.EndToEnd.CompressWrapMultiHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract
import IxCCAiur.Compression.Refine.EndToEnd.NonVacuityWitnesses
import IxCCAiur.Compression.WireBridge.Row11BufferBound
import IxCCAiur.Frontend.CompiledEndToEnd
import IxCCAiur.PartitionCoherence
import IxCCAiur.IxVMCert
import IxCCAiur.ConcreteArtifactWitness
import IxCCAiur.BidirectionalClaim
import Ix.Cert.MultiStark.OuterCompiledSound
import Ix.Cert.MultiStark.BatchLogDeg23
import Ix.Cert.ProgramBridge.OuterTiling2Sound
import Ix.Cert.Aggr.MultiStarkAggrPcd

/-! # Definitional closure of the compiled IxVM end-to-end statements, pinned (476 roots)

Pins the full definitional closure (every definition, inductive, constructor, recursor, and
statement type — excluding theorem proofs) of the 466 compiled-IxVM end-to-end headline roots across:
* `StreamBindings` and `StreamDriver` (per-chip driver bounds from linked FIR evidence),
* `CompiledIxVMAggrExtract`, `CompiledIxVMOuterAggrExtract`, `CompiledIxVMAggrChecks`, `CompiledIxVMAggrLocal`, `CompiledIxVMAggrWitness` and `CompiledIxVMAggrExecution` (whole-batch witness trees),
* `CompiledIxVMGuarded` (guarded field soundness through the compiled driver),
* `FixedChild`, `CompiledIxVMFixedGate`, `FixedSource`, `FixedRecursive`, `FixedClaims`, `FixedDispatch`, `FixedKeyDigest`, `FixedBatch`, `FixedPolicy` and `FixedBudget` (fixed leaf model,
  source call transfer and recursive child recovery from observed calls),
* `FixedLimbs`, `FixedPrep`, `FixedPinRows`, `FixedPinLoop`, `FixedChallenge`, `FixedShardLoop` and
  `FixedExecution` (the fixed transcript and traversal of the observed shards),
* `FixedShard`, `FixedVerifier` and their circuit, pin and out-of-domain refinements
  (a fixed child dispatch to the decoded public output and pinned family gates),
* `CompiledIxVMRecursiveQrom` and `CompiledIxVMRecursiveChoice` (single-output shared-QRO composition and measured-output decoding),
* `Refine.EndToEnd.CompiledIxVM128` (124-bit single-run and 123-bit two-run compiled IxVM `VSet`
  soundness & `no-False` headlines, default `2^39` and parametric `rowCap ≤ 2^39`),
* `Refine.EndToEnd.CompiledIxVMAggrE2E` (123-bit depth-`d` compiled-IxVM-in-aggregation PCD
  soundness, full two-run `Binding + Check/CheckEnv` `no-False`, concrete
  `Ix.Cert.Aggr.CompiledLeaf` + `PartitionGlue` / `TopoShardOrdered` sharded multi-leaf gluing,
  handwritten & fixed-leaf-VK production aggregators, and Shape-16 `Catalog` / Shape-17
  `DynamicLink` / Shape-18 `LinkedCheckEnv` headlines),
* `Refine.EndToEnd.CompiledIxVMOuterE2E` (3-stage Outer STARK compression [transparent, `--stark-zk`,
  and pinned-VK `--stark-zk`], EP1 compiled verifier, `LeanTiling2V1` Options B & C including
  constructive bridge-free narrow `LeanTiling2V1` E2E, `CompiledLeaf`, and `Catalog`),
* `Refine.Outer.{StarkShrinkNarrowRefines,StarkShrinkNarrowCompressWrapRefines,StarkShrinkNarrowFixedHopRefines}`
  (constructive narrow-tiling multi-arity refinements for `MultiStark::verify_multi_stark_proof`,
  `CompressWrap::verify_root`, `FixedHop::verify_root`, and `FixedHop::verify_pinned`),
* `Refine.EndToEnd.{FrontendOuterE2E,FrontendTiling2E2E,FrontendMultiHopE2E}` (4-stage
  Frontend `verifyElabIxonLitePure` → `IxonLite` → Compiled `IxVM` → Aggregation → Outer STARK
  E2E, including constructive bridge-free single-hop and multi-hop up to 8-hop `LeanTiling2V1`
  across all four production root shapes),
* `Refine.EndToEnd.{ConstructiveMultiHopE2E,ConstructiveMultiHopAllShapesE2E,CompressWrapMultiHopE2E,ShippedCompressWrapMultiHopE2E}`
  (arbitrary `k`-hop, 4-hop, and 8-hop [`maxAiurHops = 8`] constructive bridge-free
  `LeanTiling2V1` and `"ix/compress-wrap/v1\0"` `CompressWrap`/`FixedHop` 3- and 4-stage E2E
  across all four production root shapes),
* `Refine.EndToEnd.{CompiledIxVMDlcOuterE2E,CompiledIxVMDlcWitness}` (3- and 4-stage Shape-17
  `DynamicLink` & Shape-18 `LinkedCheckEnv` outer E2E, plus concrete non-vacuous `FibCert` /
  `K1.fib` Shape-17 DLC witness closed E2E capstones),
* `Refine.EndToEnd.{CompiledIxVMQrom,CompiledIxVMOuterQrom,CompiledIxVMFullQrom,CompiledIxVMShippedOuterQrom}`
  (post-quantum standard-QRO single-circuit, multi-circuit EP1/Aggr/Frontend, zero-loss
  `ShardedTopo`, 4-circuit `Frontend + IxVM + Aggr + EP1`, explicit `no-False`, explicit-chain
  8-hop QROM, and shipped 1-shard transparent `OuterCompact` & hiding `--stark-zk`
  `OuterZkCompact` single-hop + `Frontend` + 8-hop QROM at 61.5b/64.0b),
* `Refine.EndToEnd.CompiledIxVMOuterExtract` (single-final-proof outer-to-inner recursive knowledge
  extraction for single-hop transparent & `--stark-zk` and shipped 8-hop / all-shapes),
* `Refine.EndToEnd.NonVacuityWitnesses` (live rotated Stage 2 pin parity & kernel-checked `Nonempty`
  inhabitation / anti-vacuity witnesses covering all 35 manifest families),
* `IxCC.AiurBackend.{PartitionCoherence,BidirectionalClaim,IxVMCert,ConcreteArtifactWitness}`
  (including concrete `by decide` `s6PureVerifyCertManifest` pin witnesses for `s6Slope63` and
  `s6Blake3Linear`),
* `WireBridge.Row11` (all 4 Row-11 BLAKE3 challenger-buffer bounds & `ChildWeak` `MAX_BATCH_ROWS`
  bridge),
* `Ix.Cert.Aggr.MultiStarkAggrPcd` (strict and `PinnedWeak` 123-bit PCD capstones for both
  handwritten and fixed-leaf-VK aggregators),
* `IxCCAiur.Frontend.CompiledEndToEnd`,
* `Ix.Cert.MultiStark.{OuterCompiled,BatchLogDeg23}` (including unconditional 64.0b
  `BatchLogDegLE 23` verifier gate & fixed-keygen QROM headline), and `Ix.Cert.ProgramBridge`.

Updating it (only with a reviewed change to the statements or the definitions they name):
build this module with `IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE` set to the absolute path
of `Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt`, then update `pinnedDigest` below
with the reported SHA-256 digest and commit both.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMClosureManifest

/-- Compiled-IxVM E2E headline roots (124/123-bit leaf, aggregation PCD & sharded gluing,
3-stage outer STARK/EP1/constructive `LeanTiling2V1`, narrow `CompressWrap`/`FixedHop` refinements
with kernel-checked table typing, multi-hop up to 8-hop including concrete `NarrowCW`/`NarrowFixedHop`
wired shipped capstones, single-final-proof outer-to-inner recursive extraction, 4-stage Frontend
E2E, concrete `FibCert` DLC & `s6PureVerifyCertManifest` pin capstones, Row-11 challenger-buffer
bounds, `PinnedWeak` 123-bit PCD, degree-guarded `BatchLogDegLE 23` 64.0b QROM, and post-quantum
standard-QRO stack with shipped 1-shard transparent `OuterCompact`, hiding `--stark-zk`
`OuterZkCompact`, and `Ep1V6Tiling2{Single,Mixed}` / `Ep1V6OuterRec` shapes). -/
def roots : Array Lean.Name := #[
  ``IxCCAiur.IxVM.ShardCoherence.verifyEnvironment_sound,
  ``IxCCAiur.IxVM.ShardCoherence.EnvironmentResult.theorems,
  ``IxCCAiur.IxVM.ShardCoherence.extracted_environment,
  ``IxCCAiur.IxVM.ShardCoherence.prob_environmentFailure_le,
  ``Refine.EndToEnd.CliAcceptanceEvent.cli_direct_accept_displayed,
  ``Refine.EndToEnd.CliAcceptanceEvent.cli_two_run_accept_displayed,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_displayed_claims_and_root_controls,
  ``IxCC.AiurBackend.IxVMCertChain.compiledReceipt,
  ``Refine.EndToEnd.ShippedLinkGateSound.shipped_link_gate_single_run_displayed,
  ``Refine.EndToEnd.ShippedLinkGateSound.shipped_link_gate_two_run_displayed,
  ``IxCCAiur.IxVM.ShardCoherence.checkTreeRoutes_sound,
  ``IxCCAiur.IxVM.ShardCoherence.extracted_root,
  ``IxCCAiur.IxVM.ShardCoherence.prob_manifestFailure_le,
  ``IxCC.AiurBackend.IxVMCertChain.fullClaimReceipt,
  ``IxCC.AiurBackend.IxVMCertChain.fullClaimReceipts,
  ``IxCC.AiurBackend.IxVMCertChain.fullClaimFrames,
  ``IxCC.AiurBackend.IxVMCertChain.fullLeafReceipt,
  ``IxCC.AiurBackend.IxVMCertChain.fullTwoRunReceipts,
  ``IxCC.AiurBackend.IxVMCertChain.displayedTyping,
  ``Refine.EndToEnd.CliAcceptanceEvent.cli_direct_accept_headline_event,
  ``Refine.EndToEnd.CliAcceptanceEvent.cli_two_run_accept_headline_event,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.prob_topoRootFails_le,
  ``IxCC.AiurBackend.ShippedLinkGate.same_front,
  -- Clocked FIR implementations, whole-batch trees, and single-output QRO composition
  ``IxCC.AiurBackend.StreamBindings.Implementations.sound,
  ``IxCC.AiurBackend.StreamBindings.Linked.sound,
  ``IxCC.AiurBackend.StreamBindings.Linked.guarded,
  ``IxCC.AiurBackend.StreamBindings.ScalarEncoder.sound,
  ``IxCC.AiurBackend.StreamBindings.GuardedImplementations.sound,
  ``IxCC.AiurBackend.StreamBindings.GuardedLinked.sound,
  ``IxCC.AiurBackend.StreamBindings.guardedLinked_of_check,
  ``Refine.EndToEnd.CompiledIxVM128.verifiedFields8_of_checkLinked,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_checkLinked,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_checkLinked,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_checkLinked,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_checkLinked,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields8_withCap_fused_stream_perChip_of_implementations,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations,
  ``IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations,
  ``Refine.EndToEnd.CompiledIxVMAggrExtract.extract,
  ``Refine.EndToEnd.CompiledIxVMAggrExtract.extract_perChip,
  ``Refine.EndToEnd.CompiledIxVMAggrExtract.aggregateStepAccepted_iff,
  ``Refine.EndToEnd.CompiledIxVMAggrExtract.localExecution_iff,
  ``Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_obstruction,
  ``Refine.EndToEnd.CompiledIxVMAggrExtract.witnessedRel_good_obstruction,
  ``Refine.EndToEnd.CompiledIxVMOuterAggrExtract.localExecution_of_checkedBatch,
  ``Refine.EndToEnd.CompiledIxVMOuterAggrExtract.layout_of_accepted,
  ``Refine.EndToEnd.CompiledIxVMOuterAggrExtract.Result.known_target,
  ``Refine.EndToEnd.CompiledIxVMOuterAggrExtract.transparent_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterAggrExtract.zk_perChip,
  ``Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_checks,
  ``Refine.EndToEnd.CompiledIxVMAggrChecks.outer_of_frontier,
  ``Refine.EndToEnd.CompiledIxVMAggrChecks.graph_of_visits,
  ``Refine.EndToEnd.CompiledIxVMAggrChecks.extract_of_observations,
  ``Refine.EndToEnd.CompiledIxVMAggrExecution.ChildResult.family,
  ``Refine.EndToEnd.CompiledIxVMAggrExecution.checkEntry_spec,
  ``Refine.EndToEnd.CompiledIxVMAggrExecution.checkedBatch_of_verified,
  ``Refine.EndToEnd.CompiledIxVMAggrExecution.children_of_execution,
  ``Refine.EndToEnd.CompiledIxVMAggrExecution.execution_of_verified,
  ``Refine.EndToEnd.CompiledIxVMAggrExecution.observations_of_deployed,
  ``Refine.EndToEnd.CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133,
  ``WireBridge.FixedChild.pinnedWeak_of_accepts,
  ``WireBridge.FixedChild.pinned_of_domain,
  ``WireBridge.FixedChild.pinned_of_log23,
  ``WireBridge.FixedChild.reject_claim_change,
  ``Refine.EndToEnd.CompiledIxVMFixedGate.gates_of_imported,
  ``Refine.StarkVerifier.FixedSource.transfer,
  ``Refine.StarkVerifier.FixedSource.rows,
  ``Refine.StarkVerifier.FixedSource.count,
  ``Refine.StarkVerifier.FixedSource.pairs,
  ``Refine.Aggr.FixedLoader.load_sys_one,
  ``Refine.Aggr.ChildObserved.single,
  ``Refine.Aggr.FixedRecursive.extract_lenient,
  ``Refine.Aggr.FixedRecursive.extract_pinned,
  ``Refine.Aggr.FixedRecursive.result,
  ``Refine.Aggr.FixedClaims.leaf,
  ``Refine.Aggr.FixedClaims.recursive,
  ``Refine.Aggr.FixedDispatch.leaf,
  ``Refine.Aggr.FixedDispatch.recursive,
  ``Refine.Aggr.FixedKeyDigest.eq_of_obs,
  ``Refine.Aggr.FixedBatch.entry,
  ``Refine.Aggr.FixedBatch.body,
  ``Refine.Aggr.FixedBatch.canonical_size,
  ``Refine.Aggr.FixedBatch.canonical,
  ``Refine.Aggr.FixedBatch.pinned,
  ``Refine.Aggr.FixedBatch.tableDigest_eq,
  ``Refine.Aggr.FixedBatch.extract,
  ``Refine.Aggr.FixedBatch.calculations,
  ``Refine.Aggr.FixedMaps.circuit,
  ``Refine.Aggr.FixedLookup.lookup,
  ``Refine.Aggr.FixedRomPull.result,
  ``Refine.Aggr.FixedInputs.pull,
  ``Refine.Aggr.FixedWeights.weights,
  ``Refine.Aggr.FixedPolicy.widths,
  ``Refine.Aggr.FixedPolicy.tableFacts,
  ``Refine.Aggr.FixedPolicy.extract,
  ``Refine.Aggr.FixedBudget.result,
  ``Refine.Aggr.FixedBudget.extract,
  ``Refine.Aggr.FixedLimbs.result,
  ``Refine.Aggr.FixedPrep.result,
  ``Refine.Aggr.FixedPinRows.result,
  ``Refine.Aggr.FixedPinLoop.result,
  ``Refine.Aggr.FixedChallenge.transcript,
  ``Refine.Aggr.FixedShardLoop.shards,
  ``Refine.Aggr.FixedExecution.calls,
  ``Refine.Aggr.FixedExecution.extract,
  ``Refine.Aggr.FixedPrep.merkle,
  ``Refine.Aggr.FixedActive.result,
  ``Refine.Aggr.FixedSplit.result,
  ``Refine.Aggr.FixedNode.reads,
  ``Refine.Aggr.FixedNode.circuit,
  ``Refine.Aggr.FixedMeta.read,
  ``Refine.Aggr.FixedEval.result,
  ``Refine.Aggr.FixedRoots.facts,
  ``Refine.Aggr.FixedRoots.result,
  ``Refine.Aggr.FixedFingerprint.result,
  ``Refine.Aggr.FixedLogup.result,
  ``Refine.Aggr.FixedComp.result,
  ``Refine.Aggr.FixedOodLoop.result,
  ``Refine.Aggr.FixedShard.result,
  ``Refine.Aggr.FixedVerifier.shards,
  ``Refine.Aggr.FixedVerifier.acceptance,
  ``Refine.Aggr.FixedVerifier.output,
  ``Refine.Aggr.FixedVerifier.ood,
  ``Refine.Aggr.FixedVerifier.extract,
  ``Refine.Aggr.FixedVerifier.gates,
  ``Refine.Aggr.FixedAllowed.entry_blob,
  ``Refine.Aggr.FixedEntry.result,
  ``Refine.Aggr.FixedSamples.bound,
  ``Refine.Aggr.FixedSamples.failure,
  ``Refine.Aggr.FixedSamples.twoRejected,
  ``Refine.Aggr.FixedSamples.covered_failure_le,
  ``Refine.Aggr.FixedParent.child,
  ``Refine.Aggr.FixedPair.wrap,
  ``Refine.Aggr.FixedPair.pair,
  ``Refine.Aggr.FixedPair.structural,
  ``Refine.Aggr.FixedBinding.discharge,
  ``Refine.Aggr.FixedBinding.cross,
  ``Refine.Aggr.FixedBinding.catalog,
  ``Refine.Aggr.FixedBinding.bridge,
  ``Refine.Aggr.FixedBinding.dynamic,
  ``Refine.Aggr.FixedBinding.eval,
  ``Refine.Aggr.FixedRangeEntry.output,
  ``Refine.Aggr.FixedRangeEntry.child,
  ``Refine.Aggr.FixedRangeEntry.leaf,
  ``Refine.Aggr.FixedRangeEntry.join,
  ``Refine.Aggr.FixedRangeEntry.root,
  ``Refine.Aggr.FixedParent.extract,
  ``Refine.Aggr.FixedParent.of_replay,
  ``Refine.Aggr.FixedParent.covered_miss_le,
  ``Refine.Aggr.FixedRangeLeaf.verify,
  ``Refine.Aggr.FixedRangeExecution.extract,
  ``Refine.Aggr.FixedRangeExecution.of_replay,
  ``Refine.Aggr.FixedRangeExecution.covered_miss_le,
  ``Refine.Aggr.FixedRangeTree.leaf,
  ``Refine.Aggr.FixedRangeTree.join,
  ``Refine.Aggr.FixedRangeTree.reconstruct,
  ``Refine.Aggr.FixedRangeTree.result,
  ``Refine.Aggr.FixedVerifiedNode.extract,
  ``Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_domain,
  ``Refine.Aggr.FixedChildBridge.verifyBatchBytesPinned_of_weak_log23,
  ``Refine.Aggr.FixedChildBridge.of_recursive,
  ``Refine.Aggr.FixedChildBridge.of_leaf,
  ``Refine.Aggr.FixedChildBridge.verifiedNode_of_recursive_and_rom,
  ``Refine.Aggr.FixedChildBridge.not_accepts_of_oracle_root_mismatch,
  ``Refine.Aggr.FixedTraversal.checkStaticPolicy_spec,
  ``Refine.Aggr.FixedTraversal.extract_range,
  ``Refine.Aggr.FixedTraversal.rangeRoot_collapse,
  ``Refine.Aggr.FixedTraversal.extract_tree,
  ``Refine.Aggr.FixedTraversal.rangeClosed_of_obs,
  ``Refine.Aggr.FixedTraversal.treeClosed_of_obs,
  ``Refine.Aggr.FixedTraversal.not_treeClosed_zero,
  ``Refine.Aggr.FixedTraversal.not_treeClosed_missing,
  ``Refine.Aggr.FixedTraversal.not_treeClosed_digest_mismatch,
  ``Refine.Aggr.FixedDynamicBridge.dynamicLink_isolate_of_policy,
  ``Refine.Aggr.FixedDynamicBridge.dynamicLink_someBridge_upgrade,
  ``Refine.Aggr.FixedDynamicBridge.externalLink_does_not_establish_statement,
  ``Refine.Aggr.FixedDynamicBridge.whole_pair_extract_gates,
  ``Refine.Aggr.FixedDynamicBridge.pairContextBase_does_not_determine_body,
  ``Refine.Aggr.FixedTraversalControls.not_treeClosed_of_rangeInterior_shape,
  ``Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonRange_shape,
  ``Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_nonAdjacent_join,
  ``Refine.Aggr.FixedTraversalControls.not_rangeClosed_of_inverted_interval_noCollision,
  ``Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_isVmNode,
  ``Refine.Aggr.FixedTraversalControls.not_leafChildGates_of_isAggrNode,
  ``Refine.Aggr.FixedTraversalControls.not_recursiveChildGates_of_vmClaimsFor,
  ``Refine.Aggr.FixedTraversalControls.slotClosed_recursive_missing_child_implies_key_collision,
  ``Refine.EndToEnd.CompiledIxVMFixedAggrE2E.digestCollision_of_hashCovered_collision,
  ``Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_collision_le,
  ``Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_tree_sampling_miss_le,
  ``Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_fixed_extraction_risk_le,
  ``Refine.EndToEnd.CompiledIxVMFixedAggrE2E.adaptive_experiment_fixed_risk_le,
  ``Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.observations_of_deployed_fixed_rooted,
  ``Refine.EndToEnd.CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf,
  ``Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_aggr_vset_of_treeClosed_rooted,
  ``Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_outer_aggr_of_known_target_rooted,
  ``Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields8_of_checkLinked_pinned,
  ``Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked,
  ``Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked_rooted,
  ``Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted,
  ``Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_deployed_of_checkLinked_rooted,
  ``Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_outer_aggr_of_known_target_of_checkLinked_rooted,
  ``Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked_rooted,
  ``Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked,
  ``Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked,
  ``Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked,
  ``Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked,
  ``Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked,
  ``Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked,
  ``Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked,
  ``Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked,
  ``Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_concrete_sub_one,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_compiledTrace_qrom_fullCap_sub_one,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_tiling2_one_hop_qrom_concrete,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_concrete_sub_one,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_cover,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight_fullCap_sub_one,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_eq_noChild_of_menuSize_one,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.decodeMiss_ge_of_recovered_le,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.classical_blake3_mirror_not_sufficient_for_childKnowledge,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_m_bucket_tight_barrier,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.conflict_two_bucket_half_barrier,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.single_outer_ixvm_qrom_eight,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.noChild_le,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.public_decoder,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_public,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_public,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.of_noChild,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.exact_decoder,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.Machine.minimum_cover,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.menuSize_one_iff,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.ambiguityFactor_bounds,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.ChildKnowledge.iff_of_feasible_choice,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.UniformChain.step_of_minimum_cover,
  ``Refine.EndToEnd.CompiledIxVMRecursiveQrom.eight_hop_sub_one,
  -- Compiled IxVM 124b/123b leaf & two-run headlines
  ``Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124,
  ``Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_single_run_bits_124_withCap,
  ``Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123,
  ``Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_bits_123_withCap,
  ``Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_check_no_False_VSet_bits_124,
  ``Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_checkEnv_no_False_VSet_bits_124,
  ``Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_check_no_False_VSet_bits_123,
  ``Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_driver_certified_two_run_binding_checkEnv_no_False_VSet_bits_123,
  -- Compiled IxVM in Aggregation (Tracks 1-6 + concrete CompiledLeaf / PartitionGlue sharded gluing)
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap,
  -- 3-Stage Outer STARK Compression (Transparent + ZK), EP1 Compiled Verifier, LeanTiling2V1, & CompiledLeaf
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_outer_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_tiling2_single_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_ep1_balanced_strict_tiling2_mixed_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_of_outerVerify_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_compiledLeaf_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_outer_vset_e2e_bits_123_strict_withCap,
  -- Constructive, bridge-free LeanTiling2V1 (MultiStark.StarkShrinkNarrow.recursionProgram) E2E + refinement root
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_outer_vset_e2e_bits_123_strict_withCap,
  ``Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient,
  -- 4-Stage Frontend -> IxonLite -> Compiled IxVM -> Aggregation -> Outer STARK E2E (Transparent & ZK)
  ``Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap,
  ``Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap,
  ``Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  -- Constructive Bridge-Free Multi-Hop (k-hop, 4-hop, 8-hop MAX_AIUR_HOPS = 8) LeanTiling2V1 E2E
  ``Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.ConstructiveMultiHopE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_vset_e2e_bits_123_strict_withCap,
  -- 4-Stage Constructive Bridge-Free Frontend -> LeanTiling2V1 Outer STARK E2E (Sharded & Catalog)
  ``Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap,
  ``Refine.EndToEnd.FrontendTiling2E2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  -- 3-Stage & 4-Stage Shape-17 DynamicLink (DLC) & Shape-18 Linked CheckEnv Outer STARK E2E
  ``Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  -- 4-Stage Constructive Bridge-Free Multi-Hop (8-hop) Frontend -> All 4 Shapes E2E
  ``Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  ``Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  -- 3-Stage Constructive Bridge-Free Multi-Hop (8-hop) All-Shapes E2E
  ``Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  -- Post-Quantum Standard-QRO Multi-Circuit EP1 Outer / Aggr / Frontend / All-Shapes E2E
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_mixed_strict_narrow_qrom63_5_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_outerRec_outer_mirror_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_ep1_tiling2_single_narrow_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_catalog_vset_qrom61_5_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_dynamicLink_vset_qrom61_5_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_frontend_ixvm_aggr_linkedCheckEnv_vset_qrom61_5_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap,
  -- Shipped CompressWrap & FixedHop Narrow Refinements
  ``Refine.Outer.verify_root_compressWrap_narrow_prepared_lenient,
  ``Refine.Outer.verify_root_compressWrap_narrow_prepared_strict64,
  ``Refine.Outer.outerTiling2MixedSourceObsHolds_to_compressWrap_narrow_lenient,
  ``Refine.Outer.NarrowFixedHop.tablesChecked,
  ``Refine.Outer.NarrowFixedHop.Matches.source_eq,
  ``Refine.Outer.verify_root_fixedHop_narrow_prepared_lenient,
  ``Refine.Outer.verify_root_fixedHop_narrow_prepared_strict64,
  ``Refine.Outer.verify_pinned_fixedHop_narrow_prepared_lenient,
  ``Refine.Outer.verify_pinned_fixedHop_narrow_prepared_strict64,
  ``Refine.Outer.outerTiling2MixedSourceObsHolds_to_fixedHop_root_lenient,
  -- Full-Stack Single-QRO: ShardedTopo, 4-Circuit Frontend+IxVM+Aggr+EP1, no-False, & 8-Hop QROM
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap,
  -- Concrete Non-Vacuous Shape-17 DLC Witness (FibCert / K1.fib) Closed E2E Capstones
  ``Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMDlcWitness.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_fibDlc_vset_e2e_bits_123_strict_withCap,
  -- CompressWrap Multi-Hop ("ix/compress-wrap/v1\0") Chaining & 3-/4-Stage All-Shapes E2E
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_of_hopPins,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compressWrapMultiHopMirror_chain_pinnedWeak_of_fuel64,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_compressWrap_8hop_transparent_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  -- Shipped CompressWrap & FixedHop Multi-Hop Live-Outer-Claim & 8-Hop All-Shapes E2E (P1-6)
  ``Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_outerClaimOkTiling2Checked_multihop_chain_sound,
  ``Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_threeStage_heterogeneous_conclusion,
  ``Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_liveOuterClaim_of_fourStage_heterogeneous_conclusion,
  ``Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e,
  ``Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e,
  ``Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e,
  ``Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_ixvm_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e,
  ``Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e,
  ``Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e,
  ``Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e,
  ``Refine.EndToEnd.ShippedCompressWrapMultiHopE2E.shipped_compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_ixvm_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap,
  ``Refine.EndToEnd.CompressWrapMultiHopE2E.compiled_frontend_shipped_compressWrap_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap,
  -- Shipped 1-Shard Transparent OuterCompact & Hiding --stark-zk OuterZkCompact Standard-QRO (Wave 15, P1-4)
  ``Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterCompact_single_qrom61_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom61_5_strict_withCap,
  ``Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_strict_withCap,
  -- Single-Final-Proof Outer-to-Inner Recursive Knowledge Extraction (Wave 15, P1-3a)
  ``Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_vset_no_False_e2e,
  ``Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_fixed_ixvm_aggr_vset_no_False_e2e,
  ``Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_extract_handwritten_aggr_vset_no_False_e2e,
  ``Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_8hop_extract_fixed_ixvm_aggr_vset_no_False_e2e,
  ``Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e,
  ``Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_multihop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e,
  -- Post-Quantum Standard-QRO Compiled IxVM E2E (61.5b full-cap & 64.0b ixvm-2p23)
  ``Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom61_5_strict,
  ``Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_single_run_qrom64_ixvm2p23_strict,
  ``Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_check_no_False_VSet_qrom61_5_strict,
  ``Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict,
  ``Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom61_5_strict,
  ``Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_qrom64_ixvm2p23_strict,
  ``Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom61_strict,
  ``Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom61_strict,
  ``Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict,
  ``Refine.EndToEnd.CompiledIxVMQrom.compiled_frontend_ixon_lite_ixvm_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict,
  -- Square 8 (TopoShardOrdered, BidirectionalClaim, IxVMCert, Concrete Pin Witnesses) & MultiStarkAggrPcd
  ``IxCC.AiurBackend.PartitionCoherence.partitionOrderedCoherent_of_topoOrdered,
  ``IxCC.AiurBackend.BidirectionalClaim.ix_to_aiur_bidirectional_typedCert_package_VSet,
  ``IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet,
  ``IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Slope63,
  ``IxCC.AiurBackend.ConcreteArtifactWitness.h10_ixvmC_check_no_False_collisionOnly_VSet_s6Blake3Linear,
  ``Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123,
  ``Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123,
  ``Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123,
  -- Row-11 Challenger-Buffer Bounds & ChildWeak Row-Bound Bridge (Wave 15)
  ``WireBridge.Row11.row11_and_restDerivedBQ_weak_of_root_wireSizes,
  ``WireBridge.Row11.verifyBatchBytesPinnedWeak_of_childAccepted_rowBound,
  -- Frontend -> IxonLite -> Compiled IxVM E2E
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124,
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap,
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123,
  ``IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap,
  -- Outer EP1 Compiled Verifier, Unconditional 64.0b BatchLogDegLE 23 Gate, & LeanTiling2V1 base headlines
  ``Ix.Cert.MultiStark.OuterCompiled.verifyEp1BalancedCompiled_sound_bits_124_ep1,
  ``Ix.Cert.MultiStark.BatchLogDeg23.verifyBatchBytesPinnedLogDeg23_sound,
  ``Ix.Cert.MultiStark.BatchLogDeg23.ixVm2p23_4096sh_logDeg23_fixedKeygenBase_stdQro64_uncond,
  ``Ix.Cert.ProgramBridge.outerVerify_tiling2Single_sound_of_outerVerify,
  ``Ix.Cert.ProgramBridge.outerVerify_tiling2Mixed_sound_of_outerCompactStrict,
  -- Shipped Per-Chip IxVM-C End-to-End Capstones (`IX-1` / `IX-6` / `IX-2` / `IX-4` / `IX-5`)
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_handwritten_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_catalog_vset_e2e_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_shipped_1hop_extract_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMQrom.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip,
  ``Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_8hop_shippedOuter_heterogeneous_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip,
  -- Live Rotated Stage 2 Pin Parity & Kernel-Checked Non-Vacuity Witnesses (All 35 Families)
  ``Refine.EndToEnd.NonVacuityWitnesses.liveIxvmCPinConstants_parity_ok,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_livePinParity_and_sq8ConcreteArtifactWitness,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_certifiedBindings22_subset_and_compiledIxVM128,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_compiledIxVMAggrE2E_rootLinked_and_handwrittenAggrPcd,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_compiledIxVMOuterE2E_and_outerRefinements,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_frontendEndToEnd_outer_tiling2_multiHop,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_constructiveMultiHop_and_allShapes,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_compressWrap_and_shippedMultiHop_with_keyRowWeightsMirrorOk,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_dlcOuterE2E_and_fibDlcWitness,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_outerExtract_finding49_keyAndPinBinding,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_qrom_stack_and_batchLogDeg23,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_stream_and_extraction_controls,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_child_controls,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_shard_controls,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_parent_controls,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_fixed_range_controls,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_wave4_fixed_traversal_and_stream_controls,
  ``Refine.EndToEnd.NonVacuityWitnesses.nonempty_sq8Coherence_bidirectionalClaim_and_row11
]

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/compiled-ixvm-e2e-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (its lines, each followed by a newline). -/
def pinnedDigest : String := "19cfcd1025096afc622f5944ab91e7d352967a76e6599734b931c129610d1c4a"

open Lean Elab Command in
elab "#check_roots_axioms" : command => do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for r in roots do
    let axs ← Lean.collectAxioms r
    for a in axs do
      unless allowed.contains a do
        throwError "unexpected axiom {a} in {r} (axioms: {axs.toList})"

#check_roots_axioms

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IX_COMPILED_IXVM_E2E_CLOSURE_MANIFEST_WRITE"

#check_closure_manifest

end Refine.EndToEnd.CompiledIxVMClosureManifest
