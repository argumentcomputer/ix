import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Audit.ClosureManifest
import Ix.Cert.V7.Params
import Ix.Cert.MultiStark.V7PureVerifierSound
import Ix.Cert.Whir.BoundVerifierSound
import Ix.Cert.Whir.SingleDigestHost
import Ix.Cert.Whir.SingleDigestDirect
import Ix.Cert.Whir.SingleDigestTranscript
import Ix.Cert.Whir.SingleDigestBatch
import Ix.Cert.Whir.SingleDigestKeys
import Ix.Cert.Whir.SingleDigestQueries
import Ix.Cert.Whir.SingleDigestHostExecution
import Ix.Cert.Whir.SingleDigestAuditHost
import Ix.Cert.Whir.SingleDigestWhirHost
import Ix.Cert.Whir.SingleDigestDomain
import Ix.Cert.Whir.SingleDigestRoutes
import Ix.Cert.Whir.SingleDigestRecording
import Ix.Cert.V7.ProfileAgreement
import Ix.Cert.Whir.V7Pinned
import Ix.Cert.Aggr.AggregationV7Sound
import Ix.Cert.Aggr.RelativizedQrom
import Ix.Cert.Aggr.V7OuterQromCapstone
import Ix.Cert.MultiStark.OuterZkCompiled
import Ix.Cert.Frontend.VerifyElabSound
import Ix.HostAdmission.VerifyHostSound
import Ix.Cert.CompileWritten
import Ix.Compile.SourceContract.SemanticPresence
import CryptixProofs.CertiWHIR.P3.WhirExt5Sound

/-! # Definitional Closure Manifest of the Ix Release `0.6` Headline Theorem Stack

Pins the kernel-level definitional closure of the active Release `0.6` ("Bourbaki")
headline soundness and HVZK theorems across:
* `Ix.Cert.V7.Params`: locked Pure Protocol `v7` (`CDHZ25`, `Fp^5`, `BLAKE2b-512`) parameter
  floors and strict policy controls;
* `Ix.Cert.MultiStark.V7PureVerifierSound`: executed pure-Lean Protocol `v7` (`F9 00`) and
  `v7-zk` (`F9 02`) verifier guards, the contractive multi-arity component bound,
  and shipped unindexed-leaf `Salt64` ROM HVZK;
* `Ix.Cert.Whir.SingleDigestHost` and `Ix.Cert.Whir.V7Pinned` connect the
  full-width public inputs to the verifier and the conditional ROM execution
  through the first three opening commitments at PC 8556. The direct modes use the same
  oracle for key decoding, openings and per-shard checks. The direct
  online decision uses fewer than 2^40 calls in either mode.
  The B2M16 host queries have separate exact counts. The online WHIR verifier
  uses at most 50,930 queries, plus one for the fixed route.
  For any finite family of requests, all possible query paths and extra caller
  addresses fit one finite domain. A bounded adaptive selection uses the same
  table as the selected verifier. These are deterministic statements.
  With one 512-bit answer per query, the recording reduction charges the verifier
  cap and preserves the selected outcome. Bounding the recorded event remains open.
  The outer AIR and WHIR transcripts use one execution. The existing vector-valued
  probability bounds concern a different experiment.
* `Ix.Cert.Whir.BoundVerifierSound` & `CryptixProofs.CertiWHIR.P3.WhirExt5Sound`: executed
  Option D2 `CertiWHIR v2` (`F9 04` / `F9 05`) bound verifier soundness, all-9-config
  `checkDagPushSafe` + `safe256` schedule soundness, `Hop 2.5` `innerClaimDigest` binding,
  live `m_4 = 23` QROM-128 forgery bounds, and `hwLo`-free unindexed-leaf ROM HVZK;
* `Ix.Cert.Aggr.AggregationV7Sound`: Pure Protocol `v7` 21-shape (`0..20`) aggregation and
  `k = 4` QuadJoin soundness;
* `Ix.Cert.Aggr.RelativizedQrom` & `Ix.Cert.Aggr.V7OuterQromCapstone`: static `FixedRootCircuit`
  AST/shape compatibility, executed Pure `v7` / `v7-zk` and Option D2 `CertiWHIR v2` capstones,
  and adaptive multi-hop QROM lifting;
* `Ix.Cert.MultiStark.OuterZkCompiled`: genuine `Fp5Model + Salt64 + Digest64` Protocol `v7-zk`
  and Option D2 `WHIR-ZK` ROM HVZK guarantee and fail-closed Mode `0x03` profile controls;
* `Ix.Cert.Frontend.VerifyElabSound`: `VerifyElabV1` Pollack Defenses 1–5 soundness and
  negative controls;
* `Ix.HostAdmission.Theorems` & `Ix.HostAdmission.VerifyHostSound`: trust-anchor role pinning
  and executed `ixck verify-host` (`replayPure`) exit-0 soundness;
* `Ix.Cert.CompileWritten`: live default `ix compile` written-bytes and wire-decoded closure
  soundness.
* `Ix.Compile.SemanticPresence` proves that the shared-expression scan agrees
  with its structural specification, including arbitrary memo bucket collisions.

Also verifies via `#guard_module_axioms` that every safe declaration in the core Release `0.6`
theorem modules depends solely on `[propext, Classical.choice, Quot.sound]`.

Updating (only with a reviewed change to Release `0.6` theorem statements): build with
`IX_RELEASE06_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/release-06-closure-manifest.txt`,
update `pinnedDigest` below with the reported SHA-256 digest, and commit both.
-/

#guard_module_axioms
  Ix.Cert.V7.Params
  Ix.Cert.MultiStark.V7PureVerifierSound.KeyDecode
  Ix.Cert.MultiStark.V7PureVerifierSound.Preamble
  Ix.Cert.MultiStark.V7PureVerifierSound.EnvelopeAndHvzk
  Ix.Cert.MultiStark.V7PureVerifierSound.QromSound
  Ix.Cert.Whir.BoundVerifierSound
  Ix.Cert.Whir.SingleDigest
  Ix.Cert.Whir.SingleDigestFixed
  Ix.Cert.Whir.SingleDigestB2M16
  Ix.Cert.Whir.SingleDigestHost
  Ix.Cert.Whir.SingleDigestDirect
  Ix.Cert.Whir.SingleDigestTranscript
  Ix.Cert.Whir.SingleDigestBatch
  Ix.Cert.Whir.SingleDigestFri
  Ix.Cert.Whir.SingleDigestOpenings
  Ix.Cert.Whir.SingleDigestFootprint
  Ix.Cert.Whir.SingleDigestQueries
  Ix.Cert.Whir.SingleDigestKeys
  Ix.Cert.Whir.SingleDigestChallenger
  Ix.Cert.Whir.SingleDigestReplay
  Ix.Cert.Whir.SingleDigestAudit
  Ix.Cert.Whir.SingleDigestAuditControls
  Ix.Cert.Whir.SingleDigestTail
  Ix.Cert.Whir.SingleDigestAuditBudget
  Ix.Cert.Whir.SingleDigestExecution
  Ix.Cert.Whir.SingleDigestAuditLimits
  Ix.Cert.Whir.SingleDigestHostFootprint
  Ix.Cert.Whir.SingleDigestHostExecution
  Ix.Cert.Whir.SingleDigestAuditOnline
  Ix.Cert.Whir.SingleDigestAuditHost
  Ix.Cert.Whir.SingleDigestWhirProgram
  Ix.Cert.Whir.SingleDigestWhirSteps
  Ix.Cert.Whir.SingleDigestWhirCore
  Ix.Cert.Whir.SingleDigestWhirLayers
  Ix.Cert.Whir.SingleDigestWhirAir
  Ix.Cert.Whir.SingleDigestWhirBound
  Ix.Cert.Whir.SingleDigestWhirEnvelope
  Ix.Cert.Whir.SingleDigestWhirHost
  Ix.Cert.Whir.SingleDigestDomain
  Ix.Cert.Whir.SingleDigestRoutes
  Ix.Cert.Whir.SingleDigestRecording
  Ix.Cert.V7.ProfileAgreement
  Ix.Cert.Whir.V7Circuit
  Ix.Cert.Whir.V7System
  Ix.Cert.Whir.V7Pinned
  Ix.Cert.Aggr.AggregationV7Sound
  Ix.Cert.Aggr.RelativizedQrom
  Ix.Cert.Aggr.V7OuterQromCapstone
  Ix.Cert.MultiStark.OuterZkCompiled
  Ix.Cert.Frontend.VerifyElabSound
  Ix.HostAdmission.VerifyHostSound
  Ix.Cert.CompileWritten.LawfulAndMeta
  Ix.Cert.CompileWritten.ExtendsAndWireEq
  Ix.Cert.CompileWritten.FinalizeAndLive
  Ix.Compile.SourceContract.SemanticPresence

namespace Ix.Cert.Release06ClosureManifest

def roots : Array Lean.Name := #[
  -- Pure Protocol `v7` parameter floor and policy controls (`Ix.Cert.V7.Params`)
  ``Ix.Cert.V7.locked_presets_meet_cdhz25_floor,
  ``Ix.Cert.V7.retired_mla1_rejected_and_lb4_contractive_admitted,
  ``Ix.Cert.V7.inner_lb3_high_arity_cdhz25_controls,
  ``Ix.Cert.V7.legacy_v7_queries_rejected,
  ``Ix.Cert.V7.batch_shard_bounds,
  ``Ix.Cert.V7.cdhz25_strict_policy_controls,

  -- Executed Pure Protocol `v7` / `v7-zk` verifier soundness and HVZK (`Ix.Cert.MultiStark.V7PureVerifierSound`)
  ``Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7KeyWith_sound_guards,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.decodeV7ZkKeyWith_sound_guards,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_sound,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_sound_guards,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_sound_guards,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7EnvelopeBytes_sound_guards,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.verifyV7ZkEnvelopeBytes_sound_guards,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_within_v7BatchBounds,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.v7BatchPreambleOkWith_rectBudget,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7Bytes_qrom128_multi_conditional_uncond,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_unindexed_hvzk_salt64,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb3_unindexed_hvzk_salt64,
  ``Ix.Cert.MultiStark.V7PureVerifierSound.verifyProtocolV7ZkBytes_lb4_ep1_unindexed_hvzk_salt64,

  -- Executed Option D2 `CertiWHIR v2` bound verifier soundness, HVZK & schedule (`Ix.Cert.Whir.BoundVerifierSound`)
  ``Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_phaseTableWellFormed,
  ``Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_dagPushSafe,
  ``Ix.Cert.Whir.BoundVerifierSound.all_prodWhirVerConfigs_safe256_schedule_sound,
  ``Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_transparent_sound,
  ``Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_transparent_implies_hop3,
  ``Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_sound,
  ``Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_hvzk,
  ``Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_zk_msbZero_hvzk,
  ``Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2With_qrom_bridge_zk_implies_hop3,
  ``Ix.Cert.Whir.BoundVerifierSound.verifyBoundWhirEnvelopeV2Bytes_hop25_binds_innerClaimDigest,

  -- Pure Protocol `v7` 21-shape (`0..20`) aggregation and QuadJoin soundness (`Ix.Cert.Aggr.AggregationV7Sound`)
  ``Ix.Cert.Aggr.aggregationV7_ast_shape_dispatch_ok,
  ``Ix.Cert.Aggr.aggregateV7Program_ast_pinned,
  ``Ix.Cert.Aggr.aggregateV7Program_no_blake3,
  ``Ix.Cert.Aggr.quadJoin_sound_19,
  ``Ix.Cert.Aggr.quadJoin_sound_20,
  ``Ix.Cert.Aggr.acceptedAggrTreeV7_sound,
  ``Ix.Cert.Aggr.acceptedAggrTreeV7_checkEnv_sound,
  ``Ix.Cert.Aggr.acceptedAggrTreeV7_linked_checkEnv_sound,
  ``Ix.Cert.Aggr.acceptedAggrTreeV7_catalog_sound,
  ``Ix.Cert.Aggr.acceptedAggrTreeV7_dynamicLink_sound,
  ``Ix.Cert.Aggr.acceptedAggrTreeV7_range_contiguity_sound,
  ``Ix.Cert.Aggr.acceptedAggrTreeV7_checkEnv_treeOrder,
  ``Ix.Cert.Aggr.acceptedAggrTreeV7_quadJoin_nonvacuous,

  -- Executed Pure `v7` / Option D2 capstones & adaptive QROM (`Ix.Cert.Aggr.RelativizedQrom`, `V7OuterQromCapstone`)
  ``Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true,
  ``Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_specs,
  ``Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128,
  ``Ix.Cert.Aggr.RelativizedQrom.verifyV7Envelope_qrom128_capstone,
  ``Ix.Cert.Aggr.RelativizedQrom.verifyV7ZkEnvelope_hvzk_capstone,
  ``Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_transparent_qrom128_capstone,
  ``Ix.Cert.Aggr.RelativizedQrom.verifyBoundWhirV2_zk_qrom128_hvzk_capstone,
  ``Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_conditional,

  -- Genuine Protocol `v7-zk` & Option D2 `WHIR-ZK` ROM HVZK and Mode `0x03` controls (`Ix.Cert.MultiStark.OuterZkCompiled`)
  ``Ix.Cert.MultiStark.OuterZkCompiled.v7ZkRomHvzkGuarantee_holds,
  ``Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2_profile_closed_ep1,
  ``Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2Profile_rejects_unpinned,
  ``Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2Profile_rejects_wrong_vk,
  ``Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2FastLb5Compiled_sound_pinnedVk_discharged,
  ``Ix.Cert.MultiStark.OuterZkCompiled.verifyEp1ClaimTiling2ZkCompiled_sound_pinnedVk_discharged,

  -- Frontend elaboration `VerifyElabV1` soundness & negative controls (`Ix.Cert.Frontend.VerifyElabSound`)
  ``Ix.Cert.Frontend.verifyStandaloneElabV1_sound,
  ``Ix.Cert.Frontend.verifyElabProof_e2e_sound,
  ``Ix.Cert.Frontend.verifyPairedElabV1Pinned_sound,
  ``Ix.Cert.Frontend.verifyStandaloneElabV1_rejects_exportsAddr,
  ``Ix.Cert.Frontend.verifyPairedElabV1_rejects_unpinned,
  ``Ix.Cert.Frontend.verifyPairedElabV1_rejects_conditional_assumptions,
  ``Ix.Cert.Frontend.verifyPairedElabV1_rejects_bindingAssumed,

  -- Host admission trust-anchor pinning & executed `ixck verify-host` replay (`Ix.HostAdmission.VerifyHostSound`)
  ``Ix.HostAdmission.certify_pinned_trustAnchors,
  ``Ix.HostAdmission.V2.verifyAddressed_trustAnchors_sound,
  ``Ix.HostAdmission.VerifyHostSound.replayPure_zero_sound,

  -- Live default `ix compile` written-bytes & wire-decoded closure (`Ix.Cert.CompileWritten`)
  ``Ix.Cert.compileWritten_sound_live,
  ``Ix.Cert.compileWritten_sound_checked,
  ``Ix.Cert.envWireEqB_sound,

  -- `CertiWHIR` Option D2 Hop-4 `m = 23` QROM-128 & `hwLo`-free HVZK + Hop-3 QROM-128 (`CryptixProofs.CertiWHIR.P3.WhirExt5Sound`)
  ``Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_transparent_128,
  ``Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_transparent_128,
  ``Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_v7J_m23_zk_with_weight_128,
  ``Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop4_cdhz25_m23_zk_with_weight_128,
  ``Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_v7J_m23,
  ``Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_whir_zk_with_weight_unindexed_hvzk_hop4_cdhz25_m23,
  ``Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_1sh_128,
  ``Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_128,
  ``Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_5sh_b4_128,
  ``Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_128,
  ``Cryptix.CertiWHIR.P3.WhirExt5Sound.exec_qrom_soundness_hop3_v7J_8sh_b4_128,

  -- Semantic markers in shared input terms, including memo bucket collisions.
  ``Ix.Compile.SemanticPresence.go_result,
  ``Ix.Compile.SemanticPresence.runWith_eq_spec,
  ``Ix.Compile.SemanticPresence.run_eq_spec,

  -- Single-digest execution equality and deterministic Hop 3 refinement.
  -- The adaptive error bound for this oracle remains a separate obligation.
  ``Ix.Cert.Whir.SingleDigest.query_eq_iff,
  ``Ix.Cert.Whir.SingleDigest.whir_concrete,
  ``Ix.Cert.Whir.SingleDigest.verify_concrete,
  ``Ix.Cert.Whir.SingleDigest.accepted,
  ``Ix.Cert.Whir.SingleDigest.fixed_concrete,
  ``Ix.Cert.Whir.SingleDigest.accepted_fixed,
  ``Ix.Cert.Whir.SingleDigest.leafInput_ne_query,
  ``Ix.Cert.Whir.SingleDigest.nodeInput_ne_query,
  ``Ix.Cert.Whir.SingleDigest.address_concrete,
  ``Ix.Cert.Whir.SingleDigest.vmWire_concrete,
  ``Ix.Cert.Whir.SingleDigest.vmWire_claim,
  ``Ix.Cert.Whir.SingleDigest.aggregate_concrete,
  ``Ix.Cert.Whir.SingleDigest.accepted_aggregate,
  ``Ix.Cert.Whir.V7Pinned.accepted_pinned,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.ClaimAcc.exec_accumulate,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.claim_payload,
  ``Ix.Cert.Whir.SingleDigest.rounds,
  ``Ix.Cert.Whir.SingleDigest.accepted_transcript,
  ``Ix.Cert.Whir.SingleDigest.installed_transcript,
  ``Ix.Cert.Whir.SingleDigest.aggregate_transcript,
  ``Ix.Cert.Whir.SingleDigest.Direct.verify_concrete,
  ``Ix.Cert.Whir.SingleDigest.Direct.installed,
  ``Ix.Cert.Whir.SingleDigest.Direct.key_concrete,
  ``Ix.Cert.Whir.SingleDigest.Direct.zkKey_concrete,
  ``Ix.Cert.Whir.SingleDigest.Direct.authKey_concrete,
  ``Ix.Cert.Whir.SingleDigest.Direct.accepted,
  ``Ix.Cert.Whir.SingleDigest.Direct.accepted_vm,
  ``Ix.Cert.Whir.SingleDigest.Direct.accepted_aggregate,
  ``Ix.Cert.Whir.SingleDigest.Direct.accepted_floor,
  ``Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch,
  ``Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.shard_start,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.ShardStart.observe_shard,
  ``Ix.Cert.V7.ProfileAgreement.floor,
  ``Ix.Cert.V7.ProfileAgreement.presets,
  ``Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent,
  ``Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding,
  ``Ix.Cert.Whir.SingleDigest.Footprint.pruned_footprint,
  ``Ix.Cert.Whir.SingleDigest.Footprint.hiding_footprint,
  ``Ix.Cert.Whir.SingleDigest.Footprint.run_opening,
  ``Ix.Cert.Whir.SingleDigest.Footprint.opening_footprint,
  ``Ix.Cert.Whir.SingleDigest.Footprint.transparent_header,
  ``Ix.Cert.Whir.SingleDigest.Footprint.hiding_header,
  ``Ix.Cert.Whir.SingleDigest.Footprint.authenticated_key,
  ``Ix.Cert.Whir.SingleDigest.Footprint.transparent_join,
  ``Ix.Cert.Whir.SingleDigest.Footprint.hiding_join,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.active_map,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.stage_two,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.alpha,
  ``Ix.Cert.Whir.SingleDigest.Footprint.zero_difficulty,
  ``Ix.Cert.Whir.SingleDigest.Footprint.positive_difficulty_buffered,
  ``Ix.Cert.Whir.SingleDigest.Footprint.transcript_zero,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Tail.transcript_tail_exact,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Tail.v7_tail_controls,
  ``Ix.Cert.Whir.SingleDigest.Footprint.covers_check,
  ``Ix.Cert.Whir.SingleDigest.Footprint.covers_checkZk,
  ``Ix.Cert.Whir.SingleDigest.Footprint.bound_check,
  ``Ix.Cert.Whir.SingleDigest.Footprint.bound_checkZk,
  ``Ix.Cert.Whir.SingleDigest.Footprint.transparent_execution,
  ``Ix.Cert.Whir.SingleDigest.Footprint.hiding_execution,
  ``Ix.Cert.Whir.SingleDigest.Footprint.bounded_execution,
  ``Ix.Cert.Whir.SingleDigest.Footprint.installed_execution,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Limits.accepted_cost,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Limits.presets,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Limits.uniform_execution,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Limits.installed_uniform,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Host.vm_footprint,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_footprint,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_addresses,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Host.no_legacy_vm,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Host.vm_wire_digest,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Host.aggregate_wire_digests,
  ``Ix.Cert.Whir.SingleDigest.Footprint.vm_execution,
  ``Ix.Cert.Whir.SingleDigest.Footprint.aggregate_execution,
  ``Ix.Cert.Whir.SingleDigest.Footprint.installed_vm,
  ``Ix.Cert.Whir.SingleDigest.Footprint.installed_aggregate,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.zeta_payload,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.Zeta.agrees,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.point_checks,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.PointCheck.accepted,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.schedules,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.call_limit,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.verify_footprint,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_footprint,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.route_limits,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.aggregate_recorded,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.installed_aggregate,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_verify,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_verify,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_installed,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.verify_calls,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.bound_aggregate,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.run_aggregate_installed,
  ``Ix.Cert.Whir.SingleDigest.Footprint.WHIR.aggregate_calls,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Online.job_iff,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Online.uniform,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Online.installed,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Online.recorded,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Online.success_log,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Online.bound_vm,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_vm,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Online.bound_aggregate,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Online.installed_aggregate,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Online.aggregate_trace,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.BatchCom.first_batch,
  ``Cryptix.CertiWHIR.Exec.Hop3Rom.ProductionRom.batch_commits,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Domain.inputs_finite,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Domain.inputs_bound,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_lift,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_bound,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Domain.onSite_calls,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Domain.site_card,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Domain.extend_table,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Domain.adaptive_pair,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Domain.check_installed,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Domain.check_calls,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.job_run,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.job_installed,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.range_iff,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.address_eq,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.lift_check,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.check_calls,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.extend,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.cap_upper,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.site_card,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_run,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_installed,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.select_bound,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.choose_run,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Routes.choose_bound,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Recording.perm_zero,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_run,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_installed,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_on_table,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Recording.invalid_installed,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Recording.has_extension,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Recording.program_bound,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Recording.recorded_replay,
  ``Ix.Cert.Whir.SingleDigest.Footprint.Recording.recording_bound
]

/-- The committed text of the manifest, relative to the repository root. -/
def manifestPath : System.FilePath := "Tests/Fixtures/release-06-closure-manifest.txt"

/-- The SHA-256 digest of the manifest's text (its lines, each followed by a newline).
Regenerate with `IX_RELEASE06_CLOSURE_MANIFEST_WRITE=Tests/Fixtures/release-06-closure-manifest.txt`. -/
def pinnedDigest : String := "817ecb977b77e12e857f57a1f0feaffadeac8be469802a935cc09876b4a70684"

open Lean Elab Command in
elab "#check_closure_manifest" : command =>
  Ix.Kernel.Audit.ClosureManifest.checkClosureManifest
    roots manifestPath pinnedDigest "IX_RELEASE06_CLOSURE_MANIFEST_WRITE"

-- Verify every pinned root resolves to a theorem in the compiled environment.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for r in roots do
    unless (env.find? r).any (· matches .thmInfo _) do
      throwError "Release06ClosureManifest root is missing or not a theorem: {r}"

#check_closure_manifest

end Ix.Cert.Release06ClosureManifest
