import Ix.Cert.Aggr.FixedCheckM
import Ix.Cert.Aggr.RelativizedRomSetup
import IxCCAiur.Compression.Refine.EndToEnd.OuterRelExtract
import IxCCAiur.Compression.Refine.EndToEnd.MultiHopRelExtract
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterEp1Claim
import IxCCAiur.Compression.Oracle.CallsLogMulti
import IxCCAiur.Compression.Oracle.RefG.NarrowCompressWrapG
import IxCCAiur.Compression.Oracle.RefG.NarrowFixedHopG

set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 300

/-! # Post-Setup Relativized-ROM EP1 Claim Extraction (`Refine.EndToEnd.OuterRelEp1Claim`)

Combines:
- the concrete sequential weak pinned verifier `Ix.Cert.Aggr.FixedCheckM.fixedCheckWeakM` /
  `twoKeyEntryRecSystemWeakM` (eliminating the existential inner verifiers `(vA, vV)`),
- the setup-log-prefix-guarded interface `Ix.Cert.Aggr.RelativizedRomSetup.RelativizedAfter`
  (guarding child verification by `Outcome setup [] k l₀` and `l₀ <+: l`),
- the unified 1-hop (`Refine.EndToEnd.OuterRelExtract`) and `(m + 1)`-hop
  (`Refine.EndToEnd.MultiHopRelExtract`) relativized-ROM recursion engines (eliminating
  `Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter`, with no depth, branching-factor, or node-count
  blowup), and
- the claim-binding, key-pinning standalone Endpoint 1 verifiers and bridges of
  `Refine.EndToEnd.CompiledIxVMOuterEp1Claim` (`verifyEp1ClaimCompactPinned`,
  `verifyEp1ClaimBalancedPinned`, `verifyEp1ClaimTiling2CompactPinned`, and
  `verifyEp1ClaimTiling2BalancedPinned`).

## Why `OuterRelExtract` and `MultiHopRelExtract` Left `(vA, vV)` and `Relativized` Unguarded

`OuterRelExtract` and `MultiHopRelExtract` invoke
`Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak_sim_knowledge_bits_123`, which existentially
quantifies `(vA, vV)` from CertiFRI's
`verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`, and they
use `RelativizedRom.Relativized` without a setup-log prefix guard `l₀ <+: l`. Because an in-circuit
recursive verifier does not re-hash the fixed traces `TA` and `TV`, those Merkle-root queries live
in the setup log `l₀` produced by `twoKeySetup` (and `midHopsSetup` for intermediate hops) rather
than inside per-child `calls` tables.

This module replaces both:
1. `(vA, vV)` are fixed directly to `FixedCheckM.fixedCheckWeakM` via
   `computesByteVerifier_fixedCheckWeakM`, `fixedCheckWeakM_sim_tight`,
   `twoKeyWeakM_simKnowledgeSoundLoad`, and `twoKeyEntryRecSystemWeakM` (so no existential
   `vA, vV` appears in any theorem).
2. `OuterRelativizedAfter` and `MultiHopRelativizedAfter` guard `outerStays`, `finalStays`,
   `midStays`, and `innerRel : RelativizedAfter setup _` by `Outcome setup [] k l₀` and `l₀ <+: l`,
   while providing direct adapters `of_outerRelativized`, `of_multiHopRelativized` (via
   `RelativizedAfter.of_relativized`), and `of_innerPrefix` (lifting `RelativizedAfter` from a
   prefix setup such as `twoKeySetup`).

## 4-Hop Stage-1 Pinning, Deployed Ladder Shape Alignment, and Non-Opaque `specFinal`

In `CompiledIxVMOuterEp1Claim`, the legacy `MultiHopExtractConclusion` parameterizes all 4 hops as
`Fin 4 → ShippedNarrowHop` (`stage1Pinning = false`) and existentially hides `pkg.spec`, while its
deployed-shape model (`DeployedTiling2MidHops`, `DeployedTiling2TerminalAligned`,
`Ep1Tiling2DeployedShapeMatches`) matches `tools/ep1-tiling2/outer-meta.json` directly: wide
`CompressWrap` hop 1 (`ShippedSegPinnedHop`, `SegOuterLink`, `stage1Pinning = true`,
`tiling2_claim_shape = null`, channel `1`, `entry_fn_index = 0`) + chunked `FixedHop` hops 2–3
(`ShippedMixedStrictPinnedHop`, `stage1Pinning = true`, `shard_width = 12`, channels `2^34 + 1`,
`2^35 + 1`) + width-20 transparent terminal `FixedHop` hop 4 (`stage1Pinning = false`,
`"compact-lb5"` or `"balanced-lb5"`, `logBlowup = 5`, supporting both
`ShippedMixedStrictTransparentHop` and `ShippedSingleTransparentHop` with `balance = false` via
`ep1Tiling2OuterClaims_liveClaimHolds_mixed` and `ep1Tiling2OuterClaims_liveClaimHolds_single`).
Here, the general 4-hop `lean-tiling2-v1` theorems remain parametric over `mid : Fin 3 →
MidHopPinnedSpec` (`stage1Pinning = true`, `logBlowup = 4`, strong `fixedCheckOf` verifiers), and
the deployed-shape corollaries instantiate `mid := deployed.toMid` directly on
`deployed : DeployedTiling2MidHops` with `DeployedTiling2TerminalAligned` so no 4-hop shape gap
survives; both instantiate `multiHop_relativizedAfter_extract_of_bounds` directly on the concrete
`(outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt ...` so `specFinal` is not opaque and
the frame-level strict `verifyCompactSingleBytesOf` predicate binds `claimBytes` and `compactBytes`
directly.

## Remaining Explicit Trust Boundaries

- **`OuterRelativizedAfter` / `MultiHopRelativizedAfter` remain explicit hypotheses:** specifically
  `outerStays` / `midStays` / `finalStays` and `innerRel : RelativizedAfter setup _` (and the
  oracle-consistent call-table predicate `ValidTreeOracleConsistent` / logged-call predicate
  `ValidTreeCallsLogged`) stay explicit until an oracle-parametric verifier bridge discharges them
  against the executed recursive verifier circuits.
- **Outer and intermediate verifier computations:** `vO` (for `fixedSingleCheckOf`) and `vmMid`
  (for strong multi-arity `fixedCheckOf` at `lb = 4`) still come from CertiFRI's existing
  single-outer and `MultiAritySim` soundness theorems; only the inner two-key weak verifiers
  `(vA, vV)` are specialized to the concrete `FixedCheckM.fixedCheckWeakM`.
- **Concrete oracle vs. ROM oracle, key/circuit links, and claim policy:** `verifyEp1Claim*Pinned`
  executes against the concrete `keyedDigest`. The frame-acceptance facts hold unconditionally for
  the executed verifier; the extraction bounds remain conditional on the explicit `OuterLink` /
  `ShippedMixedStrictTransparentHop` / `ShippedSingleTransparentHop`, `MidHopPinnedSpec`,
  `PinnedMidKeysBindPins`, `Ep1Tiling2TerminalRootSpec`, `StaticPolicy`, `DigestLink`,
  `InnerAggrKeyBound`, `frontAutoCertified`, `linkTypedWithEnv`, and `buildFromExportPerChip`
  hypotheses.

All declarations list their type and hypothesis binders explicitly (no section `variable`s).
-/

namespace Refine.EndToEnd.OuterRelEp1Claim

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.Encoding (keyedDigest)
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak (fixedCheckWeakOf)
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Ep1Claim
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Pinned (aiurProfile proofMessagesBytes)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement (packDigest8V05)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr (ixAggrEntry)
open Ix.Cert.Aggr.Recursion hiding Relativized
open Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.EntryGatedWeak
  (twoKeyEntryRecSystemWeak twoKeyLogInvalidAcceptedWeak_of_entryWeak_outcome
   twoKeyWeak_sim_setup_bits_123_of_tight)
open Ix.Cert.Aggr.FixedCheckM
  (fixedCheckWeakM computesByteVerifier_fixedCheckWeakM twoKeyVerifierWeakM
   twoKeyEntryRecSystemWeakM twoKeyEntryRecSystemWeakM_queries
   fixedCheckWeakM_sim_tight twoKeyWeakM_simKnowledgeSoundLoad)
open Ix.Cert.Aggr.RelativizedRom
  (BadLog SimKnowledgeSoundLoad RelativizedValid Relativized
   ValidTreeOracleConsistent ValidTreeCallsLogged resolveTree
   outcome_resolveWith prob_resolveWith_fst prob_unlogged_digest_le)
open Ix.Cert.Aggr.RelativizedRomSetup
  (RelativizedAfter experimentAfter experimentAfter_const outcome_experimentAfter
   all_relativizedValid_after_of_not_badLog)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontAutoCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (rootChecksFields16B)
open Refine.Outer
  (OuterMirrorLenientHolds outerVerify_source_sound_closed)
open Refine.Aggr.FixedTraversal (StaticPolicy)
open Refine.EndToEnd.CompiledIxVMAggrE2E
  (CompiledIxVMLeafValidFullVSet CompiledIxVMVSetFullConsumerFails
   PcdCompiledLeafShardedTopoFails not_pcdCompiledLeafShardedTopoFails_of_not_fullFails
   ixvmVSetFullLeafConclusion_of_compiledConclusion VmChildStatementWithCap)
open Refine.EndToEnd.CompiledIxVMOuterE2E
  (ThreeStageOuterSpec outerTransparentImportedSpec
   jointOuterAdv jointOuterAdv_queryBound jointOuterAdv_queryCost_v6Single
   prob_bind_comm DLookupInvariant
   outerImported_tightBound_bits_124 outerLink_fixedTraceOk_of_check)
open Refine.EndToEnd.ConstructiveMultiHopE2E (compactFourHops)
open Refine.EndToEnd.CompressWrapMultiHopE2E
  (OuterTiling2CompressWrapMirrorLenientHolds
   outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
   outerTiling2SingleSourceObsHolds_to_compressWrap_lenient)
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
  (ShippedNarrowHop ShippedMixedStrictTransparentHop ShippedSingleTransparentHop)
open Refine.EndToEnd.CompiledIxVMOuterExtract
  (OuterExtractNode outerOnlyRomVerifier
   OuterCompactStepWitnessed InnerAggrKeyBound OuterExtractLeaf OuterExtractLeafValidFullVSet
   OuterInnerWitnessedRel OuterExtractedInnerFails not_outerExtractedInnerFails_of_valid
   MultiHopExtractNode
   FinalHopStepWitnessed MidHopStepWitnessed
   MultiHopExtractLeaf MultiHopWitnessedRel
   projectMultiHopInnerCh ShippedFinalOnlyLiveClaimHolds
   outer_div_bits_chain ShippedFinalHopExtractPackage shippedNarrowHop_toExtractPackage)
open Refine.EndToEnd.CompiledIxVMOuterExtractAuto
  (compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto)
open Refine.EndToEnd.AcceptedSoundFixed
  (claimArgsOf FixedInnerWitnessed FixedExecChildren fixedWeakSelector
   acceptedSound_fixed_weak acceptedSound_fixed_weak_compiledCap
   acceptedSound_aggrWitnessedRelFor_fixed_weak)
open Refine.EndToEnd.OuterRelExtract
  (outerUnifiedRomVerifier outerUnifiedRecSystem OuterRelativized
   outerUnifiedAcceptedSound_fixed_ixvm_aggr nodeAt_outerUnified_inner_iff
   twoKeyWeak_ns_add_nd_le_pow45 outer_oneShard_queries_le_pow36
   outerRelativized_honest_nonvacuous)
open Refine.EndToEnd.MultiHopRelExtract
  (finalChildNode midChildNode finalChildVerifyM midChildVerifyM
   multiHopUnifiedRomVerifier multiHopUnifiedChildren multiHopUnifiedCalls
   multiHopUnifiedRecSystem MultiHopRelativized MultiHopWitnessedRelOf
   multiHopWitnessedRelOf_aggr_iff MultiHopLiftHolds multiHop_acceptedSound_of_layers
   midHopNodeVerifier midHopGood MidHopPinnedSpec midHop_simKnowledgeSound_bits_124
   PinnedMidKeysBindPins PinnedMultiHopExtractSecondPreimage
   PinnedMultiHopExtractedChainValid PinnedMultiHopExtractedFails
   not_pinnedMultiHopExtractedFails_of_valid)
open Refine.EndToEnd.CompiledIxVMOuterEp1Claim
  (ep1CompactProfile ep1BalancedProfile
   ep1CompactLb5Profile ep1CompactLb5ProfileStrict
   ep1BalancedLb5Profile ep1BalancedLb5ProfileStrict
   outerProfile_compact outerPreset_compact
   outerProfile_balanced outerPreset_balanced
   outerProfile_compactLb5 outerPreset_compactLb5
   outerProfile_balancedLb5 outerPreset_balancedLb5
   verifyCompactSingleBytesOf_of_strict
   outerAcceptsStrict_implies_verifyCompactSingleBytesOf
   outerAccepts_witness_of_outerAcceptsStrict
   decodeKey_encodeKey_keyWith
   outerKeyCheck_implies_imported_hypotheses
   ep1Allowed_eq_pinned_of_keys
   batchClaimsFp_compactSingleOf_ep1OuterClaims_of_kA
   Ep1ExtractedInnerValid ep1ExtractedInnerValid_of_not_outerExtractedInnerFails
   ep1FrameOutput ep1Tiling2FrameOutput
   ep1Tiling2Pins list_ofFn_ep1Tiling2Pins ep1Tiling2VkDig ep1Tiling2HopClaims
   ep1Tiling2HopClaims_zero Ep1Tiling2TerminalRootSpec
   Ep1Tiling2DeployedShapeMatches ep1Tiling2DeployedShapeMatches
   DeployedTiling2MidHops DeployedTiling2TerminalAligned
   ep1Tiling2OuterClaims_liveClaimHolds_mixed ep1Tiling2OuterClaims_liveClaimHolds_single
   Blake3CollisionAt B2m16First32CollisionAt ep1OuterClaims_ne_of_ne_no_collision
   ep1Tiling2OuterClaims_eq_implies_eq_or_blake3_collision
   verifyEp1ClaimCompactPinned_rejects_unpinned_key
   verifyEp1ClaimBalancedPinned_rejects_unpinned_key
   verifyEp1ClaimTiling2CompactPinned_rejects_unpinned_key
   verifyEp1ClaimTiling2BalancedPinned_rejects_unpinned_key)

universe u

/-! ## Section 1: Concrete `FixedCheckM` Two-Key Bounds & Setup-Prefix Adapters -/

/-- Concrete `ComputesByteVerifier` witness for the aggregator-family `fixedCheckWeakM`. -/
noncomputable abbrev aggrWeakHvM (kA : Key) (sysA : System Goldilocks Digest)
    (TA : FixedTrace Goldilocks) :
    ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA)
      (fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA) :=
  computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA

/-- Concrete `ComputesByteVerifier` witness for the IxVM-family `fixedCheckWeakM`. -/
noncomputable abbrev vmWeakHvM (kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) :
    ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV)
      (fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV) :=
  computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV

/-- `FixedCheckM.twoKeyEntryRecSystemWeakM` is definitionally `twoKeyEntryRecSystemWeak`
instantiated at the concrete `computesByteVerifier_fixedCheckWeakM` witnesses. -/
theorem twoKeyEntryRecSystemWeakM_eq (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls =
      twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA
        (computesByteVerifier_fixedCheckWeakM PA kA sysA TA)
        (computesByteVerifier_fixedCheckWeakM PV kV sysV TV)
        children calls :=
  rfl

/-- Load-bounded simultaneous knowledge soundness of the entry-gated concrete
`twoKeyEntryRecSystemWeakM` (derived directly from `twoKeyWeakM_simKnowledgeSoundLoad`). -/
theorem twoKeyEntryWeakM_simKnowledgeSoundLoad {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    (msgsOf : ByteArray → ByteArray) (idxA : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hwA : kA.wireOk = true) (hckA : (keyWith kA default).check = true)
    (hksA : (keyWith kA default).toPinnedSystem = some sysA) (hTA : fixedTraceOk sysA TA = true)
    (hmaA : PA.multiArity = false) (hblA : PA.fri.logBlowup = 2)
    (hqnA : 128 ≤ PA.fri.numQueries) (hqpowA : PA.fri.queryPowBits = 20)
    (hcpowA : PA.fri.commitPowBits ≤ 64) (hadmA : sysA.admissible = true)
    (hpinOkA : Admissible.pinningOk Goldilocks.order 3 5 PA.bounds sysA = true)
    (hmainOkA : Admissible.mainWidthOk sysA = true)
    (hplainCA : Admissible.constraintsPlainOk sysA = true) (s₀ : Digest)
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV) (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2)
    (hqnV : 128 ≤ PV.fri.numQueries) (hqpowV : PV.fri.queryPowBits = 20)
    (hcpowV : PV.fri.commitPowBits ≤ 64) (hadmV : sysV.admissible = true)
    (hpinOkV : Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainOkV : Admissible.mainWidthOk sysV = true)
    (hplainCV : Admissible.constraintsPlainOk sysV = true) :
    let R := twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls
    SimKnowledgeSoundLoad R.verifier R.Good (twoKeyLoad PA PV)
      fun Qc Wc => ∑ i : Bool,
        keyTightErr (bif i then PA else PV) (bif i then sysA else sysV) (bif i then TA else TV)
          Qc (Wc i) :=
  (twoKeyWeakM_simKnowledgeSoundLoad msgsOf
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV).gate
    (aggrEntryGate kA kV idxA)

/-- **Concrete 123-bit simultaneous knowledge soundness for `twoKeyEntryRecSystemWeakM` (zero
existential `vA, vV`).** Replaces `EntryGatedWeak.twoKeyEntryRecSystemWeak_sim_knowledge_bits_123`
with the concrete sequential `fixedCheckWeakM` implementation. -/
theorem twoKeyEntryRecSystemWeakM_badLog_setup_le_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) (idxA : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    {A : Type} (E : OracleComp ByteAns A) (NS' ND' Q : ℕ) (W : Bool → ℕ)
    (hLo : (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV) +
        max (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) ≤ NS' + ND')
    (hHi : NS' + ND' ≤ 2 ^ 48)
    (hQB : E.QueryBound ((NS' + Q) + ND'))
    (hQC : ∀ i : Bool, E.QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) i)
      (NS' * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + W i +
        ND' * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1))) :
    let R := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls
    prob (fun _ l => BadLog R.verifier R.Good l) E [] ≤
      (((NS' + Q) + ND' + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  cases Option.some.inj (hsA'.symm.trans hsA)
  cases Option.some.inj (hsV'.symm.trans hsV)
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  intro R
  refine (prob_mono (fun _ _ ⟨_, hacc, hbad⟩ =>
    twoKeyLogInvalidAcceptedWeak_of_entryWeak_outcome
      (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV) children calls
      hdecA hchkA hsA hdecV hchkV hsV hacc hbad) E []).trans ?_
  exact twoKeyWeak_sim_setup_bits_123_of_tight (vA := fixedCheckWeakM (aiurProfile kA) kA _ TA)
    (vV := fixedCheckWeakM (aiurProfile kV) kV _ TV) hLo hHi
    (fixedCheckWeakM_sim_tight hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA
      hmainOkA hplainCA s₀ E hQB (hQC true))
    (fixedCheckWeakM_sim_tight hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV
      hmainOkV hplainCV s₀ E hQB (hQC false))

/-- Unpacks an outcome of `pairSetup s₁ s₂` into its two sequential setup outcomes and prefix. -/
theorem outcome_pairSetup {X : Type} {Y : X → Type} [DecidableEq X] {K₁ K₂ : Type}
    {s₁ : OracleComp Y K₁} {s₂ : OracleComp Y K₂} {l l₂ : Log Y} {p : K₁ × K₂}
    (h : Outcome (pairSetup s₁ s₂) l p l₂) :
    ∃ l₁ : Log Y, Outcome s₁ l p.1 l₁ ∧ Outcome s₂ l₁ p.2 l₂ ∧ l₁ <+: l₂ := by
  obtain ⟨k₁, l₁, h₁, hrest⟩ := outcome_bind.mp h
  obtain ⟨k₂, l₂', h₂, hpure⟩ := outcome_bind.mp hrest
  obtain ⟨hpair, rfl⟩ := outcome_pure.mp hpure
  subst hpair
  exact ⟨l₁, h₁, h₂, h₂.prefix⟩

/-- Lifts `RelativizedAfter` on a prefix setup `s₁` across `pairSetup s₁ s₂`. -/
theorem relativizedAfter_pairSetup_left {X : Type} {Y : X → Type} [DecidableEq X]
    {K₁ K₂ Node : Type} {s₁ : OracleComp Y K₁} {s₂ : OracleComp Y K₂}
    {R : K₁ → RecSystem Y Node}
    (h : RelativizedAfter s₁ R) :
    RelativizedAfter (pairSetup s₁ s₂) (fun p => R p.1) where
  stays p _ l n hsetup hpre := by
    obtain ⟨l₁, h₁, -, hpre₁⟩ := outcome_pairSetup hsetup
    exact h.stays p.1 l₁ l n h₁ (hpre₁.trans hpre)

/-- Sequential fixed-trace root setup for `m` pinned intermediate hops. -/
noncomputable def midHopsSetup : {m : ℕ} → (Fin m → MidHopPinnedSpec) → OracleComp ByteAns (Fin m → Digest)
  | 0, _ => .pure Fin.elim0
  | _ + 1, mid =>
    (keygenRoot (mid 0).sys (mid 0).T).bind fun d₀ =>
      (midHopsSetup (fun i => mid i.succ)).bind fun ds =>
        .pure (Fin.cons d₀ ds)

/-- Query bound of `midHopsSetup mid`. -/
theorem queryBound_midHopsSetup :
    ∀ {m : ℕ} (mid : Fin m → MidHopPinnedSpec),
      (midHopsSetup mid).QueryBound (∑ i : Fin m, (mid i).setupQueries)
  | 0, _ => by
    simp only [midHopsSetup]
    exact queryBound_pure _ 0
  | _ + 1, mid => by
    rw [midHopsSetup, Fin.sum_univ_succ]
    refine (queryBound_keygenRootComp .v6Batch (mid 0).sys (mid 0).T).bind fun _ => ?_
    exact queryBound_bind_pure (queryBound_midHopsSetup (fun i => mid i.succ)) _

/-- Every intermediate hop's fixed-trace root replays with zero fresh queries from the final log of
`midHopsSetup mid`. -/
theorem outcome_midHopsSetup :
    ∀ {m : ℕ} {mid : Fin m → MidHopPinnedSpec} {l₁ l₂ : Log ByteAns} {ds : Fin m → Digest},
      Outcome (midHopsSetup mid) l₁ ds l₂ →
      ∀ i : Fin m, Outcome (keygenRoot (mid i).sys (mid i).T) l₂ (ds i) l₂
  | 0, _, _, _, _, _, i => Fin.elim0 i
  | _ + 1, mid, _, _, _, h, i => by
    obtain ⟨d₀, lm, h₀, hrest⟩ := outcome_bind.mp h
    obtain ⟨ds', l₂', htail, hpure⟩ := outcome_bind.mp hrest
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hpure
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
      exact h₀.replay htail.prefix
    · intro j
      simp only [Fin.cons_succ]
      exact outcome_midHopsSetup htail j

/-- General 3-stage outer-event marginal identity: commutes an independent prefix `setupPre` past
`specO.setupO` into `jointOuterAdv setupPre adv` for any `DLookupInvariant` predicate `P`. -/
private theorem prob_threeStage_outerEvent_eq {KPre A AttO : Type}
    (setupPre : OracleComp ByteAns KPre)
    (specO : ThreeStageOuterSpec Digest AttO)
    (adv : KPre × ByteArray → OracleComp ByteAns A)
    (output : KPre × A → ByteArray × ByteArray)
    (P : (Digest × (KPre × A)) × Bool → Log ByteAns → Prop)
    (hInv : DLookupInvariant P) :
    let E₃ :=
      (pairSetup setupPre specO.setupO).bind fun p =>
        (adv (p.1, specO.vkBytesO p.2)).bind fun a =>
          (specO.verifyO (specO.attemptO p.2 (output (p.1, a)))).bind fun okO =>
            .pure ((p, a), okO)
    prob (fun out l => P ((out.1.1.2, (out.1.1.1, out.1.2)), out.2) l) E₃ [] =
    prob P
      (byteExperiment specO.verifyO
        (specO.setupO.bind fun ko => (jointOuterAdv setupPre adv (specO.vkBytesO ko)).bind fun ka =>
          .pure (ko, ka))
        (fun p => specO.attemptO p.1 (output p.2))) [] := by
  intro E₃
  have hE₃ : E₃ =
      setupPre.bind fun kp =>
        specO.setupO.bind fun ko =>
          (adv (kp, specO.vkBytesO ko)).bind fun a =>
            (specO.verifyO (specO.attemptO ko (output (kp, a)))).bind fun okO =>
              .pure (((kp, ko), a), okO) := by
    simp only [E₃, pairSetup, bind_assoc, pure_bind]
  have hInv' : DLookupInvariant (fun (out : ((KPre × Digest) × A) × Bool) l =>
      P ((out.1.1.2, (out.1.1.1, out.1.2)), out.2) l) :=
    fun out l₁ l₂ hl => hInv _ l₁ l₂ hl
  rw [hE₃, prob_bind_comm hInv' setupPre specO.setupO]
  let repack : ((KPre × Digest) × A) × Bool → (Digest × (KPre × A)) × Bool :=
    fun out => ((out.1.1.2, (out.1.1.1, out.1.2)), out.2)
  have hRhs :
      byteExperiment specO.verifyO
        (specO.setupO.bind fun ko => (jointOuterAdv setupPre adv (specO.vkBytesO ko)).bind fun ka =>
          .pure (ko, ka))
        (fun p => specO.attemptO p.1 (output p.2)) =
      (specO.setupO.bind fun ko =>
        setupPre.bind fun kp =>
          (adv (kp, specO.vkBytesO ko)).bind fun a =>
            (specO.verifyO (specO.attemptO ko (output (kp, a)))).bind fun okO =>
              .pure (((kp, ko), a), okO)).bind fun out => .pure (repack out) := by
    simp only [byteExperiment, jointOuterAdv, bind_assoc, pure_bind, repack]
  rw [hRhs, prob_bind_pure]

private theorem prob_threeStage_accepts_false_eq_zero {KPre A AttO : Type}
    (setupPre : OracleComp ByteAns KPre)
    (specO : ThreeStageOuterSpec Digest AttO)
    (adv : KPre × ByteArray → OracleComp ByteAns A)
    (output : KPre × A → ByteArray × ByteArray)
    (hAccTrue : ∀ {out : (Digest × (KPre × A)) × Bool} {l : Log ByteAns},
      Outcome (byteExperiment specO.verifyO
        (specO.setupO.bind fun ko => (jointOuterAdv setupPre adv (specO.vkBytesO ko)).bind fun ka =>
          .pure (ko, ka))
        (fun p => specO.attemptO p.1 (output p.2))) [] out l →
      specO.OuterAccepts out.1.1 (output out.1.2) l → out.2 = true) :
    let E₃ :=
      (pairSetup setupPre specO.setupO).bind fun p =>
        (adv (p.1, specO.vkBytesO p.2)).bind fun a =>
          (specO.verifyO (specO.attemptO p.2 (output (p.1, a)))).bind fun okO =>
            .pure ((p, a), okO)
    prob (fun out l =>
        specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧ out.2 = false) E₃ [] = 0 := by
  intro E₃
  rw [prob_threeStage_outerEvent_eq setupPre specO adv output
    (fun out l => specO.OuterAccepts out.1.1 (output out.1.2) l ∧ out.2 = false)
    (fun out l₁ l₂ hl => and_congr
      (specO.outerAccepts_dlookup out.1.1 (output out.1.2) () l₁ l₂ hl) Iff.rfl)]
  exact prob_eq_zero_of_outcome fun out l hout ⟨hOA, hf⟩ => by
    rw [hAccTrue hout hOA] at hf; cases hf

private theorem prob_resolveTree_of_logged {Node α : Type}
    (E₀ : OracleComp ByteAns α) (R : RecSystem ByteAns Node)
    (root : α → Node) (d : ℕ) (P Q : α → Log ByteAns → Prop) {B : ℝ}
    (h : prob (fun a l => P a l ∧ ValidTreeCallsLogged R l (root a) d ∧ Q a l) E₀ [] ≤ B) :
    prob (fun al l' => P al.1 al.2 ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R al.2 (root al.1) d G) ∧
        Q al.1 al.2)
      (resolveTree R d root E₀) [] ≤ B + 1 / (2 : ℝ) ^ 256 := by
  refine (prob_le_add_of_outcome
    (E₁ := fun al _ => P al.1 al.2 ∧ ValidTreeCallsLogged R al.2 (root al.1) d ∧ Q al.1 al.2)
    (E₂ := fun al l' =>
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
        ValidTreeOracleConsistent R al.2 (root al.1) d G) ∧
      ¬ ValidTreeCallsLogged R al.2 (root al.1) d)
    fun ⟨a, l⟩ _ _ ⟨hP, hcon, hQ⟩ => ?_).trans ?_
  · refine add_le_add ?_ (prob_unlogged_digest_le E₀ R root d)
    rw [resolveTree,
      prob_resolveWith_fst (E := fun a l => P a l ∧ ValidTreeCallsLogged R l (root a) d ∧ Q a l)]
    exact h
  · by_cases hlog : ValidTreeCallsLogged R l (root a) d
    · exact Or.inl ⟨hP, hlog, hQ⟩
    · exact Or.inr ⟨hcon, hlog⟩

private theorem queryBound_outerRoot_exp {AttO K A : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode)
    {setup : OracleComp ByteAns K} {NS Q : ℕ} (hS : setup.QueryBound NS)
    {adv : K → OracleComp ByteAns A} (hQ : ∀ k, (adv k).QueryBound Q)
    (koOf : K × A → Digest) (cpOf : K × A → ByteArray × ByteArray) :
    (experiment (outerUnifiedRomVerifier specO hvO vInner)
      (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))).QueryBound
      ((NS + Q) + specO.queryBoundVerifyO) :=
  (queryBound_afterSetup hS hQ).bind fun p =>
    queryBound_bind_pure (specO.verifyO_queryBound (specO.attemptO (koOf p) (cpOf p))) _

private theorem queryCost_outerRoot_exp {AttO K A : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode)
    {setup : OracleComp ByteAns K} {NS W B : ℕ}
    {wt : DomainSep.KeyedInput → ℕ} (hwt : ∀ x, wt x ≤ B)
    (hS : setup.QueryBound NS)
    {adv : K → OracleComp ByteAns A} (hW : ∀ k, (adv k).QueryCost wt W)
    (koOf : K × A → Digest) (cpOf : K × A → ByteArray × ByteArray) :
    (experiment (outerUnifiedRomVerifier specO hvO vInner)
      (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))).QueryCost wt
      (NS * B + W + specO.queryBoundVerifyO * B) := by
  have h1 : (afterSetup setup adv).QueryCost wt (NS * B + (W + 0)) :=
    (hS.queryCost hwt).bind fun k => (hW k).bind fun _ => queryCost_pure _ 0
  have h2 := h1.bind fun p =>
    ((specO.verifyO_queryBound (specO.attemptO (koOf p) (cpOf p))).queryCost hwt).bind fun ok =>
      queryCost_pure (p, ok) 0
  exact h2.mono (by omega)

private theorem queryBound_multiHopRoot_exp {m : ℕ} {AttO K A : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (vInner : RomVerifier ByteAns ByteNode)
    {setup : OracleComp ByteAns K} {NS Q : ℕ} (hS : setup.QueryBound NS)
    {adv : K → OracleComp ByteAns A} (hQ : ∀ k, (adv k).QueryBound Q)
    (koOf : K → Digest) (cpOf : K × A → ByteArray × ByteArray) :
    (experiment (multiHopUnifiedRomVerifier m specFinal hvFinal vMid vInner)
      (afterSetup setup adv) (fun p => .finalHop (koOf p.1) (cpOf p))).QueryBound
      ((NS + Q) + specFinal.queryBoundVerifyO) :=
  (queryBound_afterSetup hS hQ).bind fun p =>
    queryBound_bind_pure (specFinal.verifyO_queryBound (specFinal.attemptO (koOf p.1) (cpOf p))) _

private theorem queryCost_multiHopRoot_exp {m : ℕ} {AttO K A : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (vInner : RomVerifier ByteAns ByteNode)
    {setup : OracleComp ByteAns K} {NS W B : ℕ}
    {wt : DomainSep.KeyedInput → ℕ} (hwt : ∀ x, wt x ≤ B)
    (hS : setup.QueryBound NS)
    {adv : K → OracleComp ByteAns A} (hW : ∀ k, (adv k).QueryCost wt W)
    (koOf : K → Digest) (cpOf : K × A → ByteArray × ByteArray) :
    (experiment (multiHopUnifiedRomVerifier m specFinal hvFinal vMid vInner)
      (afterSetup setup adv) (fun p => .finalHop (koOf p.1) (cpOf p))).QueryCost wt
      (NS * B + W + specFinal.queryBoundVerifyO * B) := by
  have h1 : (afterSetup setup adv).QueryCost wt (NS * B + (W + 0)) :=
    (hS.queryCost hwt).bind fun k => (hW k).bind fun _ => queryCost_pure _ 0
  have h2 := h1.bind fun p =>
    ((specFinal.verifyO_queryBound (specFinal.attemptO (koOf p.1) (cpOf p))).queryCost hwt).bind
      fun ok => queryCost_pure (p, ok) 0
  exact h2.mono (by omega)

private theorem keyWith_check_of_imported {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {balance : Bool}
    (hdec : decodeKey vkBytes = some k) (hsys : k.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true) :
    k.wireOk = true ∧ fixedTraceOk sys T = true := by
  obtain ⟨k', sys', hdec', hsys', hw, -, hT, -, -⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  exact ⟨hw, hT⟩

private theorem midHop_setupQueries_le_pow34 (h : MidHopPinnedSpec) :
    h.setupQueries ≤ 2 ^ 34 :=
  fixedRootQueries_le_of_fixedTraceOk (keyWith_check_of_imported h.hdec h.hsys h.hkc).2

private theorem midHop_verifyQueries_le_pow46 (h : MidHopPinnedSpec) :
    h.verifyQueries ≤ 2 ^ 46 := by
  obtain ⟨hw, hT⟩ := keyWith_check_of_imported h.hdec h.hsys h.hkc
  have hNT := fixedRootQueries_le_of_fixedTraceOk hT
  have hq := numQueries_lt_of_toPinnedSystem hw h.hsys
  change fixedRootQueries starkModel h.sys h.T +
    ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.P.bounds.shards ≤ 2 ^ 46
  rw [ByteQueries.pinnedBatchQueries_eq]
  have hmul : h.P.bounds.shards * (50721 + 6985 * h.sys.fri.numQueries) ≤
      2 ^ 16 * (50721 + 6985 * 2 ^ 16) := Nat.mul_le_mul h.hS (by omega)
  omega

private theorem midHopsSetup_sum_le {m : ℕ} (mid : Fin m → MidHopPinnedSpec) :
    (∑ i : Fin m, (mid i).setupQueries) ≤ m * 2 ^ 34 := by
  calc
    (∑ i : Fin m, (mid i).setupQueries) ≤ ∑ _i : Fin m, (2 ^ 34 : ℕ) :=
      Finset.sum_le_sum fun i _ => midHop_setupQueries_le_pow34 (mid i)
    _ = m * 2 ^ 34 := by simp

private theorem outerTiling2Profile_shards_eq_one {balance rejectInactive : Bool} {profile : String}
    {P : Profile} (hP : outerTiling2Profile balance rejectInactive profile = some P) :
    P.bounds.shards = 1 := by
  unfold outerTiling2Profile outerProfile at hP
  split at hP <;> simp at hP <;> subst hP <;> rfl

private theorem shippedNarrowHop_queries_le_pow36 (hLast : ShippedNarrowHop) :
    hLast.toCompressWrapNarrowHop.setupQueries + hLast.toCompressWrapNarrowHop.verifyQueries ≤
      2 ^ 36 := by
  cases hLast with
  | singleTransparent h =>
    obtain ⟨_, _, k', _, _, _, hdec', _, hw, -, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hS := outerTiling2Profile_shards_eq_one h.hP
    change fixedRootQueries starkModel h.sys h.T +
      (fixedRootQueries starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards) ≤ 2 ^ 36
    rw [hS]
    exact outer_oneShard_queries_le_pow36 (fixedRootQueries_le_of_fixedTraceOk h.hT)
      (numQueries_lt_of_toSystem hw h.hsys)
  | mixedStrictTransparent h =>
    obtain ⟨_, _, k', _, _, _, hdec', _, hw, -, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hS := outerTiling2Profile_shards_eq_one
      ((outerProfileStrict_eq_outerTiling2Profile h.profile).symm.trans h.hP)
    change fixedRootQueries starkModel h.sys h.T +
      (fixedRootQueries starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards) ≤ 2 ^ 36
    rw [hS]
    exact outer_oneShard_queries_le_pow36 (fixedRootQueries_le_of_fixedTraceOk h.hT)
      (numQueries_lt_of_toSystem hw h.hsys)
  | singleZkPinnedVk h =>
    obtain ⟨_, _, k', sys', _, hdec', hsys', hw, -, -, -, -, -, -, -⟩ :=
      outerZkKeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    rw [h.hsys] at hsys'; cases hsys'
    have hq : h.sys.fri.numQueries < 2 ^ 16 := by
      rw [(KeyChecksProfile.zkToSystem_params h.hsys).2.2]
      exact numQueries_lt_of_wireOk hw
    exact outer_oneShard_queries_le_pow36 (fixedRootQueriesZk_le_of_fixedTraceOkZk h.hT) hq
  | mixedStrictZkPinnedVk h =>
    obtain ⟨_, _, k', sys', _, hdec', hsys', hw, -, -, -, -, -, -, -⟩ :=
      outerZkKeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    rw [h.hsys] at hsys'; cases hsys'
    have hq : h.sys.fri.numQueries < 2 ^ 16 := by
      rw [(KeyChecksProfile.zkToSystem_params h.hsys).2.2]
      exact numQueries_lt_of_wireOk hw
    exact outer_oneShard_queries_le_pow36 (fixedRootQueriesZk_le_of_fixedTraceOkZk h.hT) hq

/-! ## Section 2: 1-Hop `OuterRelativizedAfter` & Concrete `fixedCheckWeakM` Extraction -/

/-- **Post-setup split 1-hop relativized child-verification contract:** guards both `outerStays`
and `innerRel` by `Outcome setup [] k l₀` and `l₀ <+: l` so fixed-trace Merkle-root queries executed
during `setup` need not be repeated inside per-child call tables. -/
structure OuterRelativizedAfter {K AttO : Type}
    (setup : OracleComp ByteAns K)
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (R_inner : RecSystem ByteAns ByteNode)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns) :
    Prop where
  /-- Post-setup outer-to-inner completeness for logged child call tables. -/
  outerStays : ∀ k l₀ l ko cp,
    Outcome setup [] k l₀ → l₀ <+: l →
    Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
    specO.OuterStmt ko cp →
    ∀ c ∈ outerChildren l ko cp,
      CallsLogged (outerCalls l ko cp c) l →
      Outcome (R_inner.verifier.verifyM c) l true l
  /-- Post-setup relativized soundness of the inner recursive system. -/
  innerRel : RelativizedAfter setup (fun _ => R_inner)

/-- Exact equivalence between `OuterRelativizedAfter` and `RelativizedAfter` on
`outerUnifiedRecSystem`. -/
theorem outerRelativizedAfter_iff_relativizedAfter {K AttO : Type}
    (setup : OracleComp ByteAns K)
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (R_inner : RecSystem ByteAns ByteNode)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns) :
    OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls ↔
      RelativizedAfter setup
        (fun _ => outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls) := by
  constructor
  · intro h
    refine ⟨fun k l₀ l n hsetup hpre hAcc hG c hc hlog => ?_⟩
    cases n with
    | outer ko cp =>
      obtain ⟨bn, hbn, rfl⟩ := List.mem_map.mp hc
      exact h.outerStays k l₀ l ko cp hsetup hpre hAcc hG bn hbn hlog
    | inner bn =>
      obtain ⟨bn', hbn', rfl⟩ := List.mem_map.mp hc
      exact h.innerRel.stays k l₀ l bn hsetup hpre hAcc hG bn' hbn' hlog
  · intro h
    refine ⟨fun k l₀ l ko cp hsetup hpre hAcc hG c hc hlog =>
        h.stays k l₀ l (.outer ko cp) hsetup hpre hAcc hG (.inner c) (List.mem_map_of_mem hc) hlog,
      ⟨fun k l₀ l bn hsetup hpre hAcc hG c hc hlog =>
        h.stays k l₀ l (.inner bn) hsetup hpre hAcc hG (.inner c) (List.mem_map_of_mem hc) hlog⟩⟩

/-- Lift `OuterRelativizedAfter` directly to `RelativizedAfter` on `outerUnifiedRecSystem`. -/
theorem OuterRelativizedAfter.toRelativizedAfter {K AttO : Type}
    {setup : OracleComp ByteAns K}
    {specO : ThreeStageOuterSpec Digest AttO}
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO}
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (h : OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls) :
    RelativizedAfter setup
      (fun _ => outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls) :=
  (outerRelativizedAfter_iff_relativizedAfter setup specO hvO R_inner outerChildren outerCalls).mp h

/-- Any unguarded `OuterRelativized` lifts to `OuterRelativizedAfter` for every `setup` via
`RelativizedAfter.of_relativized`. -/
theorem OuterRelativizedAfter.of_outerRelativized {K AttO : Type}
    (setup : OracleComp ByteAns K)
    {specO : ThreeStageOuterSpec Digest AttO}
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO}
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (h : OuterRelativized specO hvO R_inner outerChildren outerCalls) :
    OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls :=
  (outerRelativizedAfter_iff_relativizedAfter setup specO hvO R_inner outerChildren outerCalls).mpr
    (RelativizedAfter.of_relativized fun _ => h.toRelativized)

/-- Lift a `pairSetup setupPre setupO` outer-step witness paired with an inner `RelativizedAfter`
contract over the prefix `setupPre` (e.g. `twoKeySetup`) into `OuterRelativizedAfter`. -/
theorem OuterRelativizedAfter.of_innerPrefix {K₁ K₂ AttO : Type}
    {setupPre : OracleComp ByteAns K₁} {setupO : OracleComp ByteAns K₂}
    {specO : ThreeStageOuterSpec Digest AttO}
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO}
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (hOuterStays : ∀ p l₀ l ko cp,
      Outcome (pairSetup setupPre setupO) [] p l₀ → l₀ <+: l →
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
      specO.OuterStmt ko cp →
      ∀ c ∈ outerChildren l ko cp,
        CallsLogged (outerCalls l ko cp c) l →
        Outcome (R_inner.verifier.verifyM c) l true l)
    (hInner : RelativizedAfter setupPre (fun _ => R_inner)) :
    OuterRelativizedAfter (pairSetup setupPre setupO) specO hvO R_inner outerChildren outerCalls :=
  ⟨hOuterStays, relativizedAfter_pairSetup_left hInner⟩

/-- **Deterministic post-setup 1-hop induction:** under `Outcome setup [] k l₀` and `l₀ <+: l`,
single-root validity at `.outer ko cp` plus `¬ BadLog R_inner.verifier R_inner.Good l` and
`ValidTreeCallsLogged` up to depth `1 + d` implies `RelativizedValid` on every reachable node. -/
theorem all_relativizedValid_outerUnified_after_of_root {K AttO : Type}
    {setup : OracleComp ByteAns K}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (hRel : OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls)
    {k : K} {l₀ l : Log ByteAns} {ko : Digest} {cp : ByteArray × ByteArray} {d : ℕ}
    (hsetup : Outcome setup [] k l₀) (hpre : l₀ <+: l)
    (hroot : Outcome (specO.verifyO (specO.attemptO ko cp)) l true l)
    (hRootGood : specO.OuterStmt ko cp)
    (hnbInner : ¬ BadLog R_inner.verifier R_inner.Good l)
    (hlog : ValidTreeCallsLogged
      (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls) l (.outer ko cp) (1 + d)) :
    ∀ (p : List ℕ) (n : OuterExtractNode), p.length ≤ 1 + d →
      nodeAt (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls).children
        l (.outer ko cp) p = some n →
      RelativizedValid (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls) l n := by
  intro p n hp hn
  have hRootVal :
      RelativizedValid (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls)
        l (.outer ko cp) := ⟨hroot, hRootGood⟩
  cases p with
  | nil =>
    simp only [nodeAt, Option.some.injEq] at hn
    exact hn ▸ hRootVal
  | cons i q =>
    simp only [nodeAt, outerUnifiedRecSystem, List.getElem?_map] at hn
    cases hget : (outerChildren l ko cp)[i]? with
    | none => simp [hget] at hn
    | some c₀ =>
      simp only [hget, Option.map_some] at hn
      have hc₀Mem : c₀ ∈ outerChildren l ko cp := List.mem_of_getElem? hget
      have hcalls₀ : CallsLogged (outerCalls l ko cp c₀) l :=
        hlog [] (.outer ko cp) (by simp) rfl hRootVal (.inner c₀) (List.mem_map_of_mem hc₀Mem)
      have hc₀Out : Outcome (R_inner.verifier.verifyM c₀) l true l :=
        hRel.outerStays k l₀ l ko cp hsetup hpre (accepts_of_outcome hroot) hRootGood
          c₀ hc₀Mem hcalls₀
      have hlogIn : ValidTreeCallsLogged R_inner l c₀ d := by
        intro r m hr hm hvm c hc
        have hmU : nodeAt (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls).children
            l (.outer ko cp) (i :: r) = some (.inner m) := by
          simp only [nodeAt, outerUnifiedRecSystem, List.getElem?_map, hget, Option.map_some]
          exact (nodeAt_outerUnified_inner_iff specO hvO R_inner outerChildren outerCalls l r c₀
            (.inner m)).mpr ⟨m, rfl, hm⟩
        exact hlog (i :: r) (.inner m) (by simp; omega) hmU hvm (.inner c) (List.mem_map_of_mem hc)
      obtain ⟨m, rfl, hm⟩ :=
        (nodeAt_outerUnified_inner_iff specO hvO R_inner outerChildren outerCalls l q c₀ n).mp hn
      exact all_relativizedValid_after_of_not_badLog hRel.innerRel hsetup hpre hc₀Out hnbInner
        hlogIn q m (by simp at hp; omega) hm

/-- **Generic logged post-setup 1-hop relativized-ROM soundness** (directly in `experiment`, zero
`+ 1 / 2 ^ 256` term, zero depth/branching factor). -/
theorem outer_relativizedAfter_sound_logged_generic {AttO K A : Type}
    (setup : OracleComp ByteAns K)
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (hRel : OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls)
    {Leaf Holds : OuterExtractNode → Prop}
    {Witnessed : OuterExtractNode → List OuterExtractNode → Prop}
    (hAcc : AcceptedSound (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls)
      Leaf Holds Witnessed)
    (TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
      (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
      OuterExtractNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
      let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
      (∀ p n, p.length ≤ 1 + d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ (1 + d) l)
    (adv : K → OracleComp ByteAns A)
    (koOf : K × A → Digest) (cpOf : K × A → ByteArray × ByteArray)
    (OuterAcc : (K × A) × Bool → Log ByteAns → Prop) {errO errI : ℝ}
    (hOuter : prob (fun r l => OuterAcc r l ∧ ¬ specO.OuterStmt (koOf r.1) (cpOf r.1))
      (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] ≤ errO)
    (hAccFalse : prob (fun r l => OuterAcc r l ∧ r.2 = false)
      (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] = 0)
    (hInner : prob (fun _ l => BadLog R_inner.verifier R_inner.Good l)
      (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] ≤ errI) :
    let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
    let rootO : K × A → OuterExtractNode := fun p => .outer (koOf p) (cpOf p)
    prob (fun r l => OuterAcc r l ∧ ValidTreeCallsLogged R l (rootO r.1) (1 + d) ∧
        TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) (rootO r.1) (1 + d) l)
      (experiment R.verifier (afterSetup setup adv) rootO) [] ≤ errO + errI := by
  intro R rootO
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => OuterAcc r l ∧ r.2 = false)
    (E₂ := fun r l => (OuterAcc r l ∧ ¬ specO.OuterStmt (koOf r.1) (cpOf r.1)) ∨
      BadLog R_inner.verifier R_inner.Good l)
    fun r l hout ⟨hOA, hlog, hF⟩ => ?_).trans ?_
  · dsimp only [R, outerUnifiedRecSystem, rootO]
    rw [hAccFalse, zero_add]
    exact (prob_or_le _ _ _ []).trans (add_le_add hOuter hInner)
  · cases hb : r.2 with
    | false => exact Or.inl ⟨hOA, rfl⟩
    | true =>
      right
      by_cases hG : specO.OuterStmt (koOf r.1) (cpOf r.1)
      · refine Or.inr ?_
        by_contra hnb
        have hout' : Outcome (experimentAfter (fun _ => R.verifier) setup adv rootO) [] r l := by
          rwa [experimentAfter_const]
        obtain ⟨l₀, _, hsetup, _, hv, hpre⟩ := outcome_experimentAfter hout'
        have hroot : Outcome (specO.verifyO (specO.attemptO (koOf r.1) (cpOf r.1))) l true l :=
          (hb ▸ hv).replay (List.prefix_refl _)
        have hall := all_relativizedValid_outerUnified_after_of_root specO hvO hRel hsetup hpre
          hroot hG hnb hlog
        exact hNotFails l (rootO r.1)
          (fun p n hp hm => hall p n hp (nodeAt_pruneLeaves hm))
          (fun l' n hv' hL => hAcc.leaf l' n (accepts_of_outcome hv'.1) hv'.2 hL)
          (fun l' n hv' hL => by
            rw [pruneLeaves_of_not_leaf hL]
            exact hAcc.inner l' n (accepts_of_outcome hv'.1) hv'.2 hL)
          (fun _ _ hL => pruneLeaves_of_leaf hL) hF
      · exact Or.inl ⟨hOA, hG⟩

/-- **Generic oracle-consistent post-setup 1-hop relativized-ROM soundness** (in `resolveTree`,
paying `1 / 2 ^ 256` with zero dependence on depth `d`, branching factor, or node count). -/
theorem outer_relativizedAfter_sound_generic {AttO K A : Type}
    (setup : OracleComp ByteAns K)
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (hRel : OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls)
    {Leaf Holds : OuterExtractNode → Prop}
    {Witnessed : OuterExtractNode → List OuterExtractNode → Prop}
    (hAcc : AcceptedSound (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls)
      Leaf Holds Witnessed)
    (TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
      (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
      OuterExtractNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
      let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
      (∀ p n, p.length ≤ 1 + d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ (1 + d) l)
    (adv : K → OracleComp ByteAns A)
    (koOf : K × A → Digest) (cpOf : K × A → ByteArray × ByteArray)
    (OuterAcc : (K × A) × Bool → Log ByteAns → Prop) {errO errI : ℝ}
    (hOuter : prob (fun r l => OuterAcc r l ∧ ¬ specO.OuterStmt (koOf r.1) (cpOf r.1))
      (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] ≤ errO)
    (hAccFalse : prob (fun r l => OuterAcc r l ∧ r.2 = false)
      (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] = 0)
    (hInner : prob (fun _ l => BadLog R_inner.verifier R_inner.Good l)
      (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] ≤ errI) :
    let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
    let rootO : K × A → OuterExtractNode := fun p => .outer (koOf p) (cpOf p)
    prob (fun rl l' => OuterAcc rl.1 rl.2 ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (rootO rl.1.1) (1 + d) G) ∧
        TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) (rootO rl.1.1) (1 + d) rl.2)
      (resolveTree R (1 + d) (fun r => rootO r.1)
        (experiment R.verifier (afterSetup setup adv) rootO)) [] ≤
      errO + errI + 1 / (2 : ℝ) ^ 256 :=
  prob_resolveTree_of_logged _ _ _ _ _ _
    (outer_relativizedAfter_sound_logged_generic setup specO hvO hRel hAcc TreeFails d hNotFails
      adv koOf cpOf OuterAcc hOuter hAccFalse hInner)

/-- **Parametric post-setup 1-hop relativized-ROM extraction core** over `pairSetup setupPre
specO.setupO`, parameterized directly by the concrete `FixedCheckM.twoKeyEntryRecSystemWeakM`
(zero existential `vA, vV`, zero `ChildKnowledgeAfter`, zero depth/branching factor). -/
theorem outer_relativizedAfter_extract_core {AttO KPre : Type}
    (setupPre : OracleComp ByteAns KPre) {NSPre : ℕ} (hSPre : setupPre.QueryBound NSPre)
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (hQueries : NSPre + specO.queryBoundSetupO + specO.queryBoundVerifyO ≤ 2 ^ 47)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) (idxA : ℕ)
    (innerChildren : Log ByteAns → ByteNode → List ByteNode)
    (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns) :
    let R_inner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
      proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
      TA TV idxA innerChildren innerCalls
    let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
    let setup := pairSetup setupPre specO.setupO
    OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls →
    ∀ (Leaf Holds : OuterExtractNode → Prop)
      (Witnessed : OuterExtractNode → List OuterExtractNode → Prop),
    AcceptedSound R Leaf Holds Witnessed →
    ∀ (TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
        (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
        OuterExtractNode → ℕ → Log ByteAns → Prop)
      (d : ℕ),
    (∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
      (∀ p n, p.length ≤ 1 + d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ (1 + d) l) →
    ∀ (A : Type) (adv : KPre × ByteArray → OracleComp ByteAns A) (Q : ℕ),
      (∀ p, (adv p).QueryBound Q) →
      ∀ (WI : Bool → ℕ),
      (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
      ∀ (output : KPre × A → ByteArray × ByteArray) (errO : ℝ),
      let rootO : (KPre × Digest) × A → OuterExtractNode :=
        fun p => .outer p.1.2 (output (p.1.1, p.2))
      let E₃ := experiment R.verifier
        (afterSetup setup (fun p => adv (p.1, specO.vkBytesO p.2))) rootO
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (output out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko =>
            (jointOuterAdv setupPre adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (output p.2))) [] ≤ errO →
      (∀ {out : (Digest × (KPre × A)) × Bool} {l : Log ByteAns},
        Outcome (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko =>
            (jointOuterAdv setupPre adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => specO.attemptO p.1 (output p.2))) [] out l →
        specO.OuterAccepts out.1.1 (output out.1.2) l → out.2 = true) →
      let NS_I := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV
      let NS' := max NS_I NSPre + specO.queryBoundSetupO
      prob (fun rl l' =>
          specO.OuterAccepts rl.1.1.1.2 (output (rl.1.1.1.1, rl.1.1.2)) rl.2 ∧
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
            ValidTreeOracleConsistent R rl.2 (rootO rl.1.1) (1 + d) G) ∧
          TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
            (rootO rl.1.1) (1 + d) rl.2)
        (resolveTree R (1 + d) (fun r => rootO r.1) E₃) [] ≤
        errO + (((NS' + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123 +
          1 / (2 : ℝ) ^ 256 ∧
      prob (fun r l =>
          specO.OuterAccepts r.1.1.2 (output (r.1.1.1, r.1.2)) l ∧
          ValidTreeCallsLogged R l (rootO r.1) (1 + d) ∧
          TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
            (rootO r.1) (1 + d) l) E₃ [] ≤
        errO + (((NS' + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123 := by
  have h45 := twoKeyWeak_ns_add_nd_le_pow45 hdecA hchkA hsA hdecV hchkV hsV
  intro R_inner R setup hRel Leaf Holds Witnessed hAcc TreeFails d hNotFails
    A adv Q hQ WI hWI output errO rootO E₃ hOuter hAccTrue NS_I NS'
  have hE₃Eq : E₃ =
      (pairSetup setupPre specO.setupO).bind fun p =>
        (adv (p.1, specO.vkBytesO p.2)).bind fun a =>
          (specO.verifyO (specO.attemptO p.2 (output (p.1, a)))).bind fun okO =>
            .pure ((p, a), okO) := by
    simp only [E₃, Ix.Cert.Aggr.Recursion.experiment, afterSetup, setup, R, outerUnifiedRecSystem,
      outerUnifiedRomVerifier, rootO, bind_assoc, pure_bind]
  have hOuterE₃ : prob (fun out l =>
      specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧
      ¬ specO.OuterStmt out.1.1.2 (output (out.1.1.1, out.1.2))) E₃ [] ≤ errO := by
    rw [hE₃Eq, prob_threeStage_outerEvent_eq setupPre specO adv output
      (fun out l => specO.OuterAccepts out.1.1 (output out.1.2) l ∧
        ¬ specO.OuterStmt out.1.1 (output out.1.2))
      (fun out l₁ l₂ hl => and_congr
        (specO.outerAccepts_dlookup out.1.1 (output out.1.2) () l₁ l₂ hl) Iff.rfl)]
    exact hOuter
  have hAccFalse : prob (fun out l =>
      specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧ out.2 = false) E₃ [] = 0 := by
    rw [hE₃Eq]
    exact prob_threeStage_accepts_false_eq_zero setupPre specO adv output hAccTrue
  have hqR : R.verifier.queries =
      max specO.queryBoundVerifyO
        (max (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV)) := by
    change max specO.queryBoundVerifyO R_inner.verifier.queries = _
    rw [twoKeyEntryRecSystemWeakM_queries]
  have hSP := queryBound_pairSetup hSPre specO.setupO_queryBound
  have hQB : E₃.QueryBound ((NS' + Q) + R.verifier.queries) :=
    (queryBound_outerRoot_exp specO hvO R_inner.verifier hSP
      (fun p => hQ (p.1, specO.vkBytesO p.2)) (fun p => p.1.2) (fun p => output (p.1.1, p.2))).mono
      (by
        have : NSPre + specO.queryBoundSetupO ≤ NS' := Nat.add_le_add_right (Nat.le_max_right _ _) _
        have : specO.queryBoundVerifyO ≤ R.verifier.queries := Nat.le_max_left _ _
        omega)
  have hQC : ∀ i : Bool,
      E₃.QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) i)
        (NS' * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI i +
          R.verifier.queries *
            ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) := by
    intro i
    let B := (bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1
    refine (queryCost_outerRoot_exp specO hvO R_inner.verifier (B := B)
      (fun x => transcriptLoad_le .v6Batch _ x) hSP
      (fun p => hWI i (p.1, specO.vkBytesO p.2))
      (fun p => p.1.2) (fun p => output (p.1.1, p.2))).mono ?_
    have h1 : (NSPre + specO.queryBoundSetupO) * B ≤ NS' * B :=
      Nat.mul_le_mul_right B (Nat.add_le_add_right (Nat.le_max_right _ _) _)
    have h2 : specO.queryBoundVerifyO * B ≤ R.verifier.queries * B :=
      Nat.mul_le_mul_right B (Nat.le_max_left _ _)
    dsimp only [B] at h1 h2 ⊢
    omega
  have hInner := twoKeyEntryRecSystemWeakM_badLog_setup_le_bits_123
    hdecA hchkA hsA hdecV hchkV hsV s₀ idxA innerChildren innerCalls E₃ NS' R.verifier.queries Q WI
    (by omega) (by omega) hQB hQC
  have hlogBound := outer_relativizedAfter_sound_logged_generic setup specO hvO hRel hAcc
    TreeFails d hNotFails (fun p => adv (p.1, specO.vkBytesO p.2))
    (fun p => p.1.2) (fun p => output (p.1.1, p.2))
    (fun r l => specO.OuterAccepts r.1.1.2 (output (r.1.1.1, r.1.2)) l)
    hOuterE₃ hAccFalse hInner
  exact ⟨prob_resolveTree_of_logged _ _ _ _ _ _ hlogBound, hlogBound⟩

/-- **1-hop transparent `OuterCompact` → `FixedIxvmKey` post-setup relativized-ROM extraction**
(`"compact"` or `"balanced"`, zero `ChildKnowledgeAfter`, zero existential `vA, vV`, zero depth or
branching factor). Uses `setup = pairSetup (twoKeySetup sysA' TA sysV' TV) specO.setupO` and the
concrete `FixedCheckM.twoKeyEntryRecSystemWeakM`, accepting `OuterRelativizedAfter` (i.e.
`outerStays` + `RelativizedAfter` for the inner two-key aggregation system). -/
theorem outer_relativizedAfter_extract_fixed_ixvm_aggr
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {kb vkA : ByteArray} {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    (s₀ : Digest) :
    let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
    let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
    let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
      fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble
    let setupI := twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV
    let sel := fixedWeakSelector (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV) P hchkA hsA linkA
    let NS_I := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    InnerAggrKeyBound progA kA ∧
    ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO),
      let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
        (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
      let setup := pairSetup setupI specO.setupO
      ∀ (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns),
        let R_inner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
          TA TV idxA sel.children innerCalls
        let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
        let ch := pruneLeaves (OuterExtractLeaf kA kV) R.children
        (∀ l ko cp,
          Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
          OuterMirrorLenientHolds (preambleOf cp) →
          ∃ rootInner : ByteNode,
            outerChildren l ko cp = [rootInner] ∧ OuterCompactStepWitnessed preambleOf cp rootInner) →
        OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls →
        (∀ l n, RelativizedValid R_inner l n → ¬ IsVmNode kA kV n →
          FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (sel.children l n)) ∧
        (∀ l n, RelativizedValid R l n → ¬ OuterExtractLeaf kA kV n →
          OuterInnerWitnessedRel preambleOf preparedA claimArgsOf
            (FixedExecChildren s kb tbl linkA.cert) kA kV n (ch l n)) ∧
        (∀ l n, RelativizedValid R l n → OuterExtractLeaf kA kV n →
          OuterExtractLeafValidFullVSet hΩ kA kV idxV n) ∧
        (∀ l n, OuterExtractLeaf kA kV n → ch l n = []) ∧
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (WI : Bool → ℕ),
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (output : (Digest × Digest) × A → ByteArray × ByteArray) (d : ℕ),
          let rootO : ((Digest × Digest) × Digest) × A → OuterExtractNode :=
            fun p => .outer p.1.2 (output (p.1.1, p.2))
          let E₃ := experiment R.verifier
            (afterSetup setup (fun p => adv (p.1, specO.vkBytesO p.2))) rootO
          let workO : ℝ := (((NTO + (NS_I + Q)) + (NTO + NO) + (NS_I * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ :=
            (((NS_I + NTO + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ)
          prob (fun rl l' =>
              specO.OuterAccepts rl.1.1.1.2 (output (rl.1.1.1.1, rl.1.1.2)) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (rootO rl.1.1) (1 + d) G) ∧
              OuterExtractedInnerFails preambleOf preparedA claimArgsOf
                (FixedExecChildren s kb tbl linkA.cert) kA kV InnerFails
                (RelativizedValid R) ch (rootO rl.1.1) d rl.2)
            (resolveTree R (1 + d) (fun r => rootO r.1) E₃) [] ≤
            workO / 2 ^ 124 + workI / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ∧
          prob (fun r l =>
              specO.OuterAccepts r.1.1.2 (output (r.1.1.1, r.1.2)) l ∧
              ValidTreeCallsLogged R l (rootO r.1) (1 + d) ∧
              OuterExtractedInnerFails preambleOf preparedA claimArgsOf
                (FixedExecChildren s kb tbl linkA.cert) kA kV InnerFails
                (RelativizedValid R) ch (rootO r.1) d l) E₃ [] ≤
            workO / 2 ^ 124 + workI / 2 ^ 123 := by
  intro NTO NO preambleOf setupI sel NS_I
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, hSound⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
    (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
  have hSI : setupI.QueryBound NS_I :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have h45 := twoKeyWeak_ns_add_nd_le_pow45 P.decA hchkA hsA P.decV hchkV hsV
  have hOuter36 : NTO + (NTO + NO) ≤ 2 ^ 36 := by
    dsimp only [NO]; rw [hS1]
    exact outer_oneShard_queries_le_pow36 (fixedRootQueries_le_of_fixedTraceOk hFT)
      (numQueries_lt_of_toSystem hwO hsysO)
  have hQueries : NS_I + specO.queryBoundSetupO + specO.queryBoundVerifyO ≤ 2 ^ 47 := by
    change NS_I + NTO + (NTO + NO) ≤ 2 ^ 47
    omega
  have hdecO : ∀ e, decodeKey (encodeKey (keyWith keyO e)) = some (keyWith keyO e) :=
    decodeKey_encodeKey_keyWith hrootO hckO hwO
  have hsysO' : ∀ e, (keyWith keyO e).toSystem = some (sysO.withFixedCommit e) :=
    VerifyBytesUnpinnedBase.toSystem_keyWith hsysO hrootO
  refine ⟨hAggrKey, vO, hvO, ?_⟩
  intro _ setup innerCalls outerChildren outerCalls R_inner R ch hOuterWit hRel
  have hFixedAcc := acceptedSound_fixed_weak (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV)
    P hchkA hsA linkA hchkV hsV innerCalls
  have hUniAcc := outerUnifiedAcceptedSound_fixed_ixvm_aggr preparedA hsrc hfind specO hvO
    preambleOf (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV) P hchkA hsA linkA hchkV hsV
    innerCalls outerChildren outerCalls hOuterWit
  have hLeafLift : ∀ n, OuterExtractLeaf kA kV n →
      (match n with
        | .outer _ _ => True
        | .inner bn => VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV bn) →
      OuterExtractLeafValidFullVSet hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | outer _ _ => exact False.elim hL
    | inner bn => exact hLeafSound bn hL hH
  refine ⟨fun l n hv hnv => hFixedAcc.inner l n (accepts_of_outcome hv.1) hv.2 hnv,
    fun l n hv hnl => by
      dsimp only [ch]
      rw [pruneLeaves_of_not_leaf hnl]
      exact hUniAcc.inner l n (accepts_of_outcome hv.1) hv.2 hnl,
    fun l n hv hL => hLeafLift n hL (hUniAcc.leaf l n (accepts_of_outcome hv.1) hv.2 hL),
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  intro A adv Q WO hQ hWO WI hWI output d rootO E₃ workO workI
  have hCore := outer_relativizedAfter_extract_core setupI hSI specO hvO hQueries
    P.decA hchkA hsA P.decV hchkV hsV s₀ idxA sel.children innerCalls outerChildren outerCalls
    hRel (OuterExtractLeaf kA kV) _
    (OuterInnerWitnessedRel preambleOf preparedA claimArgsOf
      (FixedExecChildren s kb tbl linkA.cert) kA kV)
    hUniAcc
    (fun Valid' ch' n₀ _ l => OuterExtractedInnerFails preambleOf preparedA claimArgsOf
      (FixedExecChildren s kb tbl linkA.cert) kA kV InnerFails Valid' ch' n₀ d l)
    d
    (fun l n₀ hall hleafV hwit hprune => by
      cases n₀ with
      | outer ko cp =>
        exact not_outerExtractedInnerFails_of_valid hΩ hAggrKey hImp hall
          (fun l' n hv hL => hLeafLift n hL (hleafV l' n hv hL)) hwit hprune
      | inner _ => exact id)
    A adv Q hQ WI hWI output (workO / 2 ^ 124)
    ((le_min (prob_le_one _ _ _)
      (hSound _ (jointOuterAdv setupI adv) (NS_I + Q) (NS_I * 2 + WO)
        (jointOuterAdv_queryBound hSI hQ)
        (jointOuterAdv_queryCost_v6Single hSI hWO) output)).trans
      (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT (NS_I + Q) (NS_I * 2 + WO)))
    (fun {_ _} hout hOA =>
      CompiledIxVMOuterExtract.outerTransparent_outcome_accepts_implies_true
        hdecO hsysO' hvO (jointOuterAdv setupI adv) output hout hOA)
  simp only [NS_I, max_self] at hCore
  exact hCore

/-! ## Section 3: `(m + 1)`-Hop `MultiHopRelativizedAfter` & Concrete 4-Hop Extraction -/

/-- **Post-setup per-layer relativized child-verification contract (`MultiHopRelativizedAfter`):**
guards `finalStays`, `midStays`, and `innerRel` by `Outcome setup [] k l₀` and `l₀ <+: l`. -/
structure MultiHopRelativizedAfter {K : Type} {m : ℕ} {AttO : Type}
    (setup : OracleComp ByteAns K)
    (specFinal : ThreeStageOuterSpec Digest AttO)
    (VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (goodMid : Fin m → Log ByteAns → ByteNode → Prop)
    (RInner : RecSystem ByteAns ByteNode)
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns) : Prop where
  /-- Post-setup terminal-hop completeness for logged child call tables. -/
  finalStays : ∀ k l₀ l ko cp,
    Outcome setup [] k l₀ → l₀ <+: l →
    (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      VFinal G (specFinal.attemptO ko cp) = true) →
    specFinal.OuterStmt ko cp →
    ∀ c ∈ chFinal l ko cp, CallsLogged (callsFinal l ko cp c) l →
      Outcome (finalChildVerifyM m vMid RInner.verifier c) l true l
  /-- Post-setup intermediate-hop completeness for logged child call tables. -/
  midStays : ∀ k l₀ (i : Fin m) l bn,
    Outcome setup [] k l₀ → l₀ <+: l →
    Accepts (vMid i) l bn → goodMid i l bn →
    ∀ c ∈ chMid i l bn, CallsLogged (callsMid i l bn c) l →
      Outcome (midChildVerifyM vMid RInner.verifier i c) l true l
  /-- Post-setup relativized soundness of the inner recursive system. -/
  innerRel : RelativizedAfter setup (fun _ => RInner)

private theorem unified_verifyM_finalChildNode {m : ℕ} {AttO : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (vInner : RomVerifier ByteAns ByteNode) (c : ByteNode) :
    (multiHopUnifiedRomVerifier m specFinal hvFinal vMid vInner).verifyM (finalChildNode m c) =
      finalChildVerifyM m vMid vInner c := by
  cases m <;> rfl

private theorem unified_verifyM_midChildNode {m : ℕ} {AttO : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (vInner : RomVerifier ByteAns ByteNode) (i : Fin m) (c : ByteNode) :
    (multiHopUnifiedRomVerifier m specFinal hvFinal vMid vInner).verifyM (midChildNode i c) =
      midChildVerifyM vMid vInner i c := by
  rcases i with ⟨iv, _⟩; cases iv <;> rfl

private theorem unified_calls_finalChildNode {m : ℕ}
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (l : Log ByteAns) (ko : Digest) (cp : ByteArray × ByteArray) (c : ByteNode) :
    multiHopUnifiedCalls callsFinal callsMid callsInner l (.finalHop ko cp) (finalChildNode m c) =
      callsFinal l ko cp c := by
  cases m <;> simp [multiHopUnifiedCalls, finalChildNode]

private theorem unified_calls_midChildNode {m : ℕ}
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (l : Log ByteAns) (i : Fin m) (bn c : ByteNode) :
    multiHopUnifiedCalls callsFinal callsMid callsInner l (.midHop i bn) (midChildNode i c) =
      callsMid i l bn c := by
  rcases i with ⟨iv, _⟩; cases iv <;> simp [multiHopUnifiedCalls, midChildNode]

private theorem no_finalHop_child {m : ℕ}
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (chInner : Log ByteAns → ByteNode → List ByteNode)
    {l : Log ByteAns} {u c : MultiHopExtractNode m}
    (hc : c ∈ multiHopUnifiedChildren chFinal chMid chInner l u)
    (ko : Digest) (cp : ByteArray × ByteArray) : c ≠ .finalHop ko cp := by
  cases u with
  | finalHop _ _ =>
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
    cases m <;> simp [finalChildNode]
  | midHop i _ =>
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
    rcases i with ⟨iv, _⟩; cases iv <;> simp [midChildNode]
  | inner _ =>
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
    simp

/-- Exact equivalence between `MultiHopRelativizedAfter` and `RelativizedAfter` on
`multiHopUnifiedRecSystem`. -/
theorem multiHopRelativizedAfter_iff_relativizedAfter {K : Type} {m : ℕ} {AttO : Type}
    (setup : OracleComp ByteAns K)
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (goodMid : Fin m → Log ByteAns → ByteNode → Prop)
    (RInner : RecSystem ByteAns ByteNode)
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    MultiHopRelativizedAfter setup specFinal VFinal vMid goodMid RInner
        chFinal chMid callsFinal callsMid ↔
      RelativizedAfter setup (fun _ =>
        multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
          chFinal chMid callsFinal callsMid) := by
  constructor
  · intro h
    refine ⟨fun k l₀ l n hsetup hpre hAcc hG c hc hlog => ?_⟩
    cases n with
    | finalHop ko cp =>
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      simp only [multiHopUnifiedRecSystem, unified_verifyM_finalChildNode]
      simp only [multiHopUnifiedRecSystem, unified_calls_finalChildNode] at hlog
      exact h.finalStays k l₀ l ko cp hsetup hpre hAcc hG c' hc' hlog
    | midHop i bn =>
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      simp only [multiHopUnifiedRecSystem, unified_verifyM_midChildNode]
      simp only [multiHopUnifiedRecSystem, unified_calls_midChildNode] at hlog
      exact h.midStays k l₀ i l bn hsetup hpre hAcc hG c' hc' hlog
    | inner bn =>
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact h.innerRel.stays k l₀ l bn hsetup hpre hAcc hG c' hc' hlog
  · intro h
    refine ⟨fun k l₀ l ko cp hsetup hpre hAcc hG c hc hlog => ?_,
      fun k l₀ i l bn hsetup hpre hAcc hG c hc hlog => ?_,
      ⟨fun k l₀ l bn hsetup hpre hAcc hG c hc hlog =>
        h.stays k l₀ l (.inner bn) hsetup hpre hAcc hG (.inner c) (List.mem_map_of_mem hc) hlog⟩⟩
    · have hst := h.stays k l₀ l (.finalHop ko cp) hsetup hpre hAcc hG (finalChildNode m c)
        (List.mem_map_of_mem hc) (by
          simpa only [multiHopUnifiedRecSystem, unified_calls_finalChildNode] using hlog)
      simpa only [multiHopUnifiedRecSystem, unified_verifyM_finalChildNode] using hst
    · have hst := h.stays k l₀ l (.midHop i bn) hsetup hpre hAcc hG (midChildNode i c)
        (List.mem_map_of_mem hc) (by
          simpa only [multiHopUnifiedRecSystem, unified_calls_midChildNode] using hlog)
      simpa only [multiHopUnifiedRecSystem, unified_verifyM_midChildNode] using hst

/-- Any unguarded `MultiHopRelativized` lifts to `MultiHopRelativizedAfter` for every `setup` via
`RelativizedAfter.of_relativized`. -/
theorem MultiHopRelativizedAfter.of_multiHopRelativized {K : Type} {m : ℕ} {AttO : Type}
    (setup : OracleComp ByteAns K)
    {specFinal : ThreeStageOuterSpec Digest AttO}
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    {vMid : Fin m → RomVerifier ByteAns ByteNode}
    {goodMid : Fin m → Log ByteAns → ByteNode → Prop}
    {RInner : RecSystem ByteAns ByteNode}
    {chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {chMid : Fin m → Log ByteAns → ByteNode → List ByteNode}
    {callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (h : MultiHopRelativized specFinal VFinal vMid goodMid RInner chFinal chMid callsFinal callsMid) :
    MultiHopRelativizedAfter setup specFinal VFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid :=
  (multiHopRelativizedAfter_iff_relativizedAfter setup specFinal hvFinal vMid goodMid RInner
    chFinal chMid callsFinal callsMid).mpr
    (RelativizedAfter.of_relativized fun _ => h.toRelativized hvFinal)

/-- Lift an inner `RelativizedAfter setupInner (fun _ => RInner)` contract (e.g. over `twoKeySetup`)
across `pairSetup (pairSetup setupInner setupMid) setupO` into `MultiHopRelativizedAfter`. -/
theorem MultiHopRelativizedAfter.of_innerPrefix {K₁ K₂ K₃ : Type} {m : ℕ} {AttO : Type}
    {setupInner : OracleComp ByteAns K₁} {setupMid : OracleComp ByteAns K₂}
    {setupO : OracleComp ByteAns K₃}
    {specFinal : ThreeStageOuterSpec Digest AttO}
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {vMid : Fin m → RomVerifier ByteAns ByteNode}
    {goodMid : Fin m → Log ByteAns → ByteNode → Prop}
    {RInner : RecSystem ByteAns ByteNode}
    {chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {chMid : Fin m → Log ByteAns → ByteNode → List ByteNode}
    {callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hFinalStays : ∀ p l₀ l ko cp,
      Outcome (pairSetup (pairSetup setupInner setupMid) setupO) [] p l₀ → l₀ <+: l →
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        VFinal G (specFinal.attemptO ko cp) = true) →
      specFinal.OuterStmt ko cp →
      ∀ c ∈ chFinal l ko cp, CallsLogged (callsFinal l ko cp c) l →
        Outcome (finalChildVerifyM m vMid RInner.verifier c) l true l)
    (hMidStays : ∀ p l₀ (i : Fin m) l bn,
      Outcome (pairSetup (pairSetup setupInner setupMid) setupO) [] p l₀ → l₀ <+: l →
      Accepts (vMid i) l bn → goodMid i l bn →
      ∀ c ∈ chMid i l bn, CallsLogged (callsMid i l bn c) l →
        Outcome (midChildVerifyM vMid RInner.verifier i c) l true l)
    (hInner : RelativizedAfter setupInner (fun _ => RInner)) :
    MultiHopRelativizedAfter (pairSetup (pairSetup setupInner setupMid) setupO)
      specFinal VFinal vMid goodMid RInner chFinal chMid callsFinal callsMid :=
  ⟨hFinalStays, hMidStays, relativizedAfter_pairSetup_left (relativizedAfter_pairSetup_left hInner)⟩

/-- **Deterministic post-setup `(m + 1)`-hop induction:** no `BadLog` is needed on `.finalHop`. -/
theorem all_relativizedValid_multiHop_after_of_not_layerBad {K : Type} {m : ℕ} {AttO : Type}
    {setup : OracleComp ByteAns K}
    {specFinal : ThreeStageOuterSpec Digest AttO}
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO}
    {vMid : Fin m → RomVerifier ByteAns ByteNode}
    {goodMid : Fin m → Log ByteAns → ByteNode → Prop}
    {RInner : RecSystem ByteAns ByteNode}
    {chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {chMid : Fin m → Log ByteAns → ByteNode → List ByteNode}
    {callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hRel : MultiHopRelativizedAfter setup specFinal VFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid)
    {k : K} {l₀ l : Log ByteAns} {ko : Digest} {cp : ByteArray × ByteArray} {D : ℕ}
    (hsetup : Outcome setup [] k l₀) (hpre : l₀ <+: l)
    (hroot : Outcome (specFinal.verifyO (specFinal.attemptO ko cp)) l true l)
    (hgoodRoot : specFinal.OuterStmt ko cp)
    (hnbMid : ∀ i : Fin m, ¬ BadLog (vMid i) (goodMid i) l)
    (hnbInner : ¬ BadLog RInner.verifier RInner.Good l)
    (hlog : ValidTreeCallsLogged
      (multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
        chFinal chMid callsFinal callsMid)
      l (.finalHop ko cp) D) :
    let R := multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid
    ∀ (p : List ℕ) (n : MultiHopExtractNode m), p.length ≤ D →
      nodeAt R.children l (.finalHop ko cp) p = some n → RelativizedValid R l n := by
  intro R
  have hRelU := (multiHopRelativizedAfter_iff_relativizedAfter setup specFinal hvFinal vMid goodMid
    RInner chFinal chMid callsFinal callsMid).mp hRel
  suffices ∀ (j : ℕ) (p : List ℕ) (n : MultiHopExtractNode m), j ≤ D → p.length = j →
      nodeAt R.children l (.finalHop ko cp) p = some n → RelativizedValid R l n from
    fun p n hp hn => this p.length p n hp rfl hn
  intro j
  induction j with
  | zero =>
    intro p n _ hp hn
    obtain rfl : p = [] := List.eq_nil_of_length_eq_zero hp
    simp only [nodeAt, Option.some.injEq] at hn
    subst hn
    exact ⟨hroot, hgoodRoot⟩
  | succ j ih =>
    intro p n hjD hp hn
    have hne : p ≠ [] := by rintro rfl; simp at hp
    obtain ⟨q, r, rfl⟩ := exists_snoc_of_ne_nil hne
    obtain ⟨u, hu, hmem⟩ := nodeAt_snoc hn
    have hqlen : q.length = j := by simp at hp; omega
    have hvu : RelativizedValid R l u := ih q u (by omega) hqlen hu
    have hcalls : CallsLogged (R.calls l u n) l := hlog q u (by omega) hu hvu n hmem
    have hstay : Outcome (R.verifier.verifyM n) l true l :=
      hRelU.stays k l₀ l u hsetup hpre (accepts_of_outcome hvu.1) hvu.2 n hmem hcalls
    refine ⟨hstay, ?_⟩
    cases n with
    | finalHop ko' cp' =>
      exact False.elim (no_finalHop_child chFinal chMid RInner.children hmem ko' cp' rfl)
    | midHop i bn =>
      by_contra hng; exact hnbMid i ⟨bn, hstay, hng⟩
    | inner bn =>
      by_contra hng; exact hnbInner ⟨bn, hstay, hng⟩

/-- **Generic post-setup three-layer relativized-ROM extraction engine** (the `RelativizedAfter`
twin of `MultiHopRelExtract.multiHop_relativized_extract_of_bounds`, zero `ChildKnowledgeAfter`,
zero depth/branching factor). -/
theorem multiHop_relativizedAfter_extract_of_bounds {m : ℕ} {AttO K A : Type}
    {setup : OracleComp ByteAns K}
    {specFinal : ThreeStageOuterSpec Digest AttO}
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    {vMid : Fin m → RomVerifier ByteAns ByteNode}
    {goodMid : Fin m → Log ByteAns → ByteNode → Prop}
    {RInner : RecSystem ByteAns ByteNode}
    {chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {chMid : Fin m → Log ByteAns → ByteNode → List ByteNode}
    {callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {Leaf Holds : MultiHopExtractNode m → Prop}
    {Witnessed : MultiHopExtractNode m → List (MultiHopExtractNode m) → Prop}
    (hRel : MultiHopRelativizedAfter setup specFinal VFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid)
    (hAcc : AcceptedSound
      (multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
        chFinal chMid callsFinal callsMid)
      Leaf Holds Witnessed)
    (TreeFails : (Log ByteAns → MultiHopExtractNode m → Prop) →
      (Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)) →
      MultiHopExtractNode m → ℕ → Log ByteAns → Prop)
    (D : ℕ)
    (hNotFails :
      let R := multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
        chFinal chMid callsFinal callsMid
      let ch := pruneLeaves Leaf R.children
      ∀ (l : Log ByteAns) (n₀ : MultiHopExtractNode m),
        (∀ p n, p.length ≤ D → nodeAt ch l n₀ p = some n → RelativizedValid R l n) →
        (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
        (∀ l' n, RelativizedValid R l' n → ¬ Leaf n → Witnessed n (ch l' n)) →
        (∀ l' n, Leaf n → ch l' n = []) →
        ¬ TreeFails (RelativizedValid R) ch n₀ D l)
    (koOf : K → Digest) (adv : K → OracleComp ByteAns A) (output : K × A → ByteArray × ByteArray)
    (OuterAcc : (K × A) × Bool → Log ByteAns → Prop)
    {finalErr innerErr : ℝ} {midErr : Fin m → ℝ}
    (hAccFalse :
      prob (fun r l => OuterAcc r l ∧ r.2 = false)
        (experiment
          (multiHopUnifiedRomVerifier m specFinal hvFinal vMid RInner.verifier)
          (afterSetup setup adv) (fun p => .finalHop (koOf p.1) (output p))) [] = 0)
    (hFinalErr :
      prob (fun r l => OuterAcc r l ∧ ¬ specFinal.OuterStmt (koOf r.1.1) (output r.1))
        (experiment
          (multiHopUnifiedRomVerifier m specFinal hvFinal vMid RInner.verifier)
          (afterSetup setup adv) (fun p => .finalHop (koOf p.1) (output p))) [] ≤ finalErr)
    (hMidErr : ∀ i : Fin m,
      prob (fun _ l => BadLog (vMid i) (goodMid i) l)
        (experiment
          (multiHopUnifiedRomVerifier m specFinal hvFinal vMid RInner.verifier)
          (afterSetup setup adv) (fun p => .finalHop (koOf p.1) (output p))) [] ≤ midErr i)
    (hInnerErr :
      prob (fun _ l => BadLog RInner.verifier RInner.Good l)
        (experiment
          (multiHopUnifiedRomVerifier m specFinal hvFinal vMid RInner.verifier)
          (afterSetup setup adv) (fun p => .finalHop (koOf p.1) (output p))) [] ≤ innerErr) :
    let R := multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid
    let root : K × A → MultiHopExtractNode m := fun p => .finalHop (koOf p.1) (output p)
    let ch := pruneLeaves Leaf R.children
    let E₀ := experiment R.verifier (afterSetup setup adv) root
    prob (fun rl l' =>
        OuterAcc rl.1 rl.2 ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) D G) ∧
        TreeFails (RelativizedValid R) ch (root rl.1.1) D rl.2)
      (resolveTree R D (fun r => root r.1) E₀) [] ≤
      finalErr + ∑ i : Fin m, midErr i + innerErr + 1 / (2 : ℝ) ^ 256 ∧
    prob (fun r l =>
        OuterAcc r l ∧ ValidTreeCallsLogged R l (root r.1) D ∧
        TreeFails (RelativizedValid R) ch (root r.1) D l) E₀ [] ≤
      finalErr + ∑ i : Fin m, midErr i + innerErr := by
  intro R root ch E₀
  have hDet : ∀ (r : (K × A) × Bool) (l : Log ByteAns),
      Outcome E₀ [] r l → OuterAcc r l → r.2 = true → ValidTreeCallsLogged R l (root r.1) D →
      TreeFails (RelativizedValid R) ch (root r.1) D l →
      (OuterAcc r l ∧ ¬ specFinal.OuterStmt (koOf r.1.1) (output r.1)) ∨
        (∃ i : Fin m, BadLog (vMid i) (goodMid i) l) ∨
        BadLog RInner.verifier RInner.Good l := by
    intro r l hout hOA hb hlog hF
    by_cases hG : specFinal.OuterStmt (koOf r.1.1) (output r.1)
    · by_cases hM : ∃ i : Fin m, BadLog (vMid i) (goodMid i) l
      · exact Or.inr (Or.inl hM)
      · by_cases hI : BadLog RInner.verifier RInner.Good l
        · exact Or.inr (Or.inr hI)
        · have hout' : Outcome (experimentAfter (fun _ => R.verifier) setup adv root) [] r l := by
            rwa [experimentAfter_const]
          obtain ⟨l₀, _, hsetup, _, hv, hpre⟩ := outcome_experimentAfter hout'
          have hStay : Outcome (specFinal.verifyO (specFinal.attemptO (koOf r.1.1) (output r.1)))
              l true l := (hb ▸ hv).replay (List.prefix_refl _)
          have hall := all_relativizedValid_multiHop_after_of_not_layerBad hRel hsetup hpre
            hStay hG (fun i hi => hM ⟨i, hi⟩) hI hlog
          exact False.elim (hNotFails l (root r.1)
            (fun p n hp hm => hall p n hp (nodeAt_pruneLeaves hm))
            (fun l' n hv' hL => hAcc.leaf l' n (accepts_of_outcome hv'.1) hv'.2 hL)
            (fun l' n hv' hL => by
              rw [pruneLeaves_of_not_leaf hL]
              exact hAcc.inner l' n (accepts_of_outcome hv'.1) hv'.2 hL)
            (fun _ _ hL => pruneLeaves_of_leaf hL) hF)
    · exact Or.inl ⟨hOA, hG⟩
  let Bad := fun (r : (K × A) × Bool) (l : Log ByteAns) =>
    (OuterAcc r l ∧ ¬ specFinal.OuterStmt (koOf r.1.1) (output r.1)) ∨
      (∃ i : Fin m, BadLog (vMid i) (goodMid i) l) ∨
      BadLog RInner.verifier RInner.Good l
  have hBad : prob Bad E₀ [] ≤ finalErr + ∑ i : Fin m, midErr i + innerErr := by
    have h1 := prob_or_le
      (fun r l => OuterAcc r l ∧ ¬ specFinal.OuterStmt (koOf r.1.1) (output r.1))
      (fun _ l => (∃ i : Fin m, BadLog (vMid i) (goodMid i) l) ∨
        BadLog RInner.verifier RInner.Good l) E₀ []
    have h2 := prob_or_le
      (fun (_ : (K × A) × Bool) l => ∃ i : Fin m, BadLog (vMid i) (goodMid i) l)
      (fun _ l => BadLog RInner.verifier RInner.Good l) E₀ []
    have hM := prob_exists_key_le
      (fun i (_ : (K × A) × Bool) l => BadLog (vMid i) (goodMid i) l) E₀ [] hMidErr
    have hsum : prob Bad E₀ [] ≤ finalErr + ((∑ i : Fin m, midErr i) + innerErr) :=
      h1.trans (add_le_add hFinalErr (h2.trans (add_le_add hM hInnerErr)))
    linarith
  have hLog : prob (fun r l =>
        OuterAcc r l ∧ ValidTreeCallsLogged R l (root r.1) D ∧
        TreeFails (RelativizedValid R) ch (root r.1) D l) E₀ [] ≤
      finalErr + ∑ i : Fin m, midErr i + innerErr := by
    refine (prob_le_add_of_outcome
      (E₁ := fun r l => OuterAcc r l ∧ r.2 = false) (E₂ := Bad)
      fun r l hout ⟨hOA, hlog, hF⟩ => ?_).trans ?_
    · dsimp only [E₀, R, multiHopUnifiedRecSystem, root]
      rw [hAccFalse, zero_add]
      exact hBad
    · cases hb : r.2 with
      | false => exact Or.inl ⟨hOA, rfl⟩
      | true => exact Or.inr (hDet r l hout hOA hb hlog hF)
  exact ⟨prob_resolveTree_of_logged E₀ R (fun r => root r.1) D _ _ hLog, hLog⟩

/-- Combined additive error of the `m` pinned intermediate hops (`lb = 4`, strong `fixedCheckOf`)
and the inner concrete `twoKeyEntryRecSystemWeakM` subtree under total setup query bound `NS'`
(zero depth, branching-factor, or node-count factor). -/
noncomputable def multiHopAfterTailErr {m : ℕ}
    (NS' NV_O : ℕ) (mid : Fin m → MidHopPinnedSpec) (ND_I Q : ℕ)
    (WM : Fin m → ℕ) (WI : Bool → ℕ) : ℝ :=
  (∑ i : Fin m,
    (((NS' + Q) + max NV_O (mid i).verifyQueries + WM i : ℕ) : ℝ) / 2 ^ 124) +
  (((NS' + Q) + max NV_O ND_I + max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123

/-- Shared post-setup `(m + 1)`-hop extraction engine parameterized by an *explicit* `specFinal`
(so transparent EP1 theorems expose `outerTransparentImportedSpec` directly with zero opacity) and
the concrete `FixedCheckM.twoKeyEntryRecSystemWeakM` (zero existential `vA, vV`). -/
theorem multiHop_relativizedAfter_extract_spec_core {m : ℕ} {AttO : Type}
    (hm : m ≤ 2 ^ 8) (mid : Fin m → MidHopPinnedSpec) (hLast : ShippedNarrowHop)
    (pins : Fin m → OuterHopPin)
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (hQFinal : specFinal.queryBoundSetupO + specFinal.queryBoundVerifyO ≤ 2 ^ 36)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (idxA : ℕ) (s₀ : Digest) :
    let PA := aiurProfile kA
    let PV := aiurProfile kV
    let sysA' := sysA.withFixedCommit default
    let sysV' := sysV.withFixedCommit default
    let NS_I := fixedRootQueries starkModel sysA' TA + fixedRootQueries starkModel sysV' TV
    let ND_I := max (nodeQueries PA sysA' TA) (nodeQueries PV sysV' TV)
    let setupPre := pairSetup (twoKeySetup sysA' TA sysV' TV) (midHopsSetup mid)
    let setup := pairSetup setupPre specFinal.setupO
    let NSPre := NS_I + ∑ i : Fin m, (mid i).setupQueries
    let NS' := NSPre + specFinal.queryBoundSetupO
    ∃ (vmMid : Fin m → Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvMid : ∀ i : Fin m, ComputesByteVerifier
        (fixedCheckOf (mid i).P (mid i).key (mid i).sys (mid i).T) (mid i).verifyQueries (vmMid i)),
      let vMid : Fin m → RomVerifier ByteAns ByteNode :=
        fun i => midHopNodeVerifier (mid i).P (mid i).key proofMessagesBytes (hvMid i)
      let goodMid : Fin m → Log ByteAns → ByteNode → Prop :=
        fun i => midHopGood (mid i).P (mid i).key (mid i).sys (mid i).T (mid i).pre.theta
      ∀ (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
        (chInner : Log ByteAns → ByteNode → List ByteNode)
        (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
        (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let RInner := twoKeyEntryRecSystemWeakM PA PV kA kV proofMessagesBytes
          sysA' sysV' TA TV idxA chInner callsInner
        let R := multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
          chFinal chMid callsFinal callsMid
        let ch := pruneLeaves (MultiHopExtractLeaf m kA kV) R.children
        MultiHopRelativizedAfter setup specFinal VFinal vMid goodMid RInner
          chFinal chMid callsFinal callsMid →
        ∀ (HoldsInner : ByteNode → Prop) (WitnessedInner : ByteNode → List ByteNode → Prop),
        (∀ l ko cp,
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            VFinal G (specFinal.attemptO ko cp) = true) →
          specFinal.OuterStmt ko cp →
          ∃ childBn : ByteNode, chFinal l ko cp = [childBn] ∧ FinalHopStepWitnessed hLast cp childBn) →
        (∀ (i : Fin m) l bn,
          Accepts (vMid i) l bn → goodMid i l bn →
          ∃ childBn : ByteNode, chMid i l bn = [childBn] ∧ MidHopStepWitnessed (pins i) bn childBn) →
        AcceptedSound RInner (IsVmNode kA kV) HoldsInner WitnessedInner →
        ∀ (TreeFails : (Log ByteAns → MultiHopExtractNode m → Prop) →
            (Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)) →
            MultiHopExtractNode m → ℕ → Log ByteAns → Prop) (D : ℕ),
        (∀ (l : Log ByteAns) (n₀ : MultiHopExtractNode m),
          (∀ p n, p.length ≤ D → nodeAt ch l n₀ p = some n → RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → MultiHopExtractLeaf m kA kV n →
            MultiHopLiftHolds m HoldsInner n) →
          (∀ l' n, RelativizedValid R l' n → ¬ MultiHopExtractLeaf m kA kV n →
            MultiHopWitnessedRelOf hLast pins WitnessedInner n (ch l' n)) →
          (∀ l' n, MultiHopExtractLeaf m kA kV n → ch l' n = []) →
          ¬ TreeFails (RelativizedValid R) ch n₀ D l) →
        ∀ (A : Type) (adv : ((Digest × Digest) × (Fin m → Digest)) × ByteArray → OracleComp ByteAns A)
          (Q : ℕ) (WM : Fin m → ℕ) (WI : Bool → ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ (i : Fin m) p, (adv p).QueryCost (mid i).load (WM i)) →
          (∀ (b : Bool) p, (adv p).QueryCost (twoKeyLoad PA PV b) (WI b)) →
          ∀ (output : ((Digest × Digest) × (Fin m → Digest)) × A → ByteArray × ByteArray)
            (finalErr : ℝ),
          let root : (((Digest × Digest) × (Fin m → Digest)) × Digest) × A → MultiHopExtractNode m :=
            fun p => .finalHop p.1.2 (output (p.1.1, p.2))
          let E₀ := experiment R.verifier
            (afterSetup setup (fun p => adv (p.1, specFinal.vkBytesO p.2))) root
          prob (fun out l =>
              specFinal.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specFinal.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specFinal.verifyO
              (specFinal.setupO.bind fun ko =>
                (jointOuterAdv setupPre adv (specFinal.vkBytesO ko)).bind fun ka => .pure (ko, ka))
              (fun p => specFinal.attemptO p.1 (output p.2))) [] ≤ finalErr →
          (∀ {out : (Digest × (((Digest × Digest) × (Fin m → Digest)) × A)) × Bool}
              {l : Log ByteAns},
            Outcome (byteExperiment specFinal.verifyO
              (specFinal.setupO.bind fun ko =>
                (jointOuterAdv setupPre adv (specFinal.vkBytesO ko)).bind fun ka => .pure (ko, ka))
              (fun p => specFinal.attemptO p.1 (output p.2))) [] out l →
            specFinal.OuterAccepts out.1.1 (output out.1.2) l → out.2 = true) →
          let tailErr := multiHopAfterTailErr NS' specFinal.queryBoundVerifyO mid ND_I Q WM WI
          prob (fun rl l' =>
              specFinal.OuterAccepts rl.1.1.1.2 (output (rl.1.1.1.1, rl.1.1.2)) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (root rl.1.1) D G) ∧
              TreeFails (RelativizedValid R) ch (root rl.1.1) D rl.2)
            (resolveTree R D (fun r => root r.1) E₀) [] ≤
            finalErr + tailErr + 1 / (2 : ℝ) ^ 256 ∧
          prob (fun r l =>
              specFinal.OuterAccepts r.1.1.2 (output (r.1.1.1, r.1.2)) l ∧
              ValidTreeCallsLogged R l (root r.1) D ∧
              TreeFails (RelativizedValid R) ch (root r.1) D l) E₀ [] ≤
            finalErr + tailErr := by
  intro PA PV sysA' sysV' NS_I ND_I setupPre setup NSPre NS'
  choose _ _ vmMid hvMid _ hMidSetup using fun i : Fin m =>
    midHop_simKnowledgeSound_bits_124 (mid i) proofMessagesBytes s₀
  have hSPre : setupPre.QueryBound NSPre :=
    queryBound_pairSetup
      (queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
        (queryBound_keygenRootComp .v6Batch _ _))
      (queryBound_midHopsSetup mid)
  have hSetup : setup.QueryBound NS' := queryBound_pairSetup hSPre specFinal.setupO_queryBound
  have h45 := twoKeyWeak_ns_add_nd_le_pow45 hdecA hchkA hsA hdecV hchkV hsV
  have hMidSum : (∑ i : Fin m, (mid i).setupQueries) ≤ 2 ^ 42 :=
    (midHopsSetup_sum_le mid).trans (by
      have := Nat.mul_le_mul_right (2 ^ 34) hm
      exact this.trans (by norm_num))
  refine ⟨vmMid, hvMid, ?_⟩
  intro vMid goodMid chFinal chMid chInner callsFinal callsMid callsInner RInner R ch hRel
    HoldsInner WitnessedInner hFinalWit hMidWit hInnerAcc TreeFails D hNotFails
    A adv Q WM WI hQ hWM hWI output finalErr root E₀ hOuter hAccTrue tailErr
  have hE₀Eq : E₀ =
      (pairSetup setupPre specFinal.setupO).bind fun p =>
        (adv (p.1, specFinal.vkBytesO p.2)).bind fun a =>
          (specFinal.verifyO (specFinal.attemptO p.2 (output (p.1, a)))).bind fun okO =>
            .pure ((p, a), okO) := by
    simp only [E₀, Ix.Cert.Aggr.Recursion.experiment, afterSetup, setup, R,
      multiHopUnifiedRecSystem, multiHopUnifiedRomVerifier, root, bind_assoc, pure_bind]
  have hOuterE₀ : prob (fun out l =>
      specFinal.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧
      ¬ specFinal.OuterStmt out.1.1.2 (output (out.1.1.1, out.1.2))) E₀ [] ≤ finalErr := by
    rw [hE₀Eq, prob_threeStage_outerEvent_eq setupPre specFinal adv output
      (fun out l => specFinal.OuterAccepts out.1.1 (output out.1.2) l ∧
        ¬ specFinal.OuterStmt out.1.1 (output out.1.2))
      (fun out l₁ l₂ hl => and_congr
        (specFinal.outerAccepts_dlookup out.1.1 (output out.1.2) () l₁ l₂ hl) Iff.rfl)]
    exact hOuter
  have hAccFalse : prob (fun out l =>
      specFinal.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧ out.2 = false) E₀ [] = 0 := by
    rw [hE₀Eq]
    exact prob_threeStage_accepts_false_eq_zero setupPre specFinal adv output hAccTrue
  have hQB_E₀ : E₀.QueryBound ((NS' + Q) + specFinal.queryBoundVerifyO) :=
    queryBound_multiHopRoot_exp specFinal hvFinal vMid RInner.verifier hSetup
      (fun p => hQ (p.1, specFinal.vkBytesO p.2)) Prod.snd (fun p => output (p.1.1, p.2))
  have hMidErr : ∀ i : Fin m,
      prob (fun _ l => BadLog (vMid i) (goodMid i) l) E₀ [] ≤
        (((NS' + Q) + max specFinal.queryBoundVerifyO (mid i).verifyQueries + WM i : ℕ) : ℝ) /
          2 ^ 124 := by
    intro i
    have hiLe : (mid i).setupQueries ≤ ∑ j : Fin m, (mid j).setupQueries :=
      Finset.single_le_sum (f := fun j : Fin m => (mid j).setupQueries)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hiVer := midHop_verifyQueries_le_pow46 (mid i)
    have hCost := queryCost_multiHopRoot_exp specFinal hvFinal vMid RInner.verifier
      (mid i).load_le hSetup (fun p => hWM i (p.1, specFinal.vkBytesO p.2))
      Prod.snd (fun p => output (p.1.1, p.2))
    exact hMidSetup i _ E₀ NS' (max specFinal.queryBoundVerifyO (mid i).verifyQueries) Q (WM i)
      (by omega)
      (by dsimp only [NS', NSPre, NS_I, sysA', sysV']; omega)
      (hQB_E₀.mono (by omega))
      (hCost.mono (Nat.add_le_add le_rfl
        (Nat.mul_le_mul_right _ (le_max_left specFinal.queryBoundVerifyO (mid i).verifyQueries))))
  have hInnerErr :
      prob (fun _ l => BadLog RInner.verifier RInner.Good l) E₀ [] ≤
        (((NS' + Q) + max specFinal.queryBoundVerifyO ND_I + max (WI true) (WI false) : ℕ) : ℝ) /
          2 ^ 123 := by
    refine twoKeyEntryRecSystemWeakM_badLog_setup_le_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀ idxA chInner callsInner E₀
      NS' (max specFinal.queryBoundVerifyO ND_I) Q WI
      (by dsimp only [NS', NSPre, NS_I, ND_I, PA, PV, sysA', sysV']; omega)
      (by dsimp only [NS', NSPre, NS_I, ND_I, PA, PV, sysA', sysV']; omega)
      (hQB_E₀.mono (by omega)) fun b => ?_
    have hCost := queryCost_multiHopRoot_exp specFinal hvFinal vMid RInner.verifier
      (fun x => transcriptLoad_le .v6Batch ((bif b then PA else PV).bounds.shards + 1) x)
      hSetup (fun p => hWI b (p.1, specFinal.vkBytesO p.2))
      Prod.snd (fun p => output (p.1.1, p.2))
    exact hCost.mono (Nat.add_le_add le_rfl
      (Nat.mul_le_mul_right _ (le_max_left specFinal.queryBoundVerifyO ND_I)))
  obtain ⟨hbRes, hbLog⟩ := multiHop_relativizedAfter_extract_of_bounds hvFinal hRel
    (multiHop_acceptedSound_of_layers hvFinal hFinalWit hMidWit hInnerAcc)
    TreeFails D hNotFails Prod.snd (fun p => adv (p.1, specFinal.vkBytesO p.2))
    (fun p => output (p.1.1, p.2))
    (fun r l => specFinal.OuterAccepts r.1.1.2 (output (r.1.1.1, r.1.2)) l)
    hAccFalse hOuterE₀ hMidErr hInnerErr
  exact ⟨hbRes.trans_eq (by dsimp only [tailErr, multiHopAfterTailErr]; ring),
         hbLog.trans_eq (by dsimp only [tailErr, multiHopAfterTailErr]; ring)⟩

/-- **4-hop (`compactFourHops = 3 + 1`) post-setup relativized-ROM extraction with
`fixed_ixvm_aggr` `AcceptedSound` discharged internally** (zero `ChildKnowledgeAfter`, zero
existential `vA, vV`, zero depth/branching factor). Parameterized by `mid : Fin 3 → MidHopPinnedSpec`
(`stage1Pinning = true`, `lb = 4`, strong `fixedCheckOf`) and terminal `hLast : ShippedNarrowHop`
(covering transparent `"compact-lb5"`/`"balanced-lb5"` and hiding modes), over
`setup = pairSetup (pairSetup (twoKeySetup ...) (midHopsSetup mid)) pkg.spec.setupO`. -/
theorem fourHop_relativizedAfter_extract_fixed_ixvm_aggr
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (mid : Fin 3 → MidHopPinnedSpec) (hLast : ShippedNarrowHop)
    (pins : Fin 3 → OuterHopPin)
    (hBindPins : PinnedMidKeysBindPins (fun i => (mid i).vkBytes) pins)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    (s₀ : Digest) :
    let PA := aiurProfile kA
    let PV := aiurProfile kV
    let sysA' := sysA.withFixedCommit default
    let sysV' := sysV.withFixedCommit default
    let NS_O := hLast.toCompressWrapNarrowHop.setupQueries
    let NV_O := hLast.toCompressWrapNarrowHop.verifyQueries
    let NS_I := fixedRootQueries starkModel sysA' TA + fixedRootQueries starkModel sysV' TV
    let ND_I := max (nodeQueries PA sysA' TA) (nodeQueries PV sysV' TV)
    let NSPre := NS_I + ∑ i : Fin 3, (mid i).setupQueries
    let setupPre := pairSetup (twoKeySetup sysA' TA sysV' TV) (midHopsSetup mid)
    let sel := fixedWeakSelector (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV) P hchkA hsA linkA
    ∃ (pkg : ShippedFinalHopExtractPackage hLast)
      (vmMid : Fin 3 → Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvMid : ∀ i : Fin 3, ComputesByteVerifier
        (fixedCheckOf (mid i).P (mid i).key (mid i).sys (mid i).T) (mid i).verifyQueries (vmMid i)),
      let vMid : Fin 3 → RomVerifier ByteAns ByteNode :=
        fun i => midHopNodeVerifier (mid i).P (mid i).key proofMessagesBytes (hvMid i)
      let goodMid : Fin 3 → Log ByteAns → ByteNode → Prop :=
        fun i => midHopGood (mid i).P (mid i).key (mid i).sys (mid i).T (mid i).pre.theta
      let setup := pairSetup setupPre pkg.spec.setupO
      ∀ (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (chMid : Fin 3 → Log ByteAns → ByteNode → List ByteNode)
        (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
        (callsMid : Fin 3 → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let RInner := twoKeyEntryRecSystemWeakM PA PV kA kV proofMessagesBytes
          sysA' sysV' TA TV idxA sel.children callsInner
        let R := multiHopUnifiedRecSystem pkg.spec pkg.hv vMid goodMid RInner
          chFinal chMid callsFinal callsMid
        let ch := pruneLeaves (MultiHopExtractLeaf 3 kA kV) R.children
        MultiHopRelativizedAfter setup pkg.spec pkg.V vMid goodMid RInner
          chFinal chMid callsFinal callsMid →
        (∀ l ko cp,
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            pkg.V G (pkg.spec.attemptO ko cp) = true) →
          pkg.spec.OuterStmt ko cp →
          ∃ childBn : ByteNode, chFinal l ko cp = [childBn] ∧ FinalHopStepWitnessed hLast cp childBn) →
        (∀ (i : Fin 3) l bn,
          Accepts (vMid i) l bn → goodMid i l bn →
          ∃ childBn : ByteNode, chMid i l bn = [childBn] ∧ MidHopStepWitnessed (pins i) bn childBn) →
        ∀ (A : Type) (adv : ((Digest × Digest) × (Fin 3 → Digest)) × ByteArray → OracleComp ByteAns A)
          (Q WO : ℕ) (WM : Fin 3 → ℕ) (WI : Bool → ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          (∀ (i : Fin 3) p, (adv p).QueryCost (mid i).load (WM i)) →
          (∀ (b : Bool) p, (adv p).QueryCost (twoKeyLoad PA PV b) (WI b)) →
          ∀ (output : ((Digest × Digest) × (Fin 3 → Digest)) × A → ByteArray × ByteArray)
            (vkDig cb : Fin compactFourHops → ByteArray)
            (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base) (d : ℕ),
          let workFinal : ℝ :=
            (((NS_O + (NSPre + Q)) + NV_O +
              (if hLast.isTransparent then NSPre * 2 + WO else 0) : ℕ) : ℝ)
          let tailErr : ℝ := multiHopAfterTailErr (NSPre + NS_O) NV_O mid ND_I Q WM WI
          let root : (((Digest × Digest) × (Fin 3 → Digest)) × Digest) × A → MultiHopExtractNode 3 :=
            fun p => .finalHop p.1.2 (output (p.1.1, p.2))
          let E₀ := experiment R.verifier
            (afterSetup setup (fun p => adv (p.1, pkg.spec.vkBytesO p.2))) root
          let pRes := prob (fun rl l' =>
              pkg.spec.OuterAccepts rl.1.1.1.2 (output (rl.1.1.1.1, rl.1.1.2)) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (root rl.1.1) (compactFourHops + d) G) ∧
              PinnedMultiHopExtractedFails (fun i => (mid i).vkBytes) hLast pins preparedA
                claimArgsOf (FixedExecChildren s kb tbl linkA.cert) kA kV vkDig cb R_final
                InnerFails (RelativizedValid R) ch (root rl.1.1) d rl.2)
            (resolveTree R (compactFourHops + d) (fun r => root r.1) E₀) []
          let pLog := prob (fun r l =>
              pkg.spec.OuterAccepts r.1.1.2 (output (r.1.1.1, r.1.2)) l ∧
              ValidTreeCallsLogged R l (root r.1) (compactFourHops + d) ∧
              PinnedMultiHopExtractedFails (fun i => (mid i).vkBytes) hLast pins preparedA
                claimArgsOf (FixedExecChildren s kb tbl linkA.cert) kA kV vkDig cb R_final
                InnerFails (RelativizedValid R) ch (root r.1) d l) E₀ []
          (hLast.isTransparent = true → pRes ≤ workFinal / 2 ^ 124 + tailErr + 1 / (2 : ℝ) ^ 256) ∧
          pRes ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr + 1 / (2 : ℝ) ^ 256 ∧
          pRes ≤ workFinal / 2 ^ 123 + tailErr + 1 / (2 : ℝ) ^ 256 ∧
          (hLast.isTransparent = true → pLog ≤ workFinal / 2 ^ 124 + tailErr) ∧
          pLog ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr ∧
          pLog ≤ workFinal / 2 ^ 123 + tailErr := by
  intro PA PV sysA' sysV' NS_O NV_O NS_I ND_I NSPre setupPre sel
  obtain ⟨pkg⟩ := shippedNarrowHop_toExtractPackage hLast
  have hQFinal : pkg.spec.queryBoundSetupO + pkg.spec.queryBoundVerifyO ≤ 2 ^ 36 := by
    rw [pkg.setupQ_eq, pkg.verifyQ_eq]
    exact shippedNarrowHop_queries_le_pow36 hLast
  have hSPre : setupPre.QueryBound NSPre :=
    queryBound_pairSetup
      (queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
        (queryBound_keygenRootComp .v6Batch _ _))
      (queryBound_midHopsSetup mid)
  obtain ⟨vmMid, hvMid, hCore⟩ := multiHop_relativizedAfter_extract_spec_core
    (by decide : 3 ≤ 2 ^ 8) mid hLast pins pkg.spec pkg.hv hQFinal
    P.decA hchkA hsA P.decV hchkV hsV idxA s₀
  refine ⟨pkg, vmMid, hvMid, ?_⟩
  intro vMid goodMid setup chFinal chMid callsFinal callsMid callsInner RInner R ch hRel
    hFinalWit hMidWit A adv Q WO WM WI hQ hWO hWM hWI output vkDig cb R_final d
    workFinal tailErr root E₀ pRes pLog
  have hInnerAcc := acceptedSound_aggrWitnessedRelFor_fixed_weak preparedA hsrc hfind
    (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV) P hchkA hsA linkA hchkV hsV callsInner
  have hOuterErr :
      prob (fun out l => pkg.spec.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ pkg.spec.OuterStmt out.1.1 (output out.1.2))
        (byteExperiment pkg.spec.verifyO
          (pkg.spec.setupO.bind fun ko =>
            (jointOuterAdv setupPre adv (pkg.spec.vkBytesO ko)).bind fun ka => .pure (ko, ka))
          (fun p => pkg.spec.attemptO p.1 (output p.2))) [] ≤
        (if hLast.isTransparent then workFinal / 2 ^ 124
         else workFinal / (2 : ℝ) ^ (123.7 : ℝ)) := by
    by_cases ht : hLast.isTransparent = true
    · simp only [ht, ↓reduceIte, workFinal]
      exact pkg.sound_124_of_transparent ht _ (jointOuterAdv setupPre adv)
        (NSPre + Q) (NSPre * 2 + WO)
        (jointOuterAdv_queryBound hSPre hQ)
        (jointOuterAdv_queryCost_v6Single hSPre hWO) output
    · have hf : hLast.isTransparent = false := Bool.eq_false_iff.mpr ht
      have h := pkg.sound_123_7 _ (jointOuterAdv setupPre adv)
        (NSPre + Q) (NSPre * 2 + WO)
        (jointOuterAdv_queryBound hSPre hQ)
        (jointOuterAdv_queryCost_v6Single hSPre hWO) output
      simp only [hf, Bool.false_eq_true, ↓reduceIte, workFinal] at h ⊢
      exact h
  obtain ⟨hbRes, hbLog⟩ := hCore chFinal chMid sel.children callsFinal callsMid callsInner hRel _ _
    hFinalWit hMidWit hInnerAcc
    (fun Valid' ch' n₀ _ l => PinnedMultiHopExtractedFails (fun i => (mid i).vkBytes) hLast pins
      preparedA claimArgsOf (FixedExecChildren s kb tbl linkA.cert) kA kV vkDig cb R_final
      InnerFails Valid' ch' n₀ d l)
    ((3 + 1) + d)
    (fun l n₀ hall hleaf hwit hprune => by
      cases n₀ with
      | finalHop ko cp =>
        refine not_pinnedMultiHopExtractedFails_of_valid hΩ hAggrKey hBindPins hImp hall ?_ ?_ hprune
        · intro l' n hv hL
          cases n with
          | finalHop _ _ => exact False.elim hL
          | midHop _ _ => exact False.elim hL
          | inner bn => exact hLeafSound bn hL (hleaf l' (.inner bn) hv hL)
        · intro l' n hv hnL
          exact (multiHopWitnessedRelOf_aggr_iff _ _ _ _ _ _ _ _ _).mp (hwit l' n hv hnL)
      | midHop _ _ => exact id
      | inner _ => exact id)
    A adv Q WM WI hQ hWM hWI output _ hOuterErr
    (fun {_ _} hout hOA => pkg.acc_implies_true (jointOuterAdv setupPre adv) output hout hOA)
  have hTailEq : multiHopAfterTailErr (NSPre + pkg.spec.queryBoundSetupO)
      pkg.spec.queryBoundVerifyO mid ND_I Q WM WI = tailErr := by
    rw [pkg.setupQ_eq, pkg.verifyQ_eq]
  rw [hTailEq] at hbRes hbLog
  change pRes ≤ _ at hbRes
  change pLog ≤ _ at hbLog
  obtain ⟨h124_1237, h1237_123, -⟩ :=
    outer_div_bits_chain (Nat.cast_nonneg _ : (0 : ℝ) ≤ workFinal)
  change workFinal / (2 : ℝ) ^ 124 ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) at h124_1237
  change workFinal / (2 : ℝ) ^ (123.7 : ℝ) ≤ workFinal / (2 : ℝ) ^ 123 at h1237_123
  have hRes1237 : pRes ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr + 1 / (2 : ℝ) ^ 256 := by
    by_cases ht : hLast.isTransparent = true
    · simp only [ht, ↓reduceIte] at hbRes
      exact hbRes.trans (add_le_add (add_le_add h124_1237 le_rfl) le_rfl)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hbRes
      exact hbRes
  have hLog1237 : pLog ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr := by
    by_cases ht : hLast.isTransparent = true
    · simp only [ht, ↓reduceIte] at hbLog
      exact hbLog.trans (add_le_add h124_1237 le_rfl)
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hbLog
      exact hbLog
  exact ⟨fun ht => by simp only [ht, ↓reduceIte] at hbRes; exact hbRes,
         hRes1237,
         hRes1237.trans (add_le_add (add_le_add h1237_123 le_rfl) le_rfl),
         fun ht => by simp only [ht, ↓reduceIte] at hbLog; exact hbLog,
         hLog1237,
         hLog1237.trans (add_le_add h1237_123 le_rfl)⟩

/-! ## Section 4: 1-Hop `ChildKnowledgeAfter`-Free EP1 Claim Extraction (`OuterClaimPinned`) -/

/-- **1-hop `ChildKnowledgeAfter`-free strict-frame ROM extraction bound** (concrete
`FixedCheckM.twoKeyEntryRecSystemWeakM`, post-setup `OuterRelativizedAfter` over
`pairSetup (twoKeySetup ...) specO.setupO`, named extractor
`(RelativizedValid R, pruneLeaves (OuterExtractLeaf kA kV) R.children)`). -/
def Ep1SingleHopRelFrameExtractBound
    (Pf : Profile) (keyO : Key) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (vkV vkA : ByteArray) (tbl : FlatIxvmTables)
    (kA kV : Key) (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks)
    {rootA rootV : Digest} (idxA idxV : Nat) {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
  let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
    fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble
  let setupI := twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV
  let sel := fixedWeakSelector (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV) P hchkA hsA linkA
  let NS_I := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
    fixedRootQueries starkModel (sysV.withFixedCommit default) TV
  ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO),
    let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
      (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
    let setup := pairSetup setupI specO.setupO
    ∀ (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
      (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
      (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns),
      let R_inner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA sel.children innerCalls
      let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
      let ch := pruneLeaves (OuterExtractLeaf kA kV) R.children
      (∀ l ko cp,
        Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
        OuterMirrorLenientHolds (preambleOf cp) →
        ∃ rootInner : ByteNode,
          outerChildren l ko cp = [rootInner] ∧ OuterCompactStepWitnessed preambleOf cp rootInner) →
      OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls →
      ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ (WI : Bool → ℕ),
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ (frameOf : (Digest × Digest) × A → ByteArray) (d : ℕ),
        let output : (Digest × Digest) × A → ByteArray × ByteArray := ep1FrameOutput frameOf
        let rootO : ((Digest × Digest) × Digest) × A → OuterExtractNode :=
          fun p => .outer p.1.2 (output (p.1.1, p.2))
        let E₃ := experiment R.verifier
          (afterSetup setup (fun p => adv (p.1, specO.vkBytesO p.2))) rootO
        let workO : ℝ := (((NTO + (NS_I + Q)) + (NTO + NO) + (NS_I * 2 + WO) : ℕ) : ℝ)
        let workI : ℝ :=
          (((NS_I + NTO + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ)
        prob (fun rl l' =>
            ∃ claimBytes compactBytes,
              decodeEp1Frame (frameOf (rl.1.1.1.1, rl.1.1.2)) =
                some (encodeKey (keyWith keyO rl.1.1.1.2), claimBytes, compactBytes) ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, rl.2.dlookup x = some y → G x = y) ∧
                ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
                  (encodeKey (keyWith keyO rl.1.1.1.2))
                  (ep1OuterClaims claimBytes) compactBytes = true) ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2
                  (.outer rl.1.1.1.2 (ep1OuterClaims claimBytes, compactBytes)) (1 + d) G) ∧
              ¬ Ep1ExtractedInnerValid preambleOf preparedA claimArgsOf
                  (FixedExecChildren s vkV tbl linkA.cert) kA kV claimBytes InnerFails
                  (RelativizedValid R) ch
                  (.outer rl.1.1.1.2 (ep1OuterClaims claimBytes, compactBytes)) d rl.2)
          (resolveTree R (1 + d) (fun r => rootO r.1) E₃) [] ≤
          workO / 2 ^ 124 + workI / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ∧
        prob (fun r l =>
            ∃ claimBytes compactBytes,
              decodeEp1Frame (frameOf (r.1.1.1, r.1.2)) =
                some (encodeKey (keyWith keyO r.1.1.2), claimBytes, compactBytes) ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
                  (encodeKey (keyWith keyO r.1.1.2))
                  (ep1OuterClaims claimBytes) compactBytes = true) ∧
              ValidTreeCallsLogged R l
                (.outer r.1.1.2 (ep1OuterClaims claimBytes, compactBytes)) (1 + d) ∧
              ¬ Ep1ExtractedInnerValid preambleOf preparedA claimArgsOf
                  (FixedExecChildren s vkV tbl linkA.cert) kA kV claimBytes InnerFails
                  (RelativizedValid R) ch
                  (.outer r.1.1.2 (ep1OuterClaims claimBytes, compactBytes)) d l) E₃ [] ≤
          workO / 2 ^ 124 + workI / 2 ^ 123

/-- Shared 1-hop `ChildKnowledgeAfter`-free Endpoint 1 conclusion pairing concrete strict-frame
acceptance, pinned `ep1Allowed` / `ep1Statement` / `batchClaimsFp` facts, and
`Ep1SingleHopRelFrameExtractBound`. -/
def Ep1SingleHopRelCombinedConclusion
    (profile : String) (Pf : Profile) (pinnedVkHash : Blake3.Blake3Hash)
    (bs : ByteArray)
    (keyO : Key) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (vkV vkA : ByteArray) (tbl : FlatIxvmTables)
    (kA kV : Key) (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks)
    {rootA rootV : Digest} (idxA idxV : Nat) {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ∃ vkBytes claimBytes compactBytes,
    decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
    Blake3.Pure.hash vkBytes = pinnedVkHash ∧
    outerAcceptsStrict false profile vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
    Pf.verifyCompactSingleBytesOf keyedDigest vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
    outerFixedActiveOk vkBytes compactBytes = true ∧
    outerClaimOkWideWithEntry ep1RecursionEntryIndex (ep1OuterClaims claimBytes)
      (digestBytes pinnedAggrCVkDigest) (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
    outerClaimOk (ep1OuterClaims claimBytes)
      (digestBytes pinnedAggrCVkDigest) (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
    ep1Allowed =
      _root_.Aggr.allowedOfDigests
        (_root_.Address.b2m16Pure vkV).hash 0
        (_root_.Address.b2m16Pure (encodeKey kA)).hash 0 ∧
    ep1Statement claimBytes =
      ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0 claimBytes ∧
    (∀ dO : Digest, vkBytes = encodeKey (keyWith keyO dO) →
      batchClaimsFp (compactSingleOf (keyWith keyO default).compactShape
        (ep1OuterClaims claimBytes) compactBytes).preamble =
        [(1 : Fp) :: (recursionEntryIndex : Fp) ::
          (List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (encodeKey kA))) ++
           List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (ep1Statement claimBytes))))] ∧
      (∀ l : Log ByteAns, (∀ x y, l.dlookup x = some y → keyedDigest x = y) →
        ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO dO))
            (ep1OuterClaims claimBytes) compactBytes = true)) ∧
    Ep1SingleHopRelFrameExtractBound Pf keyO sysO TO preparedA vkV vkA tbl kA kV sysA sysV TA TV
      idxA idxV P hchkA hsA linkA InnerFails

/-- Lift `outer_relativizedAfter_extract_fixed_ixvm_aggr` directly to the claim-binding strict-frame
bound `Ep1SingleHopRelFrameExtractBound`. -/
theorem ep1SingleHopRelFrame_of_fixed_ixvm_aggr
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {vkV vkA : ByteArray} {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Ep1SingleHopRelFrameExtractBound Pf keyO sysO TO preparedA vkV vkA tbl kA kV sysA sysV TA TV
      idxA idxV P hchkA hsA linkA InnerFails := by
  obtain ⟨-, vO, hvO, hBody⟩ := outer_relativizedAfter_extract_fixed_ixvm_aggr hΩ hP hpre LO hret
    hsysO hckO hwO hrootO hkcO preparedA hsrc hfind P hchkA hsA linkA hchkV hsV hAggrKey
    hLeafSound InnerFails hImp default
  refine ⟨vO, hvO, ?_⟩
  intro specO setup innerCalls outerChildren outerCalls R_inner R ch hOuterWit hRel
    A adv Q WO hQ hWO WI hWI frameOf d output rootO E₃ workO workI
  obtain ⟨-, -, -, -, hProb⟩ := hBody innerCalls outerChildren outerCalls hOuterWit hRel
  obtain ⟨hRes, hLog⟩ := hProb A adv Q WO hQ hWO WI hWI output d
  have hdecO := decodeKey_encodeKey_keyWith hrootO hckO hwO
  refine ⟨le_trans (prob_mono ?_ _ []) hRes, le_trans (prob_mono ?_ _ []) hLog⟩
  · rintro rl l' ⟨claimBytes, compactBytes, hdecF, ⟨G, hGlog, hStrict⟩, hCon, hNotEp1⟩
    have hout : output (rl.1.1.1.1, rl.1.1.2) = (ep1OuterClaims claimBytes, compactBytes) := by
      simp [output, ep1FrameOutput, hdecF]
    have hPlain := (verifyCompactSingleBytesOf_of_strict hStrict).1
    dsimp only [rootO]
    rw [hout]
    exact ⟨⟨G, hGlog, hPlain⟩, hCon, fun hWit =>
      hNotEp1 (ep1ExtractedInnerValid_of_not_outerExtractedInnerFails hkA (hdecO _) hPlain
        (not_not.mpr hWit))⟩
  · rintro r l ⟨claimBytes, compactBytes, hdecF, ⟨G, hGlog, hStrict⟩, hLogged, hNotEp1⟩
    have hout : output (r.1.1.1, r.1.2) = (ep1OuterClaims claimBytes, compactBytes) := by
      simp [output, ep1FrameOutput, hdecF]
    have hPlain := (verifyCompactSingleBytesOf_of_strict hStrict).1
    dsimp only [rootO]
    rw [hout]
    exact ⟨⟨G, hGlog, hPlain⟩, hLogged, fun hWit =>
      hNotEp1 (ep1ExtractedInnerValid_of_not_outerExtractedInnerFails hkA (hdecO _) hPlain
        (not_not.mpr hWit))⟩

private theorem ep1_claim_1hop_rel_core
    {profile : String} {Pf : Profile} {pre : Preset} {pinnedVkHash : Blake3.Blake3Hash}
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hpure : Blake3.Pure.hash vkBytes = pinnedVkHash)
    (hacc : outerAcceptsStrict false profile vkBytes (ep1OuterClaims claimBytes) compactBytes = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {vkA : ByteArray} {tbl : FlatIxvmTables} {kA : Key}
    {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA : Nat} {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1SingleHopRelCombinedConclusion profile Pf pinnedVkHash bs keyO sysO TO preparedA vkV vkA tbl
      kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
    (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
       (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
       (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
       (Dep : _root_.Address → _root_.Address → Prop),
      Ep1SingleHopRelCombinedConclusion profile Pf pinnedVkHash bs keyO sysO TO preparedA vkV vkA tbl
        kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hArt, hPinFacts, hClaimLen, hchkV, hLeaf⟩ :=
    compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto
      Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  have hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
        idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn := fun _ _ hH hVm dd hcl =>
    ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (hLeaf (hH hVm dd hcl))
  obtain ⟨hPlain, -, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf hP hacc
  have mkComb : ∀ InnerFails,
      (∀ chI n₀ d l', ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l' →
        ¬ InnerFails chI n₀ d l') →
      Ep1SingleHopRelCombinedConclusion profile Pf pinnedVkHash bs keyO sysO TO preparedA vkV vkA tbl
        kA kV sysA sysV TA
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
        idxA idxV P hchkA hsA linkA InnerFails := fun InnerFails hImp =>
    ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hacc, hPlain, hAct,
      ep1OuterClaims_eq_outerCompact claimBytes, ep1OuterClaims_outerClaimOk claimBytes,
      ep1Allowed_eq_pinned_of_keys hkVPin hkAB2m16, ep1Statement_pure_eq claimBytes,
      fun dO hvk =>
        ⟨batchClaimsFp_compactSingleOf_ep1OuterClaims_of_kA hkA
          (decodeKey_encodeKey_keyWith hrootO hckO hwO dO) (hvk ▸ hPlain),
         fun _ hLog => outerAccepts_witness_of_outerAcceptsStrict hP hacc hvk hLog⟩,
      ep1SingleHopRelFrame_of_fixed_ixvm_aggr hΩ hP hpre LO hret hsysO hckO hwO hrootO hkcO
        preparedA hsrc hfind P hchkA hsA linkA hchkV hsV hAggrKey hkA hLeafSound InnerFails hImp⟩
  exact ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
    Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
    hArt, hPinFacts, hClaimLen, hchkV,
    mkComb _ (fun _ _ _ _ h => h),
    fun _ _ _ _ _ _ _ => mkComb _ (fun _ _ _ _ h =>
      not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- **1-hop `"compact"` (`verifyEp1ClaimCompactPinned`) `ChildKnowledgeAfter`-free relativized-ROM
extraction corollary** (universe-polymorphic in `u`, zero existential `vA, vV`, covering both
`vset_no_False` and `sharded_topoOrdered_vset`). -/
theorem ep1_claim_compact_relativized_extract_fixed_ixvm_aggr
    (bs : ByteArray) (hbs : verifyEp1ClaimCompactPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : ep1CompactProfile.keyChecksOneShardImported .ultraZk (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {vkA : ByteArray} {tbl : FlatIxvmTables} {kA : Key}
    {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA : Nat} {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1SingleHopRelCombinedConclusion "compact" ep1CompactProfile pinnedCompactVkHash bs
      keyO sysO TO preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
    (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
       (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
       (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
       (Dep : _root_.Address → _root_.Address → Prop),
      Ep1SingleHopRelCombinedConclusion "compact" ep1CompactProfile pinnedCompactVkHash bs
        keyO sysO TO preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)) := by
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimCompactPinned_frame_accepts_pure hbs
  exact ep1_claim_1hop_rel_core outerProfile_compact outerPreset_compact hdec hpure hacc hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    LO hret hsysO hckO hwO hrootO hkcO preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey
    hkA hkAB2m16 hkVPin

/-- **1-hop `"balanced"` (`verifyEp1ClaimBalancedPinned`) `ChildKnowledgeAfter`-free relativized-ROM
extraction corollary** (universe-polymorphic in `u`, zero existential `vA, vV`, covering both
`vset_no_False` and `sharded_topoOrdered_vset`). -/
theorem ep1_claim_balanced_relativized_extract_fixed_ixvm_aggr
    (bs : ByteArray) (hbs : verifyEp1ClaimBalancedPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : ep1BalancedProfile.keyChecksOneShardImported .balanced (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {vkA : ByteArray} {tbl : FlatIxvmTables} {kA : Key}
    {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA : Nat} {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1SingleHopRelCombinedConclusion "balanced" ep1BalancedProfile pinnedBalancedVkHash bs
      keyO sysO TO preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
    (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
       (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
       (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
       (Dep : _root_.Address → _root_.Address → Prop),
      Ep1SingleHopRelCombinedConclusion "balanced" ep1BalancedProfile pinnedBalancedVkHash bs
        keyO sysO TO preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)) := by
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimBalancedPinned_frame_accepts_pure hbs
  exact ep1_claim_1hop_rel_core outerProfile_balanced outerPreset_balanced hdec hpure hacc hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    LO hret hsysO hckO hwO hrootO hkcO preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey
    hkA hkAB2m16 hkVPin

/-- **Route D `Ep1Bridge`-shaped 1-hop `"compact"` `ChildKnowledgeAfter`-free extraction theorem**
(literal top-level type `∀ (bs : ByteArray), verifyEp1ClaimCompactPinned bs = true → P`, zero
universe parameters, zero preceding binders). -/
theorem verifyEp1ClaimCompactPinned_relativized_extract_ep1
    (bs : ByteArray)
    (hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimCompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedCompactVkHash ∧
      Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedCompactVkDigest ∧
      outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1CompactProfile.verifyCompactSingleBytesOf keyedDigest
        vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      outerFixedActiveOk vkBytes compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0]
          ++ digestWords (digestBytes pinnedAggrCVkDigest)
          ++ digestWords (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes))) ∧
      ep1Statement claimBytes =
        ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0 claimBytes ∧
      (∀ (ctx : Ix.ClaimContext) (root : _root_.Address) (asm : Option _root_.Address),
        claimBytes = Ix.Claim.ser (.checkEnv ctx root asm) →
        ep1Statement claimBytes =
          ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0
            (Ix.Claim.ser (.checkEnv ctx root asm))) ∧
      (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0})
          (bytes : ByteArray) (roots : List String) (limits : Ix.Kernel.Admission.Limits)
          (noInlineAddrs : List IxCC.Ixon.Address) (frontOpts : FrontOptions) (fr : Front),
        frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr →
        ∀ (env? : Option IxCC.Ixon.V3.Env) (rootIdx : Nat) (sched : CircuitSchedule)
          (compression : CompressionOptions) (fuelErase : Bool) (fuelEraseMin : Nat)
          (deadFieldErase constFold partialEvalTargeted : Bool)
          (profileRows : Std.HashMap String Nat) (l : TypedLinked),
        linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
          true false false compression fuelErase fuelEraseMin deadFieldErase
          constFold partialEvalTargeted true true true profileRows = .ok l →
        (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
          none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true →
        ∀ (manifestRoot : IxCC.Src.CId) (transCIds : PureVerifyCIds),
        checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true →
        (∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
          ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
            [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
            .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) →
        IxCC.AiurBackend.StreamBindings.checkLinked l = true →
        ∀ (groupsV : List (String × List String)) (exV : Aiur.Execution.Export Fp)
          (pCfg : PerChipConfig) (idV : String → Except String Nat)
          (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
          (idxV : Nat) (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
          (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray),
        buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩ →
        formalKeyOfCertPerChip pcV exV idxV = .ok kV →
        kV.toPinnedSystem = some sysV →
        decodeKey vkV = some kV →
        Ix.Cert.MultiStark.Pinned.noFixedOk kV = false →
        rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true →
        checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true →
        pcV.cert.compiled.inlined.program.functions.length = 1706 →
        pcV.cert.compiled.inlined.maxExpandDepth = 5 →
        fuelEraseMin = 4611686018427387903 →
        constFold = true →
        activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 →
        activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 →
        effectiveRomDepthBound pcV.cert.compiled.system
          pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 →
        ∀ (fixed : ByteArray) (keyO : Key) (sysO : System Goldilocks Digest)
          (TO : FixedTrace Goldilocks),
        outerKeyCheck false "compact" vkBytes fixed = true →
        decodeKey vkBytes = some keyO →
        keyO.toSystem = some sysO →
        fixedTraceOfBytes fixed = some TO →
        keyO.preprocessedCommit.isSome = true →
        ∀ (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
          (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))),
        retainedOkB retainedNamesRec LO.cert = true →
        ∀ (progA : Aiur.Modules.Program Fp) (preparedA : Aiur.Modules.Prepared progA)
          (s : Generic.Source Fp),
        preparedA.environment.source = s →
        (∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr") →
        ∀ (vkA : ByteArray) (tbl : FlatIxvmTables) (kA : Key)
          (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
          (rootA rootV : Digest) (idxA : Nat) (blob : List UInt8)
          (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
          (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
          (hsA : kA.toPinnedSystem = some sysA)
          (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA),
        _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA →
        InnerAggrKeyBound progA kA →
        (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest →
        (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16 →
        (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16 →
        let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
        Ep1SingleHopRelCombinedConclusion "compact" ep1CompactProfile pinnedCompactVkHash bs
          keyO sysO TO preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
          (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
        (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
           (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
           (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
           (Dep : _root_.Address → _root_.Address → Prop),
          Ep1SingleHopRelCombinedConclusion "compact" ep1CompactProfile pinnedCompactVkHash bs
            keyO sysO TO preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
            (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV))) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimCompactPinned_frame_accepts_pure hbs
  obtain ⟨hPlain, -, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_compact hacc
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, hPlain, hAct,
    rfl, ep1Statement_pure_eq claimBytes, fun ctx root asm hce => by
      rw [hce]; exact ep1Statement_pure_eq _, ?_⟩
  intro hΩ bytes roots limits noInlineAddrs frontOpts fr hFrontDrv
    env? rootIdx sched compression fuelErase fuelEraseMin deadFieldErase constFold
    partialEvalTargeted profileRows l hLinkDrv hStrict manifestRoot transCIds hBind hRunTrans
    hLinked groupsV exV pCfg idV pcV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    fixed keyO sysO TO hkO hdecO hsysO hfixedO hhasO LO hret progA preparedA s hsrc hfind
    vkA tbl kA sysA TA rootA rootV idxA blob P hchkA hsA linkA hprog hAggrKey hkA hkAB2m16 hkVPin
  obtain ⟨sysO', hsysO', hckO, hwO, hrootO, hkcO⟩ :=
    outerKeyCheck_implies_imported_hypotheses outerProfile_compact outerPreset_compact
      hkO hdecO hfixedO hhasO
  rw [hsysO] at hsysO'; cases hsysO'
  exact (ep1_claim_compact_relativized_extract_fixed_ixvm_aggr
    bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    LO hret hsysO hckO hwO hrootO hkcO preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey
    hkA hkAB2m16 hkVPin).2.2.2.2.2.2

/-- **Route D `Ep1Bridge`-shaped 1-hop `"balanced"` `ChildKnowledgeAfter`-free extraction theorem**
(literal top-level type `∀ (bs : ByteArray), verifyEp1ClaimBalancedPinned bs = true → P`, zero
universe parameters, zero preceding binders). -/
theorem verifyEp1ClaimBalancedPinned_relativized_extract_ep1
    (bs : ByteArray)
    (hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimBalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedBalancedVkHash ∧
      Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedBalancedVkDigest ∧
      outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      ep1BalancedProfile.verifyCompactSingleBytesOf keyedDigest
        vkBytes (ep1OuterClaims claimBytes) compactBytes = true ∧
      outerFixedActiveOk vkBytes compactBytes = true ∧
      ep1OuterClaims claimBytes =
        serializeSingleClaimWords ([1, 0]
          ++ digestWords (digestBytes pinnedAggrCVkDigest)
          ++ digestWords (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes))) ∧
      ep1Statement claimBytes =
        ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0 claimBytes ∧
      (∀ (ctx : Ix.ClaimContext) (root : _root_.Address) (asm : Option _root_.Address),
        claimBytes = Ix.Claim.ser (.checkEnv ctx root asm) →
        ep1Statement claimBytes =
          ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0
            (Ix.Claim.ser (.checkEnv ctx root asm))) ∧
      (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0})
          (bytes : ByteArray) (roots : List String) (limits : Ix.Kernel.Admission.Limits)
          (noInlineAddrs : List IxCC.Ixon.Address) (frontOpts : FrontOptions) (fr : Front),
        frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr →
        ∀ (env? : Option IxCC.Ixon.V3.Env) (rootIdx : Nat) (sched : CircuitSchedule)
          (compression : CompressionOptions) (fuelErase : Bool) (fuelEraseMin : Nat)
          (deadFieldErase constFold partialEvalTargeted : Bool)
          (profileRows : Std.HashMap String Nat) (l : TypedLinked),
        linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
          true false false compression fuelErase fuelEraseMin deadFieldErase
          constFold partialEvalTargeted true true true profileRows = .ok l →
        (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
          none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true →
        ∀ (manifestRoot : IxCC.Src.CId) (transCIds : PureVerifyCIds),
        checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true →
        (∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
          ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
            [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
            .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) →
        IxCC.AiurBackend.StreamBindings.checkLinked l = true →
        ∀ (groupsV : List (String × List String)) (exV : Aiur.Execution.Export Fp)
          (pCfg : PerChipConfig) (idV : String → Except String Nat)
          (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
          (idxV : Nat) (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
          (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray),
        buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩ →
        formalKeyOfCertPerChip pcV exV idxV = .ok kV →
        kV.toPinnedSystem = some sysV →
        decodeKey vkV = some kV →
        Ix.Cert.MultiStark.Pinned.noFixedOk kV = false →
        rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true →
        checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true →
        pcV.cert.compiled.inlined.program.functions.length = 1706 →
        pcV.cert.compiled.inlined.maxExpandDepth = 5 →
        fuelEraseMin = 4611686018427387903 →
        constFold = true →
        activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 →
        activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 →
        effectiveRomDepthBound pcV.cert.compiled.system
          pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 →
        ∀ (fixed : ByteArray) (keyO : Key) (sysO : System Goldilocks Digest)
          (TO : FixedTrace Goldilocks),
        outerKeyCheck false "balanced" vkBytes fixed = true →
        decodeKey vkBytes = some keyO →
        keyO.toSystem = some sysO →
        fixedTraceOfBytes fixed = some TO →
        keyO.preprocessedCommit.isSome = true →
        ∀ (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
          (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))),
        retainedOkB retainedNamesRec LO.cert = true →
        ∀ (progA : Aiur.Modules.Program Fp) (preparedA : Aiur.Modules.Prepared progA)
          (s : Generic.Source Fp),
        preparedA.environment.source = s →
        (∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr") →
        ∀ (vkA : ByteArray) (tbl : FlatIxvmTables) (kA : Key)
          (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
          (rootA rootV : Digest) (idxA : Nat) (blob : List UInt8)
          (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
          (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
          (hsA : kA.toPinnedSystem = some sysA)
          (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA),
        _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA →
        InnerAggrKeyBound progA kA →
        (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest →
        (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16 →
        (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16 →
        let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
        Ep1SingleHopRelCombinedConclusion "balanced" ep1BalancedProfile pinnedBalancedVkHash bs
          keyO sysO TO preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
          (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
        (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
           (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
           (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
           (Dep : _root_.Address → _root_.Address → Prop),
          Ep1SingleHopRelCombinedConclusion "balanced" ep1BalancedProfile pinnedBalancedVkHash bs
            keyO sysO TO preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
            (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV))) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc⟩ :=
    verifyEp1ClaimBalancedPinned_frame_accepts_pure hbs
  obtain ⟨hPlain, -, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_balanced hacc
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, hPlain, hAct,
    rfl, ep1Statement_pure_eq claimBytes, fun ctx root asm hce => by
      rw [hce]; exact ep1Statement_pure_eq _, ?_⟩
  intro hΩ bytes roots limits noInlineAddrs frontOpts fr hFrontDrv
    env? rootIdx sched compression fuelErase fuelEraseMin deadFieldErase constFold
    partialEvalTargeted profileRows l hLinkDrv hStrict manifestRoot transCIds hBind hRunTrans
    hLinked groupsV exV pCfg idV pcV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    fixed keyO sysO TO hkO hdecO hsysO hfixedO hhasO LO hret progA preparedA s hsrc hfind
    vkA tbl kA sysA TA rootA rootV idxA blob P hchkA hsA linkA hprog hAggrKey hkA hkAB2m16 hkVPin
  obtain ⟨sysO', hsysO', hckO, hwO, hrootO, hkcO⟩ :=
    outerKeyCheck_implies_imported_hypotheses outerProfile_balanced outerPreset_balanced
      hkO hdecO hfixedO hhasO
  rw [hsysO] at hsysO'; cases hsysO'
  exact (ep1_claim_balanced_relativized_extract_fixed_ixvm_aggr
    bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    LO hret hsysO hckO hwO hrootO hkcO preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey
    hkA hkAB2m16 hkVPin).2.2.2.2.2.2

/-! ## Section 5: 4-Hop Stage-1 Pinned Mid-Hop EP1 Claim Extraction (`OuterClaimTiling2Pinned`) -/

/-- Unpacks `PinnedMultiHopExtractedChainValid` at `ep1Tiling2HopPins` to state explicitly that the
extracted `rootInner` sits at path `[0, 0, 0, 0]`, carries `(encodeKey kA, ep1Statement claimBytes)`
with an active `MultiStark::ix_aggr` execution (up to `PinnedMultiHopExtractSecondPreimage`), and
satisfies `¬ InnerFails`. -/
theorem pinnedMultiHopExtractedChainValid_ep1_spec
    {progA : Aiur.Modules.Program Fp} {midVk : Fin 3 → ByteArray}
    {pins : Fin 3 → OuterHopPin} {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {claimBytes : ByteArray}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → MultiHopExtractNode 3 → Prop}
    {ch : Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3)}
    {n₀ : MultiHopExtractNode 3} {d : ℕ} {l : Log ByteAns}
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hValid : PinnedMultiHopExtractedChainValid midVk pins preparedA argsOf execChildren kA kV
      ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) InnerFails Valid ch n₀ d l) :
    HopChainValid ep1Tiling2HopPins (digestBytes pinnedAggrCVkDigest)
      (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes))
      (digestBytes ep1Tiling2Hop3VkDigest)
      (Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes (Fin.last 3))) ∧
    ∃ rootInner : ByteNode,
      nodeAt ch l n₀ [0, 0, 0, 0] = some (.inner rootInner) ∧
      Valid l (.inner rootInner) ∧
      ((rootInner.1 = encodeKey kA ∧
        rootInner.2.1 = ep1Statement claimBytes ∧
        IsAggrNode kA kV rootInner ∧ ¬ IsVmNode kA kV rootInner ∧
        (∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
           (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
          preparedA.ObsFn ixAggrEntry (argsOf (ep1Statement claimBytes)) value heap calls ∧
          execChildren calls (projectMultiHopInnerCh ch l rootInner))) ∨
       PinnedMultiHopExtractSecondPreimage midVk kA ep1Tiling2VkDig
         (ep1Tiling2HopClaims claimBytes)) ∧
      ¬ InnerFails (projectMultiHopInnerCh ch) rootInner d l := by
  obtain ⟨-, -, -, hHop, -, -, rootInner, hpath, hVal, hCore, hNotIn⟩ := hValid
  rw [hpins] at hHop
  refine ⟨hHop, rootInner, hpath, hVal, ?_, hNotIn⟩
  rcases hCore with ⟨-, hr1, -, hr2, hAggr, hNotVm, hObs⟩ | hCol
  · rw [ep1Tiling2HopClaims_zero] at hr2
    rw [hr2] at hObs
    exact Or.inl ⟨hr1, hr2, hAggr, hNotVm, hObs⟩
  · exact Or.inr hCol

/-- **4-hop stage-1 pinned mid-hop, transparent non-opaque `specFinal`, `ChildKnowledgeAfter`-free
strict-frame ROM extraction bound.** Pairs `mid : Fin 3 → MidHopPinnedSpec` (`stage1Pinning = true`,
`lb = 4`, strong `fixedCheckOf`) with a concrete transparent terminal hop `specFinal :=
(outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt ...` (`stage1Pinning = false`,
`"compact-lb5"` / `"balanced-lb5"`), concrete `FixedCheckM.twoKeyEntryRecSystemWeakM`, and
`MultiHopRelativizedAfter` over `pairSetup (pairSetup (twoKeySetup ...) (midHopsSetup mid))
specFinal.setupO`. -/
def Ep1Tiling2RelFrameExtractBound
    (mid : Fin 3 → MidHopPinnedSpec) (hLast : ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    (Pf : Profile) (keyO : Key) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (vkV vkA : ByteArray) (tbl : FlatIxvmTables)
    (kA kV : Key) (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks)
    {rootA rootV : Digest} (idxA idxV : Nat) {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  let PA := aiurProfile kA
  let PV := aiurProfile kV
  let sysA' := sysA.withFixedCommit default
  let sysV' := sysV.withFixedCommit default
  let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
  let NS_I := fixedRootQueries starkModel sysA' TA + fixedRootQueries starkModel sysV' TV
  let ND_I := max (nodeQueries PA sysA' TA) (nodeQueries PV sysV' TV)
  let NSPre := NS_I + ∑ i : Fin 3, (mid i).setupQueries
  let setupPre := pairSetup (twoKeySetup sysA' TA sysV' TV) (midHopsSetup mid)
  let sel := fixedWeakSelector (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV) P hchkA hsA linkA
  ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO)
    (vmMid : Fin 3 → Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvMid : ∀ i : Fin 3, ComputesByteVerifier
      (fixedCheckOf (mid i).P (mid i).key (mid i).sys (mid i).T) (mid i).verifyQueries (vmMid i)),
    let specFinal := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
      (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds
        hLast.toCompressWrapNarrowHop.extName hLast.toCompressWrapNarrowHop.base
        (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
    let vMid : Fin 3 → RomVerifier ByteAns ByteNode :=
      fun i => midHopNodeVerifier (mid i).P (mid i).key proofMessagesBytes (hvMid i)
    let goodMid : Fin 3 → Log ByteAns → ByteNode → Prop :=
      fun i => midHopGood (mid i).P (mid i).key (mid i).sys (mid i).T (mid i).pre.theta
    let setup := pairSetup setupPre specFinal.setupO
    ∀ (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
      (chMid : Fin 3 → Log ByteAns → ByteNode → List ByteNode)
      (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
      (callsMid : Fin 3 → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
      (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
      let RInner := twoKeyEntryRecSystemWeakM PA PV kA kV proofMessagesBytes
        sysA' sysV' TA TV idxA sel.children callsInner
      let R := multiHopUnifiedRecSystem specFinal hvO vMid goodMid RInner
        chFinal chMid callsFinal callsMid
      let ch := pruneLeaves (MultiHopExtractLeaf 3 kA kV) R.children
      MultiHopRelativizedAfter setup specFinal (fixedSingleCheckOf Pf keyO sysO TO)
        vMid goodMid RInner chFinal chMid callsFinal callsMid →
      (∀ l ko cp,
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          fixedSingleCheckOf Pf keyO sysO TO G (specFinal.attemptO ko cp) = true) →
        specFinal.OuterStmt ko cp →
        ∃ childBn : ByteNode, chFinal l ko cp = [childBn] ∧ FinalHopStepWitnessed hLast cp childBn) →
      (∀ (i : Fin 3) l bn,
        Accepts (vMid i) l bn → goodMid i l bn →
        ∃ childBn : ByteNode, chMid i l bn = [childBn] ∧ MidHopStepWitnessed (pins i) bn childBn) →
      ∀ (A : Type) (adv : ((Digest × Digest) × (Fin 3 → Digest)) × ByteArray → OracleComp ByteAns A)
        (Q WO : ℕ) (WM : Fin 3 → ℕ) (WI : Bool → ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
        (∀ (i : Fin 3) p, (adv p).QueryCost (mid i).load (WM i)) →
        (∀ (b : Bool) p, (adv p).QueryCost (twoKeyLoad PA PV b) (WI b)) →
        ∀ (frameOf : ((Digest × Digest) × (Fin 3 → Digest)) × A → ByteArray) (d : ℕ),
        let output : ((Digest × Digest) × (Fin 3 → Digest)) × A → ByteArray × ByteArray :=
          ep1Tiling2FrameOutput frameOf
        let root : (((Digest × Digest) × (Fin 3 → Digest)) × Digest) × A → MultiHopExtractNode 3 :=
          fun p => .finalHop p.1.2 (output (p.1.1, p.2))
        let E₀ := experiment R.verifier
          (afterSetup setup (fun p => adv (p.1, specFinal.vkBytesO p.2))) root
        let workFinal : ℝ := (((NTO + (NSPre + Q)) + (NTO + NO) + (NSPre * 2 + WO) : ℕ) : ℝ)
        let tailErr : ℝ := multiHopAfterTailErr (NSPre + NTO) (NTO + NO) mid ND_I Q WM WI
        prob (fun rl l' =>
            ∃ (claimBytes compactBytes : ByteArray)
              (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
              decodeEp1Frame (frameOf (rl.1.1.1.1, rl.1.1.2)) =
                some (encodeKey (keyWith keyO rl.1.1.1.2), claimBytes, compactBytes) ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, rl.2.dlookup x = some y → G x = y) ∧
                ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
                  (encodeKey (keyWith keyO rl.1.1.1.2))
                  (ep1Tiling2OuterClaims claimBytes) compactBytes = true) ∧
              Ep1Tiling2TerminalRootSpec hLast claimBytes R_final ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2
                  (.finalHop rl.1.1.1.2 (ep1Tiling2OuterClaims claimBytes, compactBytes))
                  (compactFourHops + d) G) ∧
              ¬ PinnedMultiHopExtractedChainValid (fun i => (mid i).vkBytes) pins preparedA
                  claimArgsOf (FixedExecChildren s vkV tbl linkA.cert) kA kV
                  ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) InnerFails
                  (RelativizedValid R) ch
                  (.finalHop rl.1.1.1.2 (ep1Tiling2OuterClaims claimBytes, compactBytes)) d rl.2)
          (resolveTree R (compactFourHops + d) (fun r => root r.1) E₀) [] ≤
          workFinal / 2 ^ 124 + tailErr + 1 / (2 : ℝ) ^ 256 ∧
        prob (fun r l =>
            ∃ (claimBytes compactBytes : ByteArray)
              (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
              decodeEp1Frame (frameOf (r.1.1.1, r.1.2)) =
                some (encodeKey (keyWith keyO r.1.1.2), claimBytes, compactBytes) ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                ({ Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf G
                  (encodeKey (keyWith keyO r.1.1.2))
                  (ep1Tiling2OuterClaims claimBytes) compactBytes = true) ∧
              Ep1Tiling2TerminalRootSpec hLast claimBytes R_final ∧
              ValidTreeCallsLogged R l
                (.finalHop r.1.1.2 (ep1Tiling2OuterClaims claimBytes, compactBytes))
                (compactFourHops + d) ∧
              ¬ PinnedMultiHopExtractedChainValid (fun i => (mid i).vkBytes) pins preparedA
                  claimArgsOf (FixedExecChildren s vkV tbl linkA.cert) kA kV
                  ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) InnerFails
                  (RelativizedValid R) ch
                  (.finalHop r.1.1.2 (ep1Tiling2OuterClaims claimBytes, compactBytes)) d l) E₀ [] ≤
          workFinal / 2 ^ 124 + tailErr

set_option maxHeartbeats 800000 in
private theorem ep1Tiling2_rel_extract_transparent_final
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (mid : Fin 3 → MidHopPinnedSpec) (hLast : ShippedNarrowHop) (pins : Fin 3 → OuterHopPin)
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hBindPins : PinnedMidKeysBindPins (fun i => (mid i).vkBytes) pins)
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith keyO d)) = some (keyWith keyO d))
    (hsysK : ∀ d, (keyWith keyO d).toSystem = some (sysO.withFixedCommit d))
    (hQFinal :
      fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) ≤ 2 ^ 36)
    (hLive : ∀ {kA : Key} {dO : Digest} {G : DomainSep.KeyedInput → Digest}
        {claimBytes compactBytes : ByteArray}
        {R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base},
      (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest →
      Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO dO))
        (ep1Tiling2OuterClaims claimBytes) compactBytes = true →
      Ep1Tiling2TerminalRootSpec hLast claimBytes R_final →
      ShippedFinalOnlyLiveClaimHolds kA hLast
        (ep1Tiling2OuterClaims claimBytes, compactBytes)
        pins ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final)
    (hOuter :
      let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
      let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
      ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool),
        ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ output : A → ByteArray × ByteArray,
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                    (output out.1.2).1 (output out.1.2).2 = true) ∧
                ¬ OuterTiling2CompressWrapMirrorLenientHolds
                    hLast.toCompressWrapNarrowHop.extName
                    hLast.toCompressWrapNarrowHop.base
                    (compactSingleOf (keyWith keyO default).compactShape
                      (output out.1.2).1 (output out.1.2).2).preamble)
              (byteExperiment vO (keyedAdversary keyO sysO TO adv)
                fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape
                  (output p.2).1 (output p.2).2)) [] ≤
              (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ) / 2 ^ 124)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {vkV vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l) :
    Ep1Tiling2RelFrameExtractBound mid hLast pins Pf keyO sysO TO preparedA vkV vkA tbl kA kV
      sysA sysV TA TV idxA idxV P hchkA hsA linkA InnerFails := by
  obtain ⟨vO, hvO, hSound⟩ := hOuter
  let specFinal := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
    (fun _ cp => OuterTiling2CompressWrapMirrorLenientHolds
      hLast.toCompressWrapNarrowHop.extName hLast.toCompressWrapNarrowHop.base
      (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
  obtain ⟨vmMid, hvMid, hCore⟩ := multiHop_relativizedAfter_extract_spec_core
    (by decide : 3 ≤ 2 ^ 8) mid hLast pins specFinal hvO hQFinal
    P.decA hchkA hsA P.decV hchkV hsV idxA default
  refine ⟨vO, hvO, vmMid, hvMid, ?_⟩
  intro _ vMid goodMid setup chFinal chMid callsFinal callsMid callsInner RInner R ch hRel
    hFinalWit hMidWit A adv Q WO WM WI hQ hWO hWM hWI frameOf d output root E₀ workFinal tailErr
  have hSPre : (pairSetup (twoKeySetup (sysA.withFixedCommit default) TA
      (sysV.withFixedCommit default) TV) (midHopsSetup mid)).QueryBound
      (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV +
        ∑ i : Fin 3, (mid i).setupQueries) :=
    queryBound_pairSetup
      (queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
        (queryBound_keygenRootComp .v6Batch _ _))
      (queryBound_midHopsSetup mid)
  have hInnerCap := acceptedSound_fixed_weak_compiledCap (aggrWeakHvM kA sysA TA)
    (vmWeakHvM kV sysV TV) P hchkA hsA linkA hchkV hsV callsInner
  have hInnerRel := acceptedSound_aggrWitnessedRelFor_fixed_weak preparedA hsrc hfind
    (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV) P hchkA hsA linkA hchkV hsV callsInner
  have hNotFails :
      ∀ (l : Log ByteAns) (n₀ : MultiHopExtractNode 3),
        (∀ p n, p.length ≤ compactFourHops + d → nodeAt ch l n₀ p = some n →
          RelativizedValid R l n) →
        (∀ l' n, RelativizedValid R l' n → MultiHopExtractLeaf 3 kA kV n →
          MultiHopLiftHolds 3 (VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV) n) →
        (∀ l' n, RelativizedValid R l' n → ¬ MultiHopExtractLeaf 3 kA kV n →
          MultiHopWitnessedRelOf hLast pins
            (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA claimArgsOf
              (FixedExecChildren s vkV tbl linkA.cert) kA kV) n (ch l' n)) →
        (∀ l' n, MultiHopExtractLeaf 3 kA kV n → ch l' n = []) →
        ¬ (∃ (claimBytes : ByteArray)
            (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
            PinnedMultiHopExtractedFails (fun i => (mid i).vkBytes) hLast pins preparedA
              claimArgsOf (FixedExecChildren s vkV tbl linkA.cert) kA kV
              ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final InnerFails
              (RelativizedValid R) ch n₀ d l) := by
    rintro l n₀ hall hleaf hwit hprune ⟨claimBytes, R_final, hMF⟩
    cases n₀ with
    | finalHop _ _ =>
      exact not_pinnedMultiHopExtractedFails_of_valid hΩ hAggrKey hBindPins hImp hall
        (fun l' n hv hL => by
          cases n with
          | finalHop _ _ => exact False.elim hL
          | midHop _ _ => exact False.elim hL
          | inner bn => exact hLeafSound bn hL (hleaf l' (.inner bn) hv hL))
        (fun l' n hv hnL => (multiHopWitnessedRelOf_aggr_iff _ _ _ _ _ _ _ _ _).mp (hwit l' n hv hnL))
        hprune hMF
    | midHop _ _ => exact hMF
    | inner _ => exact hMF
  let setupPre := pairSetup (twoKeySetup (sysA.withFixedCommit default) TA
    (sysV.withFixedCommit default) TV) (midHopsSetup mid)
  let NSPre := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
    fixedRootQueries starkModel (sysV.withFixedCommit default) TV +
    ∑ i : Fin 3, (mid i).setupQueries
  obtain ⟨hbRes, hbLog⟩ := hCore chFinal chMid
    (fixedWeakSelector (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV) P hchkA hsA linkA).children
    callsFinal callsMid callsInner hRel _ _ hFinalWit hMidWit ⟨hInnerCap.leaf, hInnerRel.inner⟩
    (fun Valid' ch' n₀ _ l => ∃ (claimBytes : ByteArray)
      (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
      PinnedMultiHopExtractedFails (fun i => (mid i).vkBytes) hLast pins preparedA
        claimArgsOf (FixedExecChildren s vkV tbl linkA.cert) kA kV
        ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final InnerFails Valid' ch' n₀ d l)
    (compactFourHops + d) hNotFails A adv Q WM WI hQ hWM hWI output (workFinal / 2 ^ 124)
    (hSound _ (jointOuterAdv setupPre adv) (NSPre + Q) (NSPre * 2 + WO)
      (jointOuterAdv_queryBound hSPre hQ)
      (jointOuterAdv_queryCost_v6Single hSPre hWO) output)
    (fun {_ _} hout hOA =>
      CompiledIxVMOuterExtract.outerTransparent_outcome_accepts_implies_true
        hdecK hsysK hvO (jointOuterAdv setupPre adv) output hout hOA)
  change prob _ (resolveTree R (compactFourHops + d) (fun r => root r.1) E₀) [] ≤
      workFinal / 2 ^ 124 + tailErr + 1 / (2 : ℝ) ^ 256 at hbRes
  change prob _ E₀ [] ≤ workFinal / 2 ^ 124 + tailErr at hbLog
  refine ⟨le_trans ?_ hbRes, le_trans ?_ hbLog⟩
  · refine prob_mono (fun rl l' h => ?_) _ []
    rcases h with ⟨claimBytes, compactBytes, R_final, hdecF, ⟨G, hGlog, hStrict⟩, hRS, hCon, hNotV⟩
    have hout : output (rl.1.1.1.1, rl.1.1.2) = (ep1Tiling2OuterClaims claimBytes, compactBytes) := by
      dsimp only [output, ep1Tiling2FrameOutput]; rw [hdecF]
    have hPlain := (verifyCompactSingleBytesOf_of_strict hStrict).1
    have hLive' := hLive hkA hPlain hRS
    dsimp only [root]; rw [hout]
    generalize ep1Tiling2OuterClaims claimBytes = oc at hPlain hLive' hCon hNotV ⊢
    dsimp only [specFinal, ThreeStageOuterSpec.withStmt, outerTransparentImportedSpec,
      PinnedMultiHopExtractedFails]
    refine ⟨?_, ?_, claimBytes, R_final, hLive', ?_⟩
    · exact ⟨G, hGlog, hPlain⟩
    · exact hCon
    · exact hNotV
  · refine prob_mono (fun r l h => ?_) _ []
    rcases h with ⟨claimBytes, compactBytes, R_final, hdecF, ⟨G, hGlog, hStrict⟩, hRS, hLogged, hNotV⟩
    have hout : output (r.1.1.1, r.1.2) = (ep1Tiling2OuterClaims claimBytes, compactBytes) := by
      dsimp only [output, ep1Tiling2FrameOutput]; rw [hdecF]
    have hPlain := (verifyCompactSingleBytesOf_of_strict hStrict).1
    have hLive' := hLive hkA hPlain hRS
    dsimp only [root]; rw [hout]
    generalize ep1Tiling2OuterClaims claimBytes = oc at hPlain hLive' hLogged hNotV ⊢
    dsimp only [specFinal, ThreeStageOuterSpec.withStmt, outerTransparentImportedSpec,
      PinnedMultiHopExtractedFails]
    refine ⟨?_, ?_, claimBytes, R_final, hLive', ?_⟩
    · exact ⟨G, hGlog, hPlain⟩
    · exact hLogged
    · exact hNotV

private theorem outer_bound_of_mixed_strict (h : ShippedMixedStrictTransparentHop) :
    let NTO := fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
    let NO := ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
    ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool),
      ComputesByteVerifier (fixedSingleCheckOf h.Pf h.key h.sys h.T) (NTO + NO) vO ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                h.Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith h.key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2CompressWrapMirrorLenientHolds
                  h.outerProg.entry h.LO.base
                  (compactSingleOf (keyWith h.key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment vO (keyedAdversary h.key h.sys h.T adv)
              fun p => (p.1, compactSingleOf (keyWith h.key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124
      h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
  let prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
  exact ⟨vO, hvO, fun A adv Q WO hQ hWO output =>
    (prob_mono (fun _ _ hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2MixedSourceObsHolds_to_compressWrap_lenient
        h.prep prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _).trans
      (hObs A adv Q WO hQ hWO output)⟩

private theorem outer_bound_of_single_transparent (h : ShippedSingleTransparentHop) :
    let NTO := fixedRootQueries GoldilocksExt3.starkModel h.sys h.T
    let NO := ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards
    ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool),
      ComputesByteVerifier (fixedSingleCheckOf h.Pf h.key h.sys h.T) (NTO + NO) vO ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                h.Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith h.key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterTiling2CompressWrapMirrorLenientHolds
                  h.outerProg.entry h.LO.base
                  (compactSingleOf (keyWith h.key default).compactShape
                    (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment vO (keyedAdversary h.key h.sys h.T adv)
              fun p => (p.1, compactSingleOf (keyWith h.key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ) / 2 ^ 124 := by
  obtain ⟨vO, hvO, hObs⟩ :=
    outerVerify_tiling2Single_obs_sound_bits_124
      h.hP h.hpre h.LO h.hdec h.hsys h.hk h.hT h.hRoot
  let prov := h.outerProg.provider h.hm (fun e hf => by rw [h.hfind] at hf; cases hf; exact h.hres)
  exact ⟨vO, hvO, fun A adv Q WO hQ hWO output =>
    (prob_mono (fun _ _ hE =>
      ⟨hE.1, fun hsrc => hE.2 (outerTiling2SingleSourceObsHolds_to_compressWrap_lenient
        h.prep prov h.LO h.hsrc h.hfind h.hres h.hret hsrc)⟩) _ _).trans
      (hObs A adv Q WO hQ hWO output)⟩

private theorem ep1Tiling2_strict_profile_of_mixed {profile : String} {Pf0 : Profile}
    (h : ShippedMixedStrictTransparentHop)
    (hP0 : outerProfile false profile = some Pf0) (hprof : h.profile = profile) :
    h.Pf = { Pf0 with rejectInactivePreprocessed := true } := by
  have h1 := h.hP
  rw [hprof, outerProfileStrict, hP0] at h1
  exact (Option.some.inj h1).symm

private theorem ep1Tiling2_strict_profile_of_single {profile : String} {Pf0 : Profile}
    (h : ShippedSingleTransparentHop)
    (hP0 : outerProfile false profile = some Pf0)
    (hprof : h.profile = profile) (hbal : h.balance = false) :
    { h.Pf with rejectInactivePreprocessed := true } =
      { Pf0 with rejectInactivePreprocessed := true } := by
  have h1 := h.hP
  rw [hprof, hbal, outerTiling2Profile, hP0] at h1
  rw [(Option.some.inj h1).symm]
  cases Pf0
  unfold outerProfile at hP0
  split at hP0 <;> simp at hP0 <;> (rcases hP0 with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl)

/-- Shared 4-hop `ChildKnowledgeAfter`-free stage-1 pinned Endpoint 1 conclusion pairing concrete
strict-frame acceptance and `outerClaimOkTiling2Checked` with explicit transparent non-opaque
`Ep1Tiling2RelFrameExtractBound` for both `ShippedMixedStrictTransparentHop` and
`ShippedSingleTransparentHop` (`balance = false`) terminal hops. -/
def Ep1Tiling2RelCombinedConclusion
    (profile : String) (Pf0 : Profile) (pinnedVkHash : Blake3.Blake3Hash)
    (bs : ByteArray) (mid : Fin 3 → MidHopPinnedSpec) (pins : Fin 3 → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (vkV vkA : ByteArray) (tbl : FlatIxvmTables)
    (kA kV : Key) (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks)
    {rootA rootV : Digest} (idxA idxV : Nat) {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  let PfStrict : Profile := { Pf0 with rejectInactivePreprocessed := true }
  ∃ vkBytes claimBytes compactBytes,
    decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
    Blake3.Pure.hash vkBytes = pinnedVkHash ∧
    outerAcceptsStrict false profile vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
    Pf0.verifyCompactSingleBytesOf keyedDigest
      vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
    PfStrict.verifyCompactSingleBytesOf keyedDigest
      vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
    outerFixedActiveOk vkBytes compactBytes = true ∧
    outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true (List.ofFn pins)
      (ep1Tiling2OuterClaims claimBytes)
      (_root_.AddressV05.blake3Pure (encodeKey kA)).hash
      (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
    ep1Allowed =
      _root_.Aggr.allowedOfDigests
        (_root_.Address.b2m16Pure vkV).hash 0
        (_root_.Address.b2m16Pure (encodeKey kA)).hash 0 ∧
    ep1Statement claimBytes =
      ep1StatementWith (fun b => (_root_.Address.b2m16Pure b).hash) ep1Allowed 0 claimBytes ∧
    (∀ (h : ShippedMixedStrictTransparentHop),
      h.profile = profile →
      h.Pf = PfStrict ∧
      (∀ (dO : Digest)
         (R_final : Tiling2RootSpec (ShippedNarrowHop.mixedStrictTransparent h).toCompressWrapNarrowHop.base),
        vkBytes = encodeKey (keyWith h.key dO) →
        Ep1Tiling2TerminalRootSpec (.mixedStrictTransparent h) claimBytes R_final →
        ShippedFinalOnlyLiveClaimHolds kA (.mixedStrictTransparent h)
          (ep1Tiling2OuterClaims claimBytes, compactBytes)
          pins ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final) ∧
      Ep1Tiling2RelFrameExtractBound mid (.mixedStrictTransparent h) pins PfStrict h.key h.sys h.T
        preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA InnerFails) ∧
    (∀ (h : ShippedSingleTransparentHop),
      h.profile = profile →
      h.balance = false →
      { h.Pf with rejectInactivePreprocessed := true } = PfStrict ∧
      (∀ (dO : Digest)
         (R_final : Tiling2RootSpec (ShippedNarrowHop.singleTransparent h).toCompressWrapNarrowHop.base),
        vkBytes = encodeKey (keyWith h.key dO) →
        Ep1Tiling2TerminalRootSpec (.singleTransparent h) claimBytes R_final →
        ShippedFinalOnlyLiveClaimHolds kA (.singleTransparent h)
          (ep1Tiling2OuterClaims claimBytes, compactBytes)
          pins ep1Tiling2VkDig (ep1Tiling2HopClaims claimBytes) R_final) ∧
      Ep1Tiling2RelFrameExtractBound mid (.singleTransparent h) pins h.Pf h.key h.sys h.T
        preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA InnerFails)

private theorem ep1_claim_4hop_rel_core
    {profile : String} {Pf0 : Profile} {pinnedVkHash : Blake3.Blake3Hash}
    {bs vkBytes claimBytes compactBytes : ByteArray}
    (hP0 : outerProfile false profile = some Pf0)
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes))
    (hpure : Blake3.Pure.hash vkBytes = pinnedVkHash)
    (hacc : outerAcceptsStrict false profile vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (mid : Fin 3 → MidHopPinnedSpec) (pins : Fin 3 → OuterHopPin)
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hBindPins : PinnedMidKeysBindPins (fun i => (mid i).vkBytes) pins)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {vkA : ByteArray} {tbl : FlatIxvmTables} {kA : Key}
    {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA : Nat} {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1Tiling2RelCombinedConclusion profile Pf0 pinnedVkHash bs mid pins preparedA vkV vkA tbl
      kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
    (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
       (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
       (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
       (Dep : _root_.Address → _root_.Address → Prop),
      Ep1Tiling2RelCombinedConclusion profile Pf0 pinnedVkHash bs mid pins preparedA vkV vkA tbl
        kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hArt, hPinFacts, hClaimLen, hchkV, hLeaf⟩ :=
    compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto
      Ix.Kernel.VSet.{u} hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  have hLeafSound : ∀ bn, IsVmNode kA kV bn →
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
        idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn := fun _ _ hH hVm dd hcl =>
    ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (hLeaf (hH hVm dd hcl))
  obtain ⟨hPlain, hStrictAcc, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf hP0 hacc
  have mkComb : ∀ InnerFails,
      (∀ chI n₀ d l', ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l' →
        ¬ InnerFails chI n₀ d l') →
      Ep1Tiling2RelCombinedConclusion profile Pf0 pinnedVkHash bs mid pins preparedA vkV vkA tbl
        kA kV sysA sysV TA
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
        idxA idxV P hchkA hsA linkA InnerFails := by
    intro InnerFails hImp
    refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hacc, hPlain, hStrictAcc, hAct,
      by rw [hpins, hkA]; exact ep1Tiling2OuterClaims_ok claimBytes,
      ep1Allowed_eq_pinned_of_keys hkVPin hkAB2m16, ep1Statement_pure_eq claimBytes, ?_, ?_⟩
    · intro h hprof
      obtain ⟨_, _, k', _, _, _, hdec', _, hw, hck, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec h.hk
      rw [h.hdec] at hdec'; cases hdec'
      have hPfEq := ep1Tiling2_strict_profile_of_mixed h hP0 hprof
      refine ⟨hPfEq, ?_, ?_⟩
      · intro dO R_final hvk hRS
        exact ep1Tiling2OuterClaims_liveClaimHolds_mixed hpins hkA
          (by rw [hPfEq, ← hvk]; exact hStrictAcc) hRS
      · have hBound : Ep1Tiling2RelFrameExtractBound mid (.mixedStrictTransparent h) pins
            h.Pf h.key h.sys h.T preparedA vkV vkA tbl kA kV sysA sysV TA
            (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
            idxA idxV P hchkA hsA linkA InnerFails :=
          ep1Tiling2_rel_extract_transparent_final hΩ mid
            (.mixedStrictTransparent h) pins hBindPins
            (decodeKey_encodeKey_keyWith h.hRoot hck hw)
            (VerifyBytesUnpinnedBase.toSystem_keyWith h.hsys h.hRoot)
            (shippedNarrowHop_queries_le_pow36 (.mixedStrictTransparent h))
            (fun {_ _ _ _ _ _} hkA' ha' hr' =>
              ep1Tiling2OuterClaims_liveClaimHolds_mixed hpins hkA' ha' hr')
            (outer_bound_of_mixed_strict h)
            preparedA hsrc hfind P hchkA hsA linkA hchkV hsV hAggrKey hkA hLeafSound InnerFails hImp
        exact hPfEq ▸ hBound
    · intro h hprof hbal
      obtain ⟨_, _, k', _, _, _, hdec', _, hw, hck, -, -, -⟩ := outerTiling2KeyCheckPinnedVk_spec h.hk
      rw [h.hdec] at hdec'; cases hdec'
      have hPfEq := ep1Tiling2_strict_profile_of_single h hP0 hprof hbal
      refine ⟨hPfEq, ?_, ?_⟩
      · intro dO R_final hvk hRS
        have hS' : ({ h.Pf with rejectInactivePreprocessed := true }).verifyCompactSingleBytesOf
            keyedDigest (encodeKey (keyWith h.key dO))
            (ep1Tiling2OuterClaims claimBytes) compactBytes = true := by
          rw [hPfEq, ← hvk]; exact hStrictAcc
        exact ep1Tiling2OuterClaims_liveClaimHolds_single hpins hkA
          (verifyCompactSingleBytesOf_of_strict hS').1 hRS
      · exact ep1Tiling2_rel_extract_transparent_final hΩ mid
          (.singleTransparent h) pins hBindPins
          (decodeKey_encodeKey_keyWith h.hRoot hck hw)
          (VerifyBytesUnpinnedBase.toSystem_keyWith h.hsys h.hRoot)
          (shippedNarrowHop_queries_le_pow36 (.singleTransparent h))
          (fun {_ _ _ _ _ _} hkA' ha' hr' =>
            ep1Tiling2OuterClaims_liveClaimHolds_single hpins hkA' ha' hr')
          (outer_bound_of_single_transparent h)
          preparedA hsrc hfind P hchkA hsA linkA hchkV hsV hAggrKey hkA hLeafSound InnerFails hImp
  exact ⟨Ix.Cert.Aggr.aggregateProgramWithIxvmKeyPure_ast_pinned hprog,
    Ix.Cert.MultiStarkRefinement.recursionProgram_ast_pinned,
    hArt, hPinFacts, hClaimLen, hchkV,
    mkComb _ (fun _ _ _ _ h => h),
    fun _ _ _ _ _ _ _ => mkComb _ (fun _ _ _ _ h =>
      not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)⟩

/-- **4-hop `"compact-lb5"` (`verifyEp1ClaimTiling2CompactPinned`) stage-1 pinned mid-hop,
`ChildKnowledgeAfter`-free relativized-ROM extraction corollary** (universe-polymorphic in `u`,
`mid : Fin 3 → MidHopPinnedSpec`, non-opaque transparent `specFinal`, covering both
`vset_no_False` and `sharded_topoOrdered_vset`, and both `ShippedMixedStrictTransparentHop` and
`ShippedSingleTransparentHop`). -/
theorem ep1_claim_tiling2_compact_relativized_extract_fixed_ixvm_aggr
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2CompactPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (mid : Fin 3 → MidHopPinnedSpec) (pins : Fin 3 → OuterHopPin)
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hBindPins : PinnedMidKeysBindPins (fun i => (mid i).vkBytes) pins)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {vkA : ByteArray} {tbl : FlatIxvmTables} {kA : Key}
    {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA : Nat} {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1Tiling2RelCombinedConclusion "compact-lb5" ep1CompactLb5Profile pinnedTiling2CompactVkHash
      bs mid pins preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
    (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
       (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
       (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
       (Dep : _root_.Address → _root_.Address → Prop),
      Ep1Tiling2RelCombinedConclusion "compact-lb5" ep1CompactLb5Profile pinnedTiling2CompactVkHash
        bs mid pins preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)) := by
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimTiling2CompactPinned_frame_accepts hbs
  exact ep1_claim_4hop_rel_core outerProfile_compactLb5 hdec
    hpure hacc hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    mid pins hpins hBindPins preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey hkA hkAB2m16 hkVPin

/-- **4-hop `"balanced-lb5"` (`verifyEp1ClaimTiling2BalancedPinned`) stage-1 pinned mid-hop,
`ChildKnowledgeAfter`-free relativized-ROM extraction corollary** (universe-polymorphic in `u`). -/
theorem ep1_claim_tiling2_balanced_relativized_extract_fixed_ixvm_aggr
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2BalancedPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (mid : Fin 3 → MidHopPinnedSpec) (pins : Fin 3 → OuterHopPin)
    (hpins : List.ofFn pins = ep1Tiling2HopPins)
    (hBindPins : PinnedMidKeysBindPins (fun i => (mid i).vkBytes) pins)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {vkA : ByteArray} {tbl : FlatIxvmTables} {kA : Key}
    {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA : Nat} {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1Tiling2RelCombinedConclusion "balanced-lb5" ep1BalancedLb5Profile pinnedTiling2BalancedVkHash
      bs mid pins preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
    (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
       (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
       (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
       (Dep : _root_.Address → _root_.Address → Prop),
      Ep1Tiling2RelCombinedConclusion "balanced-lb5" ep1BalancedLb5Profile pinnedTiling2BalancedVkHash
        bs mid pins preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)) := by
  obtain ⟨_, _, _, hdec, hpure, -, hacc⟩ := verifyEp1ClaimTiling2BalancedPinned_frame_accepts hbs
  exact ep1_claim_4hop_rel_core outerProfile_balancedLb5 hdec
    hpure hacc hΩ
    hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    mid pins hpins hBindPins preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey hkA hkAB2m16 hkVPin

/-- **Route D `Ep1Bridge`-shaped 4-hop `"compact-lb5"` `ChildKnowledgeAfter`-free extraction
theorem** (literal top-level type `∀ (bs : ByteArray), verifyEp1ClaimTiling2CompactPinned bs = true → P`,
zero universe parameters, zero preceding binders). -/
theorem verifyEp1ClaimTiling2CompactPinned_relativized_extract_ep1
    (bs : ByteArray)
    (hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash ∧
      Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedTiling2CompactVkDigest ∧
      outerAcceptsStrict false "compact-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      ep1CompactLb5ProfileStrict.verifyCompactSingleBytesOf keyedDigest
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      outerFixedActiveOk vkBytes compactBytes = true ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      TerminalOuterSoundBits124 "compact-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes ∧
      (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0})
          (bytes : ByteArray) (roots : List String) (limits : Ix.Kernel.Admission.Limits)
          (noInlineAddrs : List IxCC.Ixon.Address) (frontOpts : FrontOptions) (fr : Front),
        frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr →
        ∀ (env? : Option IxCC.Ixon.V3.Env) (rootIdx : Nat) (sched : CircuitSchedule)
          (compression : CompressionOptions) (fuelErase : Bool) (fuelEraseMin : Nat)
          (deadFieldErase constFold partialEvalTargeted : Bool)
          (profileRows : Std.HashMap String Nat) (l : TypedLinked),
        linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
          true false false compression fuelErase fuelEraseMin deadFieldErase
          constFold partialEvalTargeted true true true profileRows = .ok l →
        (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
          none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true →
        ∀ (manifestRoot : IxCC.Src.CId) (transCIds : PureVerifyCIds),
        checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true →
        (∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
          ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
            [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
            .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) →
        IxCC.AiurBackend.StreamBindings.checkLinked l = true →
        ∀ (groupsV : List (String × List String)) (exV : Aiur.Execution.Export Fp)
          (pCfg : PerChipConfig) (idV : String → Except String Nat)
          (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
          (idxV : Nat) (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
          (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray),
        buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩ →
        formalKeyOfCertPerChip pcV exV idxV = .ok kV →
        kV.toPinnedSystem = some sysV →
        decodeKey vkV = some kV →
        Ix.Cert.MultiStark.Pinned.noFixedOk kV = false →
        rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true →
        checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true →
        pcV.cert.compiled.inlined.program.functions.length = 1706 →
        pcV.cert.compiled.inlined.maxExpandDepth = 5 →
        fuelEraseMin = 4611686018427387903 →
        constFold = true →
        activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 →
        activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 →
        effectiveRomDepthBound pcV.cert.compiled.system
          pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 →
        ∀ (mid : Fin 3 → MidHopPinnedSpec) (pins : Fin 3 → OuterHopPin),
        List.ofFn pins = ep1Tiling2HopPins →
        PinnedMidKeysBindPins (fun i => (mid i).vkBytes) pins →
        ∀ (progA : Aiur.Modules.Program Fp) (preparedA : Aiur.Modules.Prepared progA)
          (s : Generic.Source Fp),
        preparedA.environment.source = s →
        (∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr") →
        ∀ (vkA : ByteArray) (tbl : FlatIxvmTables) (kA : Key)
          (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
          (rootA rootV : Digest) (idxA : Nat) (blob : List UInt8)
          (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
          (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
          (hsA : kA.toPinnedSystem = some sysA)
          (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA),
        _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA →
        InnerAggrKeyBound progA kA →
        (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest →
        (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16 →
        (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16 →
        let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
        Ep1Tiling2RelCombinedConclusion "compact-lb5" ep1CompactLb5Profile pinnedTiling2CompactVkHash
          bs mid pins preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
          (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
        (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
           (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
           (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
           (Dep : _root_.Address → _root_.Address → Prop),
          Ep1Tiling2RelCombinedConclusion "compact-lb5" ep1CompactLb5Profile pinnedTiling2CompactVkHash
            bs mid pins preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
            (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV))) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, -, hacc, hterm⟩ :=
    verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1 bs hbs
  have hok := ep1Tiling2OuterClaims_ok claimBytes
  obtain ⟨-, hS, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_compactLb5 hacc
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, hS, hAct, hok, hterm, ?_⟩
  intro hΩ _ _ _ _ _ _ hFrontDrv _ _ _ _ _ _ _ _ _ profileRows _ hLinkDrv hStrict
    _ _ hBind hRunTrans hLinked _ _ _ _ _ _ _ _ _ _ _ _ _ hbV hkV hsV hdecV hfixedV hrootV hpinV
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom mid pins hpins hBindPins
    _ preparedA _ hsrc hfind _ _ _ _ _ _ _ _ _ P hchkA hsA linkA hprog hAggrKey hkA hkAB2m16 hkVPin
  exact (ep1_claim_tiling2_compact_relativized_extract_fixed_ixvm_aggr
    bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    mid pins hpins hBindPins preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey
    hkA hkAB2m16 hkVPin).2.2.2.2.2.2

/-- **Route D `Ep1Bridge`-shaped 4-hop `"balanced-lb5"` `ChildKnowledgeAfter`-free extraction
theorem** (literal top-level type `∀ (bs : ByteArray), verifyEp1ClaimTiling2BalancedPinned bs = true → P`,
zero universe parameters, zero preceding binders). -/
theorem verifyEp1ClaimTiling2BalancedPinned_relativized_extract_ep1
    (bs : ByteArray)
    (hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash ∧
      Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest ∧
      outerAcceptsStrict false "balanced-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      ep1BalancedLb5ProfileStrict.verifyCompactSingleBytesOf keyedDigest
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      outerFixedActiveOk vkBytes compactBytes = true ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      TerminalOuterSoundBits124 "balanced-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes ∧
      (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0})
          (bytes : ByteArray) (roots : List String) (limits : Ix.Kernel.Admission.Limits)
          (noInlineAddrs : List IxCC.Ixon.Address) (frontOpts : FrontOptions) (fr : Front),
        frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr →
        ∀ (env? : Option IxCC.Ixon.V3.Env) (rootIdx : Nat) (sched : CircuitSchedule)
          (compression : CompressionOptions) (fuelErase : Bool) (fuelEraseMin : Nat)
          (deadFieldErase constFold partialEvalTargeted : Bool)
          (profileRows : Std.HashMap String Nat) (l : TypedLinked),
        linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
          true false false compression fuelErase fuelEraseMin deadFieldErase
          constFold partialEvalTargeted true true true profileRows = .ok l →
        (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
          none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true →
        ∀ (manifestRoot : IxCC.Src.CId) (transCIds : PureVerifyCIds),
        checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true →
        (∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
          ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
            [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
            .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) →
        IxCC.AiurBackend.StreamBindings.checkLinked l = true →
        ∀ (groupsV : List (String × List String)) (exV : Aiur.Execution.Export Fp)
          (pCfg : PerChipConfig) (idV : String → Except String Nat)
          (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
          (idxV : Nat) (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
          (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray),
        buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩ →
        formalKeyOfCertPerChip pcV exV idxV = .ok kV →
        kV.toPinnedSystem = some sysV →
        decodeKey vkV = some kV →
        Ix.Cert.MultiStark.Pinned.noFixedOk kV = false →
        rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true →
        checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true →
        pcV.cert.compiled.inlined.program.functions.length = 1706 →
        pcV.cert.compiled.inlined.maxExpandDepth = 5 →
        fuelEraseMin = 4611686018427387903 →
        constFold = true →
        activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 →
        activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 →
        effectiveRomDepthBound pcV.cert.compiled.system
          pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 →
        ∀ (mid : Fin 3 → MidHopPinnedSpec) (pins : Fin 3 → OuterHopPin),
        List.ofFn pins = ep1Tiling2HopPins →
        PinnedMidKeysBindPins (fun i => (mid i).vkBytes) pins →
        ∀ (progA : Aiur.Modules.Program Fp) (preparedA : Aiur.Modules.Prepared progA)
          (s : Generic.Source Fp),
        preparedA.environment.source = s →
        (∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr") →
        ∀ (vkA : ByteArray) (tbl : FlatIxvmTables) (kA : Key)
          (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
          (rootA rootV : Digest) (idxA : Nat) (blob : List UInt8)
          (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
          (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
          (hsA : kA.toPinnedSystem = some sysA)
          (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA),
        _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA →
        InnerAggrKeyBound progA kA →
        (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest →
        (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16 →
        (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16 →
        let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
        Ep1Tiling2RelCombinedConclusion "balanced-lb5" ep1BalancedLb5Profile pinnedTiling2BalancedVkHash
          bs mid pins preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
          (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
        (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
           (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
           (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
           (Dep : _root_.Address → _root_.Address → Prop),
          Ep1Tiling2RelCombinedConclusion "balanced-lb5" ep1BalancedLb5Profile pinnedTiling2BalancedVkHash
            bs mid pins preparedA vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA
            (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV))) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, -, hacc, hterm⟩ :=
    verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1 bs hbs
  have hok := ep1Tiling2OuterClaims_ok claimBytes
  obtain ⟨-, hS, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_balancedLb5 hacc
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, hacc, hS, hAct, hok, hterm, ?_⟩
  intro hΩ _ _ _ _ _ _ hFrontDrv _ _ _ _ _ _ _ _ _ profileRows _ hLinkDrv hStrict
    _ _ hBind hRunTrans hLinked _ _ _ _ _ _ _ _ _ _ _ _ _ hbV hkV hsV hdecV hfixedV hrootV hpinV
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom mid pins hpins hBindPins
    _ preparedA _ hsrc hfind _ _ _ _ _ _ _ _ _ P hchkA hsA linkA hprog hAggrKey hkA hkAB2m16 hkVPin
  exact (ep1_claim_tiling2_balanced_relativized_extract_fixed_ixvm_aggr
    bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    mid pins hpins hBindPins preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey
    hkA hkAB2m16 hkVPin).2.2.2.2.2.2

/-! ### Deployed 4-Hop Shape Specialization (`tools/ep1-tiling2/outer-meta.json`) -/

/-- **Deployed-shape 4-hop `ChildKnowledgeAfter`-free EP1 conclusion:** instantiates
`Ep1Tiling2RelCombinedConclusion` directly on `deployed : DeployedTiling2MidHops` (wide
`CompressWrap` hop 1 with `SegOuterLink` + chunked `FixedHop` hops 2–3) and pairs it with
`Ep1Tiling2DeployedShapeMatches`, `deployed.bindsPins_shape_aligned`, and explicit
`DeployedTiling2TerminalAligned` for terminal hop 4 (`FixedHop` on `deployed.hop3.vkBytes`,
`shard_width = 20`). -/
def Ep1Tiling2DeployedRelCombinedConclusion
    (profile : String) (Pf0 : Profile) (pinnedVkHash : Blake3.Blake3Hash)
    (bs : ByteArray) (deployed : DeployedTiling2MidHops) (pins : Fin 3 → OuterHopPin)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (vkV vkA : ByteArray) (tbl : FlatIxvmTables)
    (kA kV : Key) (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks)
    {rootA rootV : Digest} (idxA idxV : Nat) {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  Ep1Tiling2DeployedShapeMatches ∧
  pins = ep1Tiling2Pins ∧
  Ep1Tiling2RelCombinedConclusion profile Pf0 pinnedVkHash bs deployed.toMid pins preparedA
    vkV vkA tbl kA kV sysA sysV TA TV idxA idxV P hchkA hsA linkA InnerFails

/-- **Deployed-shape 4-hop `"compact-lb5"` (`verifyEp1ClaimTiling2CompactPinned`)
`ChildKnowledgeAfter`-free relativized-ROM extraction corollary** (universe-polymorphic in `u`),
instantiating hop 1 as wide segmented `CompressWrap` (`ShippedSegPinnedHop` / `SegOuterLink`) and
hops 2–3 as chunked `FixedHop` (`ShippedMixedStrictPinnedHop`), matching
`tools/ep1-tiling2/outer-meta.json`. -/
theorem ep1_claim_tiling2_compact_deployed_4hop_relativized_extract_fixed_ixvm_aggr
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2CompactPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (deployed : DeployedTiling2MidHops) (pins : Fin 3 → OuterHopPin)
    (hDeployedPins : deployed.bindsPins pins)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {vkA : ByteArray} {tbl : FlatIxvmTables} {kA : Key}
    {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA : Nat} {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1Tiling2DeployedRelCombinedConclusion "compact-lb5" ep1CompactLb5Profile
      pinnedTiling2CompactVkHash bs deployed pins preparedA vkV vkA tbl kA kV sysA sysV TA TV
      idxA idxV P hchkA hsA linkA (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
    (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
       (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
       (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
       (Dep : _root_.Address → _root_.Address → Prop),
      Ep1Tiling2DeployedRelCombinedConclusion "compact-lb5" ep1CompactLb5Profile
        pinnedTiling2CompactVkHash bs deployed pins preparedA vkV vkA tbl kA kV sysA sysV TA TV
        idxA idxV P hchkA hsA linkA
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)) := by
  have hpEq := (deployed.bindsPins_shape_aligned hDeployedPins).1
  obtain ⟨h1, h2, h3, h4, h5, h6, hC, hS⟩ :=
    ep1_claim_tiling2_compact_relativized_extract_fixed_ixvm_aggr
      bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
      deployed.toMid pins hDeployedPins.1 hDeployedPins.2
      preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey hkA hkAB2m16 hkVPin
  exact ⟨h1, h2, h3, h4, h5, h6,
    ⟨ep1Tiling2DeployedShapeMatches, hpEq, hC⟩,
    fun cfg view hashedBlobs refs b₀ entries Dep =>
      ⟨ep1Tiling2DeployedShapeMatches, hpEq, hS cfg view hashedBlobs refs b₀ entries Dep⟩⟩

/-- **Deployed-shape 4-hop `"balanced-lb5"` (`verifyEp1ClaimTiling2BalancedPinned`)
`ChildKnowledgeAfter`-free relativized-ROM extraction corollary** (universe-polymorphic in `u`). -/
theorem ep1_claim_tiling2_balanced_deployed_4hop_relativized_extract_fixed_ixvm_aggr
    (bs : ByteArray) (hbs : verifyEp1ClaimTiling2BalancedPinned bs = true)
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String} {limits : Ix.Kernel.Admission.Limits}
    {noInlineAddrs : List IxCC.Ixon.Address} {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool}
    (profileRows : Std.HashMap String Nat) {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV) (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV) (hfixedV : Ix.Cert.MultiStark.Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903) (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (deployed : DeployedTiling2MidHops) (pins : Fin 3 → OuterHopPin)
    (hDeployedPins : deployed.bindsPins pins)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {vkA : ByteArray} {tbl : FlatIxvmTables} {kA : Key}
    {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA : Nat} {blob : List UInt8}
    (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest)
    (hkAB2m16 : (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16)
    (hkVPin : (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16) :
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Ix.Cert.MultiStark.Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    Ep1Tiling2DeployedRelCombinedConclusion "balanced-lb5" ep1BalancedLb5Profile
      pinnedTiling2BalancedVkHash bs deployed pins preparedA vkV vkA tbl kA kV sysA sysV TA TV
      idxA idxV P hchkA hsA linkA (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
    (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
       (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
       (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
       (Dep : _root_.Address → _root_.Address → Prop),
      Ep1Tiling2DeployedRelCombinedConclusion "balanced-lb5" ep1BalancedLb5Profile
        pinnedTiling2BalancedVkHash bs deployed pins preparedA vkV vkA tbl kA kV sysA sysV TA TV
        idxA idxV P hchkA hsA linkA
        (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV)) := by
  have hpEq := (deployed.bindsPins_shape_aligned hDeployedPins).1
  obtain ⟨h1, h2, h3, h4, h5, h6, hC, hS⟩ :=
    ep1_claim_tiling2_balanced_relativized_extract_fixed_ixvm_aggr
      bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
      hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
      deployed.toMid pins hDeployedPins.1 hDeployedPins.2
      preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey hkA hkAB2m16 hkVPin
  exact ⟨h1, h2, h3, h4, h5, h6,
    ⟨ep1Tiling2DeployedShapeMatches, hpEq, hC⟩,
    fun cfg view hashedBlobs refs b₀ entries Dep =>
      ⟨ep1Tiling2DeployedShapeMatches, hpEq, hS cfg view hashedBlobs refs b₀ entries Dep⟩⟩

/-- **Route D `Ep1Bridge`-shaped deployed 4-hop `"compact-lb5"` `ChildKnowledgeAfter`-free
extraction theorem** (literal top-level type
`∀ (bs : ByteArray), verifyEp1ClaimTiling2CompactPinned bs = true → P`, zero universe parameters,
zero preceding binders), aligned with `tools/ep1-tiling2/outer-meta.json`. -/
theorem verifyEp1ClaimTiling2CompactPinned_deployed_4hop_relativized_extract_ep1
    (bs : ByteArray)
    (hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2CompactPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2CompactVkHash ∧
      Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedTiling2CompactVkDigest ∧
      Ep1Tiling2DeployedShapeMatches ∧
      outerAcceptsStrict false "compact-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      ep1CompactLb5ProfileStrict.verifyCompactSingleBytesOf keyedDigest
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      outerFixedActiveOk vkBytes compactBytes = true ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      TerminalOuterSoundBits124 "compact-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes ∧
      (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0})
          (bytes : ByteArray) (roots : List String) (limits : Ix.Kernel.Admission.Limits)
          (noInlineAddrs : List IxCC.Ixon.Address) (frontOpts : FrontOptions) (fr : Front),
        frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr →
        ∀ (env? : Option IxCC.Ixon.V3.Env) (rootIdx : Nat) (sched : CircuitSchedule)
          (compression : CompressionOptions) (fuelErase : Bool) (fuelEraseMin : Nat)
          (deadFieldErase constFold partialEvalTargeted : Bool)
          (profileRows : Std.HashMap String Nat) (l : TypedLinked),
        linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
          true false false compression fuelErase fuelEraseMin deadFieldErase
          constFold partialEvalTargeted true true true profileRows = .ok l →
        (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
          none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true →
        ∀ (manifestRoot : IxCC.Src.CId) (transCIds : PureVerifyCIds),
        checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true →
        (∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
          ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
            [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
            .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) →
        IxCC.AiurBackend.StreamBindings.checkLinked l = true →
        ∀ (groupsV : List (String × List String)) (exV : Aiur.Execution.Export Fp)
          (pCfg : PerChipConfig) (idV : String → Except String Nat)
          (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
          (idxV : Nat) (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
          (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray),
        buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩ →
        formalKeyOfCertPerChip pcV exV idxV = .ok kV →
        kV.toPinnedSystem = some sysV →
        decodeKey vkV = some kV →
        Ix.Cert.MultiStark.Pinned.noFixedOk kV = false →
        rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true →
        checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true →
        pcV.cert.compiled.inlined.program.functions.length = 1706 →
        pcV.cert.compiled.inlined.maxExpandDepth = 5 →
        fuelEraseMin = 4611686018427387903 →
        constFold = true →
        activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 →
        activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 →
        effectiveRomDepthBound pcV.cert.compiled.system
          pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 →
        ∀ (deployed : DeployedTiling2MidHops) (pins : Fin 3 → OuterHopPin),
        deployed.bindsPins pins →
        ∀ (progA : Aiur.Modules.Program Fp) (preparedA : Aiur.Modules.Prepared progA)
          (s : Generic.Source Fp),
        preparedA.environment.source = s →
        (∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr") →
        ∀ (vkA : ByteArray) (tbl : FlatIxvmTables) (kA : Key)
          (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
          (rootA rootV : Digest) (idxA : Nat) (blob : List UInt8)
          (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
          (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
          (hsA : kA.toPinnedSystem = some sysA)
          (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA),
        _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA →
        InnerAggrKeyBound progA kA →
        (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest →
        (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16 →
        (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16 →
        let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
        Ep1Tiling2DeployedRelCombinedConclusion "compact-lb5" ep1CompactLb5Profile
          pinnedTiling2CompactVkHash bs deployed pins preparedA vkV vkA tbl kA kV sysA sysV TA TV
          idxA idxV P hchkA hsA linkA (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
        (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
           (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
           (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
           (Dep : _root_.Address → _root_.Address → Prop),
          Ep1Tiling2DeployedRelCombinedConclusion "compact-lb5" ep1CompactLb5Profile
            pinnedTiling2CompactVkHash bs deployed pins preparedA vkV vkA tbl kA kV sysA sysV TA TV
            idxA idxV P hchkA hsA linkA
            (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV))) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, -, hacc, hterm⟩ :=
    verifyEp1ClaimTiling2CompactPinned_sound_bits_124_ep1 bs hbs
  have hok := ep1Tiling2OuterClaims_ok claimBytes
  obtain ⟨-, hS, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_compactLb5 hacc
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, ep1Tiling2DeployedShapeMatches,
    hacc, hS, hAct, hok, hterm, ?_⟩
  intro hΩ _ _ _ _ _ _ hFrontDrv _ _ _ _ _ _ _ _ _ profileRows _ hLinkDrv hStrict
    _ _ hBind hRunTrans hLinked _ _ _ _ _ _ _ _ _ _ _ _ _ hbV hkV hsV hdecV hfixedV hrootV hpinV
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom deployed pins hDeployedPins
    _ preparedA _ hsrc hfind _ _ _ _ _ _ _ _ _ P hchkA hsA linkA hprog hAggrKey hkA hkAB2m16 hkVPin
  exact (ep1_claim_tiling2_compact_deployed_4hop_relativized_extract_fixed_ixvm_aggr
    bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    deployed pins hDeployedPins preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey
    hkA hkAB2m16 hkVPin).2.2.2.2.2.2

/-- **Route D `Ep1Bridge`-shaped deployed 4-hop `"balanced-lb5"` `ChildKnowledgeAfter`-free
extraction theorem** (literal top-level type
`∀ (bs : ByteArray), verifyEp1ClaimTiling2BalancedPinned bs = true → P`, zero universe parameters,
zero preceding binders), aligned with `tools/ep1-tiling2/outer-meta.json`. -/
theorem verifyEp1ClaimTiling2BalancedPinned_deployed_4hop_relativized_extract_ep1
    (bs : ByteArray)
    (hbs : Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2BalancedPinned bs = true) :
    ∃ vkBytes claimBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimBytes, compactBytes) ∧
      Blake3.Pure.hash vkBytes = pinnedTiling2BalancedVkHash ∧
      Cryptix.CertiFRI.P3.Blake3.hash vkBytes = pinnedTiling2BalancedVkDigest ∧
      Ep1Tiling2DeployedShapeMatches ∧
      outerAcceptsStrict false "balanced-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      ep1BalancedLb5ProfileStrict.verifyCompactSingleBytesOf keyedDigest
        vkBytes (ep1Tiling2OuterClaims claimBytes) compactBytes = true ∧
      outerFixedActiveOk vkBytes compactBytes = true ∧
      outerClaimOkTiling2Checked ep1Tiling2TerminalSpec true ep1Tiling2HopPins
        (ep1Tiling2OuterClaims claimBytes)
        (digestBytes pinnedAggrCVkDigest)
        (Cryptix.CertiFRI.P3.blake3 (ep1Statement claimBytes)) = true ∧
      TerminalOuterSoundBits124 "balanced-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes) compactBytes ∧
      (∀ (hΩ : Ix.Kernel.VSet.OmegaUniverses.{0})
          (bytes : ByteArray) (roots : List String) (limits : Ix.Kernel.Admission.Limits)
          (noInlineAddrs : List IxCC.Ixon.Address) (frontOpts : FrontOptions) (fr : Front),
        frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr →
        ∀ (env? : Option IxCC.Ixon.V3.Env) (rootIdx : Nat) (sched : CircuitSchedule)
          (compression : CompressionOptions) (fuelErase : Bool) (fuelEraseMin : Nat)
          (deadFieldErase constFold partialEvalTargeted : Bool)
          (profileRows : Std.HashMap String Nat) (l : TypedLinked),
        linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
          true false false compression fuelErase fuelEraseMin deadFieldErase
          constFold partialEvalTargeted true true true profileRows = .ok l →
        (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
          none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true →
        ∀ (manifestRoot : IxCC.Src.CId) (transCIds : PureVerifyCIds),
        checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true →
        (∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
          ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
            [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
            .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) →
        IxCC.AiurBackend.StreamBindings.checkLinked l = true →
        ∀ (groupsV : List (String × List String)) (exV : Aiur.Execution.Export Fp)
          (pCfg : PerChipConfig) (idV : String → Except String Nat)
          (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
          (idxV : Nat) (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
          (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray),
        buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩ →
        formalKeyOfCertPerChip pcV exV idxV = .ok kV →
        kV.toPinnedSystem = some sysV →
        decodeKey vkV = some kV →
        Ix.Cert.MultiStark.Pinned.noFixedOk kV = false →
        rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true →
        checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true →
        pcV.cert.compiled.inlined.program.functions.length = 1706 →
        pcV.cert.compiled.inlined.maxExpandDepth = 5 →
        fuelEraseMin = 4611686018427387903 →
        constFold = true →
        activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1 →
        activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54 →
        effectiveRomDepthBound pcV.cert.compiled.system
          pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880 →
        ∀ (deployed : DeployedTiling2MidHops) (pins : Fin 3 → OuterHopPin),
        deployed.bindsPins pins →
        ∀ (progA : Aiur.Modules.Program Fp) (preparedA : Aiur.Modules.Prepared progA)
          (s : Generic.Source Fp),
        preparedA.environment.source = s →
        (∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr") →
        ∀ (vkA : ByteArray) (tbl : FlatIxvmTables) (kA : Key)
          (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
          (rootA rootV : Digest) (idxA : Nat) (blob : List UInt8)
          (P : StaticPolicy s vkV vkA tbl kA kV rootA rootV idxA idxV blob)
          (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
          (hsA : kA.toPinnedSystem = some sysA)
          (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA),
        _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA →
        InnerAggrKeyBound progA kA →
        (_root_.AddressV05.blake3Pure (encodeKey kA)).hash = digestBytes pinnedAggrCVkDigest →
        (_root_.Address.b2m16Pure (encodeKey kA)).hash = digest64Bytes pinnedAggrCVkB2m16 →
        (_root_.Address.b2m16Pure vkV).hash = digest64Bytes pinnedIxvmCVkB2m16 →
        let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
        Ep1Tiling2DeployedRelCombinedConclusion "balanced-lb5" ep1BalancedLb5Profile
          pinnedTiling2BalancedVkHash bs deployed pins preparedA vkV vkA tbl kA kV sysA sysV TA TV
          idxA idxV P hchkA hsA linkA (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) ∧
        (∀ (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
           (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
           (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
           (Dep : _root_.Address → _root_.Address → Prop),
          Ep1Tiling2DeployedRelCombinedConclusion "balanced-lb5" ep1BalancedLb5Profile
            pinnedTiling2BalancedVkHash bs deployed pins preparedA vkV vkA tbl kA kV sysA sysV TA TV
            idxA idxV P hchkA hsA linkA
            (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV))) := by
  obtain ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, -, hacc, hterm⟩ :=
    verifyEp1ClaimTiling2BalancedPinned_sound_bits_124_ep1 bs hbs
  have hok := ep1Tiling2OuterClaims_ok claimBytes
  obtain ⟨-, hS, hAct⟩ := outerAcceptsStrict_implies_verifyCompactSingleBytesOf outerProfile_balancedLb5 hacc
  refine ⟨vkBytes, claimBytes, compactBytes, hdec, hpure, hdig, ep1Tiling2DeployedShapeMatches,
    hacc, hS, hAct, hok, hterm, ?_⟩
  intro hΩ _ _ _ _ _ _ hFrontDrv _ _ _ _ _ _ _ _ _ profileRows _ hLinkDrv hStrict
    _ _ hBind hRunTrans hLinked _ _ _ _ _ _ _ _ _ _ _ _ _ hbV hkV hsV hdecV hfixedV hrootV hpinV
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom deployed pins hDeployedPins
    _ preparedA _ hsrc hfind _ _ _ _ _ _ _ _ _ P hchkA hsA linkA hprog hAggrKey hkA hkAB2m16 hkVPin
  exact (ep1_claim_tiling2_balanced_deployed_4hop_relativized_extract_fixed_ixvm_aggr
    bs hbs hΩ hFrontDrv profileRows hLinkDrv hStrict hBind hRunTrans hLinked
    hbV hkV hsV hdecV hfixedV hrootV hpinV hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
    deployed pins hDeployedPins preparedA hsrc hfind P hchkA hsA linkA hprog hAggrKey
    hkA hkAB2m16 hkVPin).2.2.2.2.2.2

/-! ## Section 6: Non-Vacuity Witnesses, Separation, Negative Controls, & Axiom Guards -/

/-- General refutation of `OuterRelativizedAfter` at the outer-to-inner hop. -/
theorem not_outerRelativizedAfter_of_false_outer_child {K AttO : Type}
    {setup : OracleComp ByteAns K}
    {specO : ThreeStageOuterSpec Digest AttO}
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO}
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {k : K} {l₀ l : Log ByteAns} {ko : Digest} {cp : ByteArray × ByteArray} {c : ByteNode}
    (hsetup : Outcome setup [] k l₀) (hpre : l₀ <+: l)
    (hAcc : Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp))
    (hG : specO.OuterStmt ko cp) (hc : c ∈ outerChildren l ko cp)
    (hlog : CallsLogged (outerCalls l ko cp c) l)
    (f : DomainSep.KeyedInput → Digest)
    (hrej : R_inner.verifier.verdict (l.toFun f) c = false) :
    ¬ OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls := fun hRel => by
  have hst := hRel.outerStays k l₀ l ko cp hsetup hpre hAcc hG c hc hlog
  have hrun := (R_inner.verifier.run_eq c (l.toFun f)).symm.trans (hst.run_toFun f)
  rw [hrej] at hrun; cases hrun

/-- General refutation of `MultiHopRelativizedAfter` at an intermediate hop. -/
theorem not_multiHopRelativizedAfter_of_false_mid_child {K : Type} {m : ℕ} {AttO : Type}
    {setup : OracleComp ByteAns K}
    {specFinal : ThreeStageOuterSpec Digest AttO}
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {vMid : Fin m → RomVerifier ByteAns ByteNode}
    {goodMid : Fin m → Log ByteAns → ByteNode → Prop}
    {RInner : RecSystem ByteAns ByteNode}
    {chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {chMid : Fin m → Log ByteAns → ByteNode → List ByteNode}
    {callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {k : K} {l₀ l : Log ByteAns} {i : Fin m} {bn c : ByteNode}
    (hsetup : Outcome setup [] k l₀) (hpre : l₀ <+: l)
    (hAcc : Accepts (vMid i) l bn) (hG : goodMid i l bn) (hc : c ∈ chMid i l bn)
    (hlog : CallsLogged (callsMid i l bn c) l)
    (f : DomainSep.KeyedInput → Digest)
    (hrej : (midChildVerifyM vMid RInner.verifier i c).run (l.toFun f) = false) :
    ¬ MultiHopRelativizedAfter setup specFinal VFinal vMid goodMid RInner
        chFinal chMid callsFinal callsMid := fun hRel => by
  have hst := hRel.midStays k l₀ i l bn hsetup hpre hAcc hG c hc hlog
  have hrun := hst.run_toFun f
  rw [hrej] at hrun; cases hrun

/-- Reuses `OuterRelExtract.outerRelativized_honest_nonvacuous` via
`OuterRelativizedAfter.of_outerRelativized` to confirm `OuterRelativizedAfter` holds for any
setup on an oracle-querying 1-hop system. -/
theorem outerRelativizedAfter_of_honest_nonvacuous {K : Type} (setup : OracleComp ByteAns K) :
    ∃ (specO : ThreeStageOuterSpec Digest Digest)
      (V : (DomainSep.KeyedInput → Digest) → Digest → Bool)
      (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
      (R_inner : RecSystem ByteAns ByteNode)
      (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
      (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns),
      OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls :=
  ⟨_, _, _, _, _, _,
    OuterRelativizedAfter.of_outerRelativized setup outerRelativized_honest_nonvacuous.1⟩

private def toySetupKey : DomainSep.KeyedInput := DomainSep.plainInput (ByteArray.mk #[0])
private def toyChildKey : DomainSep.KeyedInput := DomainSep.plainInput (ByteArray.mk #[1])

private theorem toySetupKey_ne_childKey : toySetupKey ≠ toyChildKey := by
  intro h
  have h1 := congrArg (fun x : DomainSep.KeyedInput => x.payload.data.toList) h
  cases h1

private noncomputable def toyDigestOf (b : ByteArray) : Digest :=
  @dite _ (∃ d : Digest, b = d.toBytes) (Classical.propDecidable _)
    (fun h => h.choose) (fun _ => default)

private theorem toyDigestOf_toBytes (d : Digest) : toyDigestOf d.toBytes = d := by
  unfold toyDigestOf
  have hex : ∃ d' : Digest, d.toBytes = d'.toBytes := ⟨d, rfl⟩
  rw [dite_eq_left hex]
  exact DomainSep.digest_toBytes_injective hex.choose_spec.symm

private noncomputable def toyOuterVerdict (G : DomainSep.KeyedInput → Digest)
    (cp : ByteArray × ByteArray) : Bool :=
  @decide (cp.1 = (G toySetupKey).toBytes ∧ cp.2 = (G toyChildKey).toBytes)
    (Classical.propDecidable _)

private noncomputable def toyOuterVerifyM (cp : ByteArray × ByteArray) : OracleComp ByteAns Bool :=
  (query toySetupKey).bind fun r =>
    (query toyChildKey).bind fun d =>
      .pure (@decide (cp.1 = r.toBytes ∧ cp.2 = d.toBytes) (Classical.propDecidable _))

private theorem toyOuterHV : ComputesByteVerifier toyOuterVerdict 2 toyOuterVerifyM where
  run_eq _ _ := rfl
  queryBound _ := (queryBound_query toySetupKey).bind (m := 1) fun _ =>
    (queryBound_query toyChildKey).bind (m := 0) fun _ => trivial

private noncomputable def toyOuterSpec : ThreeStageOuterSpec Digest (ByteArray × ByteArray) where
  setupO := .pure default
  queryBoundSetupO := 0
  setupO_queryBound := queryBound_pure _ 0
  vkBytesO := Digest.toBytes
  attemptO _ cp := cp
  verifyO := toyOuterVerifyM
  queryBoundVerifyO := 2
  verifyO_queryBound := toyOuterHV.queryBound
  OuterAccepts _ cp l :=
    ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      cp.1 = (G toySetupKey).toBytes ∧ cp.2 = (G toyChildKey).toBytes
  outerAccepts_dlookup _ _ _ _ _ hEq := by
    constructor <;> rintro ⟨G, hG, h1, h2⟩
    · exact ⟨G, fun x y hxy => hG x y ((hEq x).trans hxy), h1, h2⟩
    · exact ⟨G, fun x y hxy => hG x y ((hEq x).symm.trans hxy), h1, h2⟩
  outerAccepts_prefix_anti hpre := fun ⟨G, hG, h1, h2⟩ =>
    ⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), h1, h2⟩
  OuterStmt _ _ := True

private noncomputable def toyInnerVerifier : RomVerifier ByteAns ByteNode where
  verdict G bn :=
    @decide (bn.1 = (G toySetupKey).toBytes ∧ bn.2.1 = (G toyChildKey).toBytes)
      (Classical.propDecidable _)
  verifyM bn :=
    (query toySetupKey).bind fun r =>
      (query toyChildKey).bind fun d =>
        .pure (@decide (bn.1 = r.toBytes ∧ bn.2.1 = d.toBytes) (Classical.propDecidable _))
  queries := 2
  run_eq _ _ := rfl
  queryBound _ := (queryBound_query toySetupKey).bind (m := 1) fun _ =>
    (queryBound_query toyChildKey).bind (m := 0) fun _ => trivial

/-- Setup-bound inner recursive system whose `calls` table records only `toyChildKey`, omitting
`toySetupKey` (present solely in the setup prefix `l₀`), mirroring `twoKeyEntryRecSystemWeakM`. -/
private noncomputable def toyInnerSystem : RecSystem ByteAns ByteNode where
  verifier := toyInnerVerifier
  Good l bn :=
    ∃ r d : Digest, l.dlookup toySetupKey = some r ∧ l.dlookup toyChildKey = some d ∧
      bn.1 = r.toBytes ∧ bn.2.1 = d.toBytes
  children _ bn :=
    match bn.2.2.data.toList with
    | [] => []
    | _ :: rest => [(bn.1, bn.2.1, ⟨rest.toArray⟩)]
  calls _ bn _ := [⟨toyChildKey, toyDigestOf bn.2.1⟩]

private theorem toy_twoQuery_lookup {l : Log ByteAns} {r d : Digest} {P : Digest → Digest → Prop}
    (hr : l.dlookup toySetupKey = some r) (hd : l.dlookup toyChildKey = some d) (hP : P r d) :
    Outcome ((query toySetupKey).bind fun r' => (query toyChildKey).bind fun d' =>
      .pure (@decide (P r' d') (Classical.propDecidable _))) l true l :=
  outcome_bind.mpr ⟨r, l, (outcome_queryBind_of_lookup hr _ _ _).mpr ⟨rfl, rfl⟩,
    outcome_bind.mpr ⟨d, l, (outcome_queryBind_of_lookup hd _ _ _).mpr ⟨rfl, rfl⟩,
      ⟨(@decide_eq_true _ (Classical.propDecidable _) hP).symm, rfl⟩⟩⟩

private theorem toy_twoQuery_elim {l : Log ByteAns} {P : Digest → Digest → Prop}
    (h : Outcome ((query toySetupKey).bind fun r' => (query toyChildKey).bind fun d' =>
      .pure (@decide (P r' d') (Classical.propDecidable _))) l true l) :
    ∃ r d : Digest, l.dlookup toySetupKey = some r ∧ l.dlookup toyChildKey = some d ∧ P r d := by
  have bind_self : ∀ {α β : Type} {c : OracleComp ByteAns α} {k : α → OracleComp ByteAns β}
      {b : β}, Outcome (c.bind k) l b l → ∃ a, Outcome c l a l ∧ Outcome (k a) l b l := by
    intro _ _ _ _ _ hc
    obtain ⟨a, l₁, h1, h2⟩ := outcome_bind.mp hc
    obtain ⟨t, ht⟩ := h1.prefix
    have hlen := h2.prefix.length_le
    rw [← ht, List.length_append] at hlen
    have : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp only [List.append_nil] at ht; subst ht
    exact ⟨a, h1, h2⟩
  obtain ⟨r, hq1, hrest⟩ := bind_self h
  cases hr : l.dlookup toySetupKey with
  | none =>
    obtain ⟨_, _, hlen⟩ := (outcome_queryBind_of_fresh hr _ _ _).mp hq1
    have := congrArg List.length hlen; simp at this
  | some r₀ =>
    have h1 := (outcome_queryBind_of_lookup hr _ _ _).mp hq1
    obtain ⟨rfl, -⟩ := outcome_pure.mp h1
    obtain ⟨d, hq2, hpure⟩ := bind_self hrest
    cases hd : l.dlookup toyChildKey with
    | none =>
      obtain ⟨_, _, hlen⟩ := (outcome_queryBind_of_fresh hd _ _ _).mp hq2
      have := congrArg List.length hlen; simp at this
    | some d₀ =>
      have h2 := (outcome_queryBind_of_lookup hd _ _ _).mp hq2
      obtain ⟨rfl, -⟩ := outcome_pure.mp h2
      obtain ⟨hdec, -⟩ := outcome_pure.mp hpure
      exact ⟨r, d, rfl, rfl, @of_decide_eq_true _ (Classical.propDecidable _) hdec.symm⟩

private theorem toy_singleton_lookup {d₀ : Digest} {x : DomainSep.KeyedInput} {y : ByteAns x}
    (hxy : ([(⟨toyChildKey, d₀⟩ : Sigma ByteAns)]).dlookup x = some y) :
    x = toyChildKey ∧ y = d₀ := by
  simp [List.dlookup] at hxy
  exact ⟨hxy.1.symm, hxy.2.symm⟩

private theorem toy_dlookup_append_singleton_of_none :
    ∀ {la : Log ByteAns} {x : DomainSep.KeyedInput} {a : Digest},
      la.dlookup x = none → (la ++ [(⟨x, a⟩ : Sigma ByteAns)]).dlookup x = some a
  | [], _, _, _ => by simp
  | ⟨_, _⟩ :: _, _, _, h => by
    simp only [List.cons_append, List.dlookup] at h ⊢
    split at h
    · cases h
    · split
      · contradiction
      · exact toy_dlookup_append_singleton_of_none h

private theorem toy_query_dlookup {x : DomainSep.KeyedInput} {y : Digest} {l l' : Log ByteAns}
    (h : Outcome (query x) l y l') : l'.dlookup x = some y := by
  rcases outcome_query.mp h with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
  · exact hl
  · exact toy_dlookup_append_singleton_of_none hl

private theorem toy_outer_verifyM_not_false {cp : ByteArray × ByteArray} {l₁ l : Log ByteAns}
    (hv : Outcome (toyOuterVerifyM cp) l₁ false l) (hAcc : toyOuterSpec.OuterAccepts default cp l) :
    False := by
  obtain ⟨G, hG, h1, h2⟩ := hAcc
  obtain ⟨r, _, hqr, hrest⟩ := outcome_bind.mp hv
  obtain ⟨d, _, hqd, hp⟩ := outcome_bind.mp hrest
  obtain ⟨hok, -⟩ := outcome_pure.mp hp
  have hrl : l.dlookup toySetupKey = some r :=
    dlookup_of_prefix (toy_query_dlookup hqr) (hqd.prefix.trans hp.prefix)
  have hdl : l.dlookup toyChildKey = some d :=
    dlookup_of_prefix (toy_query_dlookup hqd) hp.prefix
  rw [hG _ _ hrl] at h1
  rw [hG _ _ hdl] at h2
  have hdec : @decide (cp.1 = r.toBytes ∧ cp.2 = d.toBytes) (Classical.propDecidable _) = true :=
    @decide_eq_true _ (Classical.propDecidable _) ⟨h1, h2⟩
  rw [hdec] at hok
  cases hok

private theorem toy_outer_acc_false_zero {Node : Type}
    (setup : OracleComp ByteAns (Digest × Digest))
    (adv : Digest × Digest → OracleComp ByteAns Digest)
    (cpOf : (Digest × Digest) × Digest → ByteArray × ByteArray)
    (V : RomVerifier ByteAns Node) (root : (Digest × Digest) × Digest → Node)
    (hrv : ∀ p, V.verifyM (root p) = toyOuterVerifyM (cpOf p)) :
    prob (fun r l => toyOuterSpec.OuterAccepts r.1.1.2 (cpOf r.1) l ∧ r.2 = false)
      (experiment V (afterSetup setup adv) root) [] = 0 := by
  refine prob_eq_zero_of_outcome fun r l hout ⟨hAcc, hf⟩ => ?_
  obtain ⟨p, _, _, hrest⟩ := outcome_bind.mp hout
  obtain ⟨b, _, hv, hp⟩ := outcome_bind.mp hrest
  obtain ⟨hreq, rfl⟩ := outcome_pure.mp hp
  subst hreq
  dsimp only at hf
  subst hf
  rw [hrv] at hv
  exact toy_outer_verifyM_not_false hv hAcc

/-- **Non-vacuity and strict separation witness for `OuterRelativizedAfter` and
`MultiHopRelativizedAfter`:** on a 2-slot setup-bound system over `ByteAns` whose child call tables
record `toyChildKey` while omitting `toySetupKey` (present only in the setup prefix `l₀`):
1. both `OuterRelativizedAfter` (1-hop) and `MultiHopRelativizedAfter` (4-hop, `m = 3`) hold;
2. both unguarded `OuterRelativized` and `MultiHopRelativized` fail (strict separation);
3. acceptance + oracle consistency holds with probability `1`, the oracle-consistent failure bound
   is `≤ 1 / 2 ^ 256 < 1`, and the logged failure bound is `≤ 0`;
4. a distinct setup key `r' ≠ r` refutes zero-fresh-query verification (wrong-key negative control). -/
theorem setupBound_outer_and_fourHop_relativizedAfter_nonvacuous :
    let setup : OracleComp ByteAns (Digest × Digest) :=
      pairSetup (query toySetupKey) toyOuterSpec.setupO
    let chOuter : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode :=
      fun _ _ cp => [(cp.1, cp.2, ByteArray.empty)]
    let callsOuter : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns :=
      fun _ _ cp _ => [⟨toyChildKey, toyDigestOf cp.2⟩]
    let chMid : Fin 3 → Log ByteAns → ByteNode → List ByteNode :=
      fun _ _ bn => [(bn.1, bn.2.1, ByteArray.empty)]
    let callsMid : Fin 3 → Log ByteAns → ByteNode → ByteNode → Log ByteAns :=
      fun _ _ bn _ => [⟨toyChildKey, toyDigestOf bn.2.1⟩]
    let R1 := outerUnifiedRecSystem toyOuterSpec toyOuterHV toyInnerSystem chOuter callsOuter
    let R4 := multiHopUnifiedRecSystem toyOuterSpec toyOuterHV (fun (_ : Fin 3) => toyInnerVerifier)
      (fun _ => toyInnerSystem.Good) toyInnerSystem chOuter chMid callsOuter callsMid
    let adv : Digest × Digest → OracleComp ByteAns Digest := fun _ => query toyChildKey
    let cpOf : (Digest × Digest) × Digest → ByteArray × ByteArray :=
      fun p => (p.1.1.toBytes, p.2.toBytes)
    let E1 := experiment R1.verifier (afterSetup setup adv) (fun p => .outer p.1.2 (cpOf p))
    let E4 := experiment R4.verifier (afterSetup setup adv) (fun p => .finalHop p.1.2 (cpOf p))
    OuterRelativizedAfter setup toyOuterSpec toyOuterHV toyInnerSystem chOuter callsOuter ∧
    ¬ OuterRelativized toyOuterSpec toyOuterHV toyInnerSystem chOuter callsOuter ∧
    MultiHopRelativizedAfter setup toyOuterSpec toyOuterVerdict (fun (_ : Fin 3) => toyInnerVerifier)
      (fun _ => toyInnerSystem.Good) toyInnerSystem chOuter chMid callsOuter callsMid ∧
    ¬ MultiHopRelativized toyOuterSpec toyOuterVerdict (fun (_ : Fin 3) => toyInnerVerifier)
      (fun _ => toyInnerSystem.Good) toyInnerSystem chOuter chMid callsOuter callsMid ∧
    prob (fun rl l' => toyOuterSpec.OuterAccepts rl.1.1.1.2 (cpOf rl.1.1) rl.2 ∧
        ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R1 rl.2 (.outer rl.1.1.1.2 (cpOf rl.1.1)) 1 G)
      (resolveTree R1 1 (fun r => .outer r.1.1.2 (cpOf r.1)) E1) [] = 1 ∧
    prob (fun r l => toyOuterSpec.OuterAccepts r.1.1.2 (cpOf r.1) l ∧
        ValidTreeCallsLogged R1 l (.outer r.1.1.2 (cpOf r.1)) 1 ∧
        ∃ p bn, p.length ≤ 1 ∧ nodeAt R1.children l (.outer r.1.1.2 (cpOf r.1)) p = some (.inner bn) ∧
          bn.1.size ≠ 32) E1 [] ≤ 0 ∧
    prob (fun rl l' => toyOuterSpec.OuterAccepts rl.1.1.1.2 (cpOf rl.1.1) rl.2 ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R4 rl.2 (.finalHop rl.1.1.1.2 (cpOf rl.1.1)) 4 G) ∧
        ∃ p bn, p.length ≤ 4 ∧
          nodeAt R4.children rl.2 (.finalHop rl.1.1.1.2 (cpOf rl.1.1)) p = some (.inner bn) ∧
          bn.1.size ≠ 32)
      (resolveTree R4 4 (fun r => .finalHop r.1.1.2 (cpOf r.1)) E4) [] ≤ 1 / (2 : ℝ) ^ 256 ∧
    (1 : ℝ) / (2 : ℝ) ^ 256 < 1 ∧
    (∃ r r' : Digest, r ≠ r' ∧
      ¬ Outcome (toyInnerVerifier.verifyM (r'.toBytes, r.toBytes, ByteArray.empty))
          [⟨toySetupKey, r⟩, ⟨toyChildKey, r⟩] true [⟨toySetupKey, r⟩, ⟨toyChildKey, r⟩]) := by
  intro setup chOuter callsOuter chMid callsMid R1 R4 adv cpOf E1 E4
  have hSetupLook : ∀ {p l₀ l}, Outcome setup [] p l₀ → l₀ <+: l →
      l.dlookup toySetupKey = some p.1 := by
    intro p l₀ l hs hpre
    obtain ⟨l₁, h1, -, h12⟩ := outcome_pairSetup hs
    obtain ⟨r', hr', rfl⟩ := (outcome_queryBind_of_fresh rfl _ _ _).mp h1
    cases hr'
    exact dlookup_of_prefix (by simp) (h12.trans hpre)
  have hOuterStays : ∀ p l₀ l ko cp, Outcome setup [] p l₀ → l₀ <+: l →
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        toyOuterVerdict G cp = true) →
      True → ∀ c ∈ chOuter l ko cp, CallsLogged (callsOuter l ko cp c) l →
      Outcome (toyInnerVerifier.verifyM c) l true l := by
    intro p l₀ l ko cp hs hpre ⟨G, hG, hv⟩ _ c hc hlog
    obtain rfl := List.mem_singleton.mp hc
    have hcp := @of_decide_eq_true _ (Classical.propDecidable _) hv
    change cp.1 = (G toySetupKey).toBytes ∧ cp.2 = (G toyChildKey).toBytes at hcp
    have hr := hSetupLook hs hpre
    have hGr : G toySetupKey = p.1 := hG _ _ hr
    have hd : l.dlookup toyChildKey = some (G toyChildKey) := by
      have h1 := hlog toyChildKey (toyDigestOf cp.2) (by simp [callsOuter])
      rwa [hcp.2, toyDigestOf_toBytes] at h1
    exact toy_twoQuery_lookup hr hd ⟨hGr ▸ hcp.1, hcp.2⟩
  have hInnerAfter : RelativizedAfter setup (fun _ => toyInnerSystem) := by
    refine ⟨fun _ _ _ bn _ _ _ ⟨r, d, hr, hd, h1, h2⟩ c hc _ => ?_⟩
    cases hxs : bn.2.2.data.toList with
    | nil => simp [toyInnerSystem, hxs] at hc
    | cons _ _ =>
      simp only [toyInnerSystem, hxs, List.mem_singleton] at hc
      subst hc
      exact toy_twoQuery_lookup hr hd ⟨h1, h2⟩
  have hRel1 : OuterRelativizedAfter setup toyOuterSpec toyOuterHV toyInnerSystem chOuter callsOuter :=
    ⟨hOuterStays, hInnerAfter⟩
  have hRel4 : MultiHopRelativizedAfter setup toyOuterSpec toyOuterVerdict
      (fun (_ : Fin 3) => toyInnerVerifier) (fun _ => toyInnerSystem.Good)
      toyInnerSystem chOuter chMid callsOuter callsMid :=
    ⟨hOuterStays, fun _ _ i _ bn _ _ _ ⟨r, d, hr, hd, h1, h2⟩ c hc _ => by
        obtain rfl := List.mem_singleton.mp hc
        rcases i with ⟨iv, _⟩; cases iv <;> exact toy_twoQuery_lookup hr hd ⟨h1, h2⟩,
     hInnerAfter⟩
  have hNotStay : ¬ Outcome
      (toyInnerVerifier.verifyM ((default : Digest).toBytes, (default : Digest).toBytes, ByteArray.empty))
      [⟨toyChildKey, default⟩] true [⟨toyChildKey, default⟩] := fun h => by
    obtain ⟨_, _, hr, _, _, _⟩ := toy_twoQuery_elim h
    simp only [List.dlookup] at hr
    split at hr
    · rename_i heq; exact toySetupKey_ne_childKey heq.symm
    · cases hr
  have hAccEmpty : ∃ G : DomainSep.KeyedInput → Digest,
      (∀ x y, ([⟨toyChildKey, default⟩] : Log ByteAns).dlookup x = some y → G x = y) ∧
      toyOuterVerdict G ((default : Digest).toBytes, (default : Digest).toBytes) = true :=
    ⟨fun _ => default, fun x y hxy => (toy_singleton_lookup hxy).2.symm,
      @decide_eq_true _ (Classical.propDecidable _) ⟨rfl, rfl⟩⟩
  have hNotRel1 : ¬ OuterRelativized toyOuterSpec toyOuterHV toyInnerSystem chOuter callsOuter :=
    fun h => hNotStay (h.outerStays [⟨toyChildKey, default⟩] default
      ((default : Digest).toBytes, (default : Digest).toBytes) hAccEmpty trivial
      ((default : Digest).toBytes, (default : Digest).toBytes, ByteArray.empty)
      (by simp [chOuter]) (fun _ _ hx => by simpa [callsOuter, toyDigestOf_toBytes] using hx))
  have hNotRel4 : ¬ MultiHopRelativized toyOuterSpec toyOuterVerdict
      (fun (_ : Fin 3) => toyInnerVerifier) (fun _ => toyInnerSystem.Good)
      toyInnerSystem chOuter chMid callsOuter callsMid :=
    fun h => hNotStay (h.finalStays [⟨toyChildKey, default⟩] default
      ((default : Digest).toBytes, (default : Digest).toBytes) hAccEmpty trivial
      ((default : Digest).toBytes, (default : Digest).toBytes, ByteArray.empty)
      (by simp [chOuter]) (fun _ _ hx => by simpa [callsOuter, toyDigestOf_toBytes] using hx))
  have hInnerBad0 : ∀ (A : Type) (E : OracleComp ByteAns A),
      prob (fun _ l => BadLog toyInnerVerifier toyInnerSystem.Good l) E [] ≤ 0 := fun _ E =>
    (prob_eq_zero_of_outcome fun _ _ _ ⟨_, hst, hng⟩ => hng (toy_twoQuery_elim hst)).le
  have hOuterBad0 : ∀ (E : OracleComp ByteAns (((Digest × Digest) × Digest) × Bool)),
      prob (fun r l => toyOuterSpec.OuterAccepts r.1.1.2 (cpOf r.1) l ∧
        ¬ toyOuterSpec.OuterStmt r.1.1.2 (cpOf r.1)) E [] ≤ 0 := fun E =>
    (prob_eq_zero_of_outcome fun _ _ _ ⟨_, hnt⟩ => hnt trivial).le
  have hAccFalse : ∀ {Node : Type} (V : RomVerifier ByteAns Node)
      (root : (Digest × Digest) × Digest → Node),
      (∀ p, V.verifyM (root p) = toyOuterVerifyM (cpOf p)) →
      prob (fun r l => toyOuterSpec.OuterAccepts r.1.1.2 (cpOf r.1) l ∧ r.2 = false)
        (experiment V (afterSetup setup adv) root) [] = 0 :=
    toy_outer_acc_false_zero setup adv cpOf
  have hPruneFalse : ∀ {Node : Type} (ch : Log ByteAns → Node → List Node),
      pruneLeaves (fun _ => False) ch = ch := by
    intro _ ch; funext l n; simp [pruneLeaves]
  have hAcc1 : AcceptedSound R1 (fun _ => False) (fun _ => True)
      (fun n _ => match n with | .outer _ _ => True | .inner bn => bn.1.size = 32) :=
    ⟨fun _ _ _ _ h => False.elim h, fun _ n _ hG _ => by
      cases n with
      | outer _ _ => trivial
      | inner bn =>
        obtain ⟨r, _, _, _, h1, _⟩ := hG; dsimp only; rw [h1]; exact Encoding.digest_toBytes_size r⟩
  have hAcc4 : AcceptedSound R4 (fun _ => False) (fun _ => True)
      (fun n _ => match n with | .finalHop _ _ => True | .midHop _ _ => True | .inner bn => bn.1.size = 32) :=
    ⟨fun _ _ _ _ h => False.elim h, fun _ n _ hG _ => by
      cases n with
      | finalHop _ _ => trivial
      | midHop _ _ => trivial
      | inner bn =>
        obtain ⟨r, _, _, _, h1, _⟩ := hG; dsimp only; rw [h1]; exact Encoding.digest_toBytes_size r⟩
  have hB1 := outer_relativizedAfter_sound_logged_generic setup toyOuterSpec toyOuterHV hRel1 hAcc1
    (fun _ ch n₀ D l => ∃ p bn, p.length ≤ D ∧ nodeAt ch l n₀ p = some (.inner bn) ∧ bn.1.size ≠ 32)
    0 (fun l n₀ hall _ hwit _ ⟨p, bn, hp, hm, hne⟩ => hne (hwit l (.inner bn) (hall p _ hp hm) id))
    adv (fun p => p.1.2) cpOf (fun r l => toyOuterSpec.OuterAccepts r.1.1.2 (cpOf r.1) l)
    (hOuterBad0 E1) (hAccFalse _ _ fun _ => rfl) (hInnerBad0 _ E1)
  have hB4 := (multiHop_relativizedAfter_extract_of_bounds (m := 3) (setup := setup)
    (specFinal := toyOuterSpec) toyOuterHV (vMid := fun _ => toyInnerVerifier)
    (goodMid := fun _ => toyInnerSystem.Good) (RInner := toyInnerSystem)
    (chFinal := chOuter) (chMid := chMid) (callsFinal := callsOuter) (callsMid := callsMid)
    hRel4 hAcc4
    (fun _ ch n₀ D l => ∃ p bn, p.length ≤ D ∧ nodeAt ch l n₀ p = some (.inner bn) ∧ bn.1.size ≠ 32)
    4 (fun l n₀ hall _ hwit _ ⟨p, bn, hp, hm, hne⟩ => hne (hwit l (.inner bn) (hall p _ hp hm) id))
    Prod.snd adv cpOf (fun r l => toyOuterSpec.OuterAccepts r.1.1.2 (cpOf r.1) l)
    (hAccFalse _ _ fun _ => rfl) (hOuterBad0 E4) (fun _ => hInnerBad0 _ E4) (hInnerBad0 _ E4)).1
  dsimp only at hB1 hB4
  simp only [hPruneFalse] at hB1 hB4
  have hProb1 : prob (fun rl l' => toyOuterSpec.OuterAccepts rl.1.1.1.2 (cpOf rl.1.1) rl.2 ∧
        ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R1 rl.2 (.outer rl.1.1.1.2 (cpOf rl.1.1)) 1 G)
      (resolveTree R1 1 (fun r => .outer r.1.1.2 (cpOf r.1)) E1) [] = 1 := by
    refine prob_eq_one_of_outcome fun ⟨⟨⟨⟨r, ko⟩, d⟩, ok⟩, l⟩ l' hout => ?_
    obtain ⟨hr, ⟨_, hpost⟩⟩ := outcome_resolveWith hout
    obtain ⟨p, l₁, hA, hRest⟩ := outcome_bind.mp hr
    obtain ⟨p', l₀, hS, hA2⟩ := outcome_bind.mp hA
    obtain ⟨d', l₁', hAdv, hAp⟩ := outcome_bind.mp hA2
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hAp
    obtain ⟨b, l₂, hV, hVp⟩ := outcome_bind.mp hRest
    obtain ⟨hp1, rfl⟩ := outcome_pure.mp hVp
    dsimp only at hp1
    cases hp1
    have hlr : l.dlookup toySetupKey = some r := hSetupLook hS (hAdv.prefix.trans hV.prefix)
    have hld₁ : l₁.dlookup toyChildKey = some d := toy_query_dlookup hAdv
    have hld : l.dlookup toyChildKey = some d := dlookup_of_prefix hld₁ hV.prefix
    refine ⟨⟨l.toFun fun _ => default, fun _ _ hx => Log.toFun_of_dlookup _ hx,
        by simp [cpOf, Log.toFun_of_dlookup _ hlr], by simp [cpOf, Log.toFun_of_dlookup _ hld]⟩,
      l'.toFun fun _ => default, fun _ _ hx => Log.toFun_of_dlookup _ hx, ?_⟩
    intro path u hplen hu _ c hc x y hxy
    obtain rfl : path = [] := List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hplen)
    simp only [nodeAt, Option.some.injEq] at hu; subst hu
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
    simp only [R1, outerUnifiedRecSystem, callsOuter, cpOf, toyDigestOf_toBytes] at hxy
    obtain ⟨rfl, rfl⟩ := toy_singleton_lookup hxy
    exact Log.toFun_of_dlookup _ (dlookup_of_prefix hld hpost.prefix)
  have hMismatch : ∃ r r' : Digest, r ≠ r' ∧
      ¬ Outcome (toyInnerVerifier.verifyM (r'.toBytes, r.toBytes, ByteArray.empty))
          [⟨toySetupKey, r⟩, ⟨toyChildKey, r⟩] true [⟨toySetupKey, r⟩, ⟨toyChildKey, r⟩] := by
    refine ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, 0, 0, 0⟩,
      fun h => absurd (congrArg Digest.w0 h) (by decide), fun h => ?_⟩
    obtain ⟨r₀, _, hr₀, _, h1, _⟩ := toy_twoQuery_elim h
    simp only [List.dlookup_cons_eq, Option.some.injEq] at hr₀
    subst hr₀
    exact absurd (congrArg Digest.w0 (DomainSep.digest_toBytes_injective h1)) (by decide)
  exact ⟨hRel1, hNotRel1, hRel4, hNotRel4, hProb1, hB1.trans (by norm_num),
    hB4.trans (by norm_num), by norm_num, hMismatch⟩

/-- **EP1 wrong-key negative control:** all four standalone entry points reject any frame carrying
`encodeKey (keyWith keyO dO)` whose `Blake3.Pure.hash` differs from the pinned outer key digest. -/
theorem ep1_relativized_rejects_wrong_vk_all
    {bs claimBytes compactBytes : ByteArray} {keyO : Key} {dO : Digest}
    (hdec : decodeEp1Frame bs = some (encodeKey (keyWith keyO dO), claimBytes, compactBytes)) :
    (Blake3.Pure.hash (encodeKey (keyWith keyO dO)) ≠ pinnedCompactVkHash →
      verifyEp1ClaimCompactPinned bs = false) ∧
    (Blake3.Pure.hash (encodeKey (keyWith keyO dO)) ≠ pinnedBalancedVkHash →
      verifyEp1ClaimBalancedPinned bs = false) ∧
    (Blake3.Pure.hash (encodeKey (keyWith keyO dO)) ≠ pinnedTiling2CompactVkHash →
      verifyEp1ClaimTiling2CompactPinned bs = false) ∧
    (Blake3.Pure.hash (encodeKey (keyWith keyO dO)) ≠ pinnedTiling2BalancedVkHash →
      verifyEp1ClaimTiling2BalancedPinned bs = false) :=
  ⟨verifyEp1ClaimCompactPinned_rejects_unpinned_key hdec,
   verifyEp1ClaimBalancedPinned_rejects_unpinned_key hdec,
   verifyEp1ClaimTiling2CompactPinned_rejects_unpinned_key hdec,
   verifyEp1ClaimTiling2BalancedPinned_rejects_unpinned_key hdec⟩

/-- **EP1 wrong-claim negative control (1-hop):** both 1-hop verifiers reject any decoded frame
whose strict outer verifier rejects `ep1OuterClaims claimBytes`, and swapping to a distinct
`claimBytes₂` strictly changes `ep1OuterClaims` absent a concrete BLAKE3 collision. -/
theorem ep1_relativized_rejects_wrong_claim_1hop
    {bs vkBytes claimBytes₁ claimBytes₂ compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes₁, compactBytes)) :
    (outerAcceptsStrict false "compact" vkBytes (ep1OuterClaims claimBytes₁) compactBytes = false →
      verifyEp1ClaimCompactPinned bs = false) ∧
    (outerAcceptsStrict false "balanced" vkBytes (ep1OuterClaims claimBytes₁) compactBytes = false →
      verifyEp1ClaimBalancedPinned bs = false) ∧
    (claimBytes₁ ≠ claimBytes₂ →
      ¬ Blake3CollisionAt (ep1Statement claimBytes₁) (ep1Statement claimBytes₂) →
      ¬ B2m16First32CollisionAt claimBytes₁ claimBytes₂ →
      ep1OuterClaims claimBytes₁ ≠ ep1OuterClaims claimBytes₂) :=
  ⟨fun hf => by rw [verifyEp1ClaimCompactPinned_eq]; simp [verifyEp1ClaimCompactPinnedSpec, hdec, hf],
   fun hf => by rw [verifyEp1ClaimBalancedPinned_eq]; simp [verifyEp1ClaimBalancedPinnedSpec, hdec, hf],
   fun hne hns hnc => ep1OuterClaims_ne_of_ne_no_collision hne hns hnc⟩

/-- **EP1 wrong-claim negative control (4-hop):** both 4-hop verifiers reject any decoded frame
whose strict outer verifier rejects `ep1Tiling2OuterClaims claimBytes`, and equal
`ep1Tiling2OuterClaims` implies equal claim payloads or an explicit BLAKE3 collision along the
4-hop chain. -/
theorem ep1_relativized_rejects_wrong_claim_4hop
    {bs vkBytes claimBytes₁ claimBytes₂ compactBytes : ByteArray}
    (hdec : decodeEp1Frame bs = some (vkBytes, claimBytes₁, compactBytes)) :
    (outerAcceptsStrict false "compact-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes₁) compactBytes = false →
      verifyEp1ClaimTiling2CompactPinned bs = false) ∧
    (outerAcceptsStrict false "balanced-lb5" vkBytes
        (ep1Tiling2OuterClaims claimBytes₁) compactBytes = false →
      verifyEp1ClaimTiling2BalancedPinned bs = false) ∧
    (ep1Tiling2OuterClaims claimBytes₁ = ep1Tiling2OuterClaims claimBytes₂ →
      claimBytes₁ = claimBytes₂ ∨
      (∃ i : Fin 4,
        Blake3CollisionAt
          (compressWrapStatementDomain ++ ep1Tiling2VkDig i ++
            Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes₁ i))
          (compressWrapStatementDomain ++ ep1Tiling2VkDig i ++
            Cryptix.CertiFRI.P3.blake3 (ep1Tiling2HopClaims claimBytes₂ i)) ∨
        Blake3CollisionAt
          (ep1Tiling2HopClaims claimBytes₁ i)
          (ep1Tiling2HopClaims claimBytes₂ i)) ∨
      B2m16First32CollisionAt claimBytes₁ claimBytes₂) :=
  ⟨fun hf => by
      rw [verifyEp1ClaimTiling2CompactPinned_eq]
      simp [verifyEp1ClaimTiling2CompactPinnedSpec, hdec, hf],
   fun hf => by
      rw [verifyEp1ClaimTiling2BalancedPinned_eq]
      simp [verifyEp1ClaimTiling2BalancedPinnedSpec, hdec, hf],
   ep1Tiling2OuterClaims_eq_implies_eq_or_blake3_collision⟩

/-! ## Section 6: Zero-Rewinding Discharge of `OuterRelativizedAfter` & `MultiHopRelativizedAfter` via `CallsLogged` and `Narrow*G` -/

section NarrowShrinkRelativized

open CompressWrapPureG (ByteOracleFn verifyRootBytesG verifyMultiStarkProofPureG)
open CompressWrapPure (rowsBudgetOfPreset)
open WireBridge (ofBytes rootCanonicalScheduleOk)
open Cryptix.CertiFRI.P3.Wire (encodeKey_of_decodeKey)
open CallsLogBase (oracleTraceToLog verifyRootBytesGWithLog)
open Oracle.ObsFnGBridge (ObsFnV6 V6Entry)
open Oracle.CallsLogMulti (fixedCheckWithM_complete_of_batchCheck_outcome)
open Ix.Cert.MultiStark.KeyBounds (tensorKeyOk)
open Ix.Cert.Aggr.FixedCheckM (runQueries outcome_of_callsLogged_agrees
  fixedCheckM fixedCheckWithM pinnedBatchCheckWeakM pinnedBatchCheckWeakQueries
  outcome_twoKeySetup_roots familyDigest_encodeKey_keyWith
  twoKeyEntryRecSystemWeakM_complete_of_aggr_logged
  twoKeyVerifiersWeakM)
open Ix.Cert.Aggr.MultiStarkAggrPcd (familyGateWeak familyGateWeak_eq_true_iff)
open Ix.Cert.Aggr.RecursionPinned (twoKeySetup familyIdx)
open Ix.Cert.Aggr.RecursionPcdDepth (entryClaimOk aggrEntryGate aggrEntryGate_eq_true_iff)
open WireBridgeG.OuterHopWeak (verifyBytesPinnedWeakOf_of_outerRoot_multiG)
open Cryptix.CertiFRI.P3.Wire (decodeBatchPinned)
open Refine.EndToEnd.MultiHopRelExtract (midHopGate midHopGate_eq_true_iff)

/-- **Deterministic zero-rewinding `verifyM` completeness from `CallsLogged`:** if `T` is logged
in `l`, covers every oracle query made by `verifyM x` against an oracle `G` agreeing with `l`, and
`verifyM x` evaluates to `true` under `G`, then `Outcome (verifyM x) l true l` holds directly with
no rewinding and no `ChildKnowledgeAfter`. -/
theorem verifyM_of_callsLogged {α : Type}
    {verifyM : α → OracleComp ByteAns Bool} {x : α}
    {G : DomainSep.KeyedInput → Digest} {T l : Log ByteAns}
    (hlogged : CallsLogged T l)
    (hcov : ∀ q ∈ runQueries G (verifyM x), ∃ y : Digest, T.dlookup q = some y)
    (hG : ∀ q y, l.dlookup q = some y → G q = y)
    (hrun : (verifyM x).run G = true) :
    Outcome (verifyM x) l true l := by
  have hout := outcome_of_callsLogged_agrees hlogged hcov hG
  rwa [hrun] at hout

/-- **Zero-rewinding discharge of `OuterRelativizedAfter.outerStays`** via `CallsLogged` and
`outcome_of_callsLogged_agrees` (zero `ChildKnowledgeAfter`). -/
theorem outerStays_of_callsLogged {K AttO : Type}
    (setup : OracleComp ByteAns K)
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (R_inner : RecSystem ByteAns ByteNode)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (hstep : ∀ k l₀ l ko cp,
      Outcome setup [] k l₀ → l₀ <+: l →
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
      specO.OuterStmt ko cp →
      ∀ c ∈ outerChildren l ko cp,
        CallsLogged (outerCalls l ko cp c) l →
        ∃ G : DomainSep.KeyedInput → Digest,
          (∀ q y, l.dlookup q = some y → G q = y) ∧
          (∀ q ∈ runQueries G (R_inner.verifier.verifyM c),
            ∃ y, (outerCalls l ko cp c).dlookup q = some y) ∧
          (R_inner.verifier.verifyM c).run G = true) :
    ∀ k l₀ l ko cp,
      Outcome setup [] k l₀ → l₀ <+: l →
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
      specO.OuterStmt ko cp →
      ∀ c ∈ outerChildren l ko cp,
        CallsLogged (outerCalls l ko cp c) l →
        Outcome (R_inner.verifier.verifyM c) l true l := by
  intro k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
  obtain ⟨G, hG, hcov, hrun⟩ := hstep k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
  exact verifyM_of_callsLogged hlogged hcov hG hrun

/-- **Zero-rewinding `OuterRelativizedAfter` constructor** discharging `outerStays` directly via
`verifyM_of_callsLogged`. -/
theorem outerRelativizedAfter_of_callsLogged {K AttO : Type}
    (setup : OracleComp ByteAns K)
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (R_inner : RecSystem ByteAns ByteNode)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (hstep : ∀ k l₀ l ko cp,
      Outcome setup [] k l₀ → l₀ <+: l →
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
      specO.OuterStmt ko cp →
      ∀ c ∈ outerChildren l ko cp,
        CallsLogged (outerCalls l ko cp c) l →
        ∃ G : DomainSep.KeyedInput → Digest,
          (∀ q y, l.dlookup q = some y → G q = y) ∧
          (∀ q ∈ runQueries G (R_inner.verifier.verifyM c),
            ∃ y, (outerCalls l ko cp c).dlookup q = some y) ∧
          (R_inner.verifier.verifyM c).run G = true)
    (hInner : RelativizedAfter setup (fun _ => R_inner)) :
    OuterRelativizedAfter setup specO hvO R_inner outerChildren outerCalls :=
  ⟨outerStays_of_callsLogged setup specO hvO R_inner outerChildren outerCalls hstep, hInner⟩

/-- **Zero-rewinding discharge of `MultiHopRelativizedAfter.finalStays`** via
`verifyM_of_callsLogged`. -/
theorem finalStays_of_callsLogged {K : Type} {m : ℕ} {AttO : Type}
    (setup : OracleComp ByteAns K)
    (specFinal : ThreeStageOuterSpec Digest AttO)
    (VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (RInner : RecSystem ByteAns ByteNode)
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (hstep : ∀ k l₀ l ko cp,
      Outcome setup [] k l₀ → l₀ <+: l →
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        VFinal G (specFinal.attemptO ko cp) = true) →
      specFinal.OuterStmt ko cp →
      ∀ c ∈ chFinal l ko cp, CallsLogged (callsFinal l ko cp c) l →
        ∃ G : DomainSep.KeyedInput → Digest,
          (∀ q y, l.dlookup q = some y → G q = y) ∧
          (∀ q ∈ runQueries G (finalChildVerifyM m vMid RInner.verifier c),
            ∃ y, (callsFinal l ko cp c).dlookup q = some y) ∧
          (finalChildVerifyM m vMid RInner.verifier c).run G = true) :
    ∀ k l₀ l ko cp,
      Outcome setup [] k l₀ → l₀ <+: l →
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        VFinal G (specFinal.attemptO ko cp) = true) →
      specFinal.OuterStmt ko cp →
      ∀ c ∈ chFinal l ko cp, CallsLogged (callsFinal l ko cp c) l →
        Outcome (finalChildVerifyM m vMid RInner.verifier c) l true l := by
  intro k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
  obtain ⟨G, hG, hcov, hrun⟩ := hstep k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
  exact verifyM_of_callsLogged hlogged hcov hG hrun

/-- **Zero-rewinding discharge of `MultiHopRelativizedAfter.midStays`** via
`verifyM_of_callsLogged`. -/
theorem midStays_of_callsLogged {K : Type} {m : ℕ}
    (setup : OracleComp ByteAns K)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (goodMid : Fin m → Log ByteAns → ByteNode → Prop)
    (RInner : RecSystem ByteAns ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hstep : ∀ k l₀ (i : Fin m) l bn,
      Outcome setup [] k l₀ → l₀ <+: l →
      Accepts (vMid i) l bn → goodMid i l bn →
      ∀ c ∈ chMid i l bn, CallsLogged (callsMid i l bn c) l →
        ∃ G : DomainSep.KeyedInput → Digest,
          (∀ q y, l.dlookup q = some y → G q = y) ∧
          (∀ q ∈ runQueries G (midChildVerifyM vMid RInner.verifier i c),
            ∃ y, (callsMid i l bn c).dlookup q = some y) ∧
          (midChildVerifyM vMid RInner.verifier i c).run G = true) :
    ∀ k l₀ (i : Fin m) l bn,
      Outcome setup [] k l₀ → l₀ <+: l →
      Accepts (vMid i) l bn → goodMid i l bn →
      ∀ c ∈ chMid i l bn, CallsLogged (callsMid i l bn c) l →
        Outcome (midChildVerifyM vMid RInner.verifier i c) l true l := by
  intro k l₀ i l bn hsetup hpre hAcc hGood c hc hlogged
  obtain ⟨G, hG, hcov, hrun⟩ := hstep k l₀ i l bn hsetup hpre hAcc hGood c hc hlogged
  exact verifyM_of_callsLogged hlogged hcov hG hrun

/-- **Zero-rewinding `MultiHopRelativizedAfter` constructor** discharging both `finalStays` and
`midStays` via `verifyM_of_callsLogged`. -/
theorem multiHopRelativizedAfter_of_callsLogged {K : Type} {m : ℕ} {AttO : Type}
    (setup : OracleComp ByteAns K)
    (specFinal : ThreeStageOuterSpec Digest AttO)
    (VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (goodMid : Fin m → Log ByteAns → ByteNode → Prop)
    (RInner : RecSystem ByteAns ByteNode)
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hFinal : ∀ k l₀ l ko cp,
      Outcome setup [] k l₀ → l₀ <+: l →
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        VFinal G (specFinal.attemptO ko cp) = true) →
      specFinal.OuterStmt ko cp →
      ∀ c ∈ chFinal l ko cp, CallsLogged (callsFinal l ko cp c) l →
        ∃ G : DomainSep.KeyedInput → Digest,
          (∀ q y, l.dlookup q = some y → G q = y) ∧
          (∀ q ∈ runQueries G (finalChildVerifyM m vMid RInner.verifier c),
            ∃ y, (callsFinal l ko cp c).dlookup q = some y) ∧
          (finalChildVerifyM m vMid RInner.verifier c).run G = true)
    (hMid : ∀ k l₀ (i : Fin m) l bn,
      Outcome setup [] k l₀ → l₀ <+: l →
      Accepts (vMid i) l bn → goodMid i l bn →
      ∀ c ∈ chMid i l bn, CallsLogged (callsMid i l bn c) l →
        ∃ G : DomainSep.KeyedInput → Digest,
          (∀ q y, l.dlookup q = some y → G q = y) ∧
          (∀ q ∈ runQueries G (midChildVerifyM vMid RInner.verifier i c),
            ∃ y, (callsMid i l bn c).dlookup q = some y) ∧
          (midChildVerifyM vMid RInner.verifier i c).run G = true)
    (hInner : RelativizedAfter setup (fun _ => RInner)) :
    MultiHopRelativizedAfter setup specFinal VFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid :=
  ⟨finalStays_of_callsLogged setup specFinal VFinal vMid RInner chFinal callsFinal hFinal,
   midStays_of_callsLogged setup vMid goodMid RInner chMid callsMid hMid,
   hInner⟩

/-- **Zero-rewinding `twoKeyEntryRecSystemWeakM` completeness (aggregation child)** directly
discharging `OuterRelativizedAfter.outerStays` via
`FixedCheckM.twoKeyEntryRecSystemWeakM_complete_of_aggr_logged`. -/
theorem outerStays_twoKeyEntryRecSystemWeakM_of_aggr_logged {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {PA PV : Profile} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {chInner : Log ByteAns → ByteNode → List ByteNode}
    {callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hsysA : ∀ e, (keyWith kA e).toPinnedSystem = some (sysA.withFixedCommit e))
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (hcert : ∀ k l₀ l ko cp,
      Outcome (twoKeySetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
      specO.OuterStmt ko cp →
      ∀ c ∈ outerChildren l ko cp, CallsLogged (outerCalls l ko cp c) l →
        ∃ G : DomainSep.KeyedInput → Digest,
          c.1 = encodeKey (keyWith kA k.1) ∧
          (∀ x y, l.dlookup x = some y → G x = y) ∧
          (∀ x ∈ pinnedBatchCheckWeakQueries PA (keyWith kA k.1) (sysA.withFixedCommit k.1) G
              (pinnedBatchOf c.2.2), ∃ y, (outerCalls l ko cp c).dlookup x = some y) ∧
          PA.verifyBytesPinnedWeakOf G c.1 c.2.1 (proofMessagesBytes c.2.2) c.2.2 = true ∧
          Ix.Cert.MultiStark.Pinned.batchPolicyOk kA (proofMessagesBytes c.2.2) c.2.2 = true ∧
          Ix.Cert.Aggr.RecursionPcdDepth.entryClaimOk idxA c = true) :
    ∀ k l₀ l ko cp,
      Outcome (twoKeySetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
      specO.OuterStmt ko cp →
      ∀ c ∈ outerChildren l ko cp, CallsLogged (outerCalls l ko cp c) l →
        Outcome ((twoKeyEntryRecSystemWeakM PA PV kA kV proofMessagesBytes
          sysA sysV TA TV idxA chInner callsInner).verifier.verifyM c) l true l := by
  intro k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
  obtain ⟨G, hvk, hG, hcov, hacc, hpol, hentry⟩ :=
    hcert k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
  exact twoKeyEntryRecSystemWeakM_complete_of_aggr_logged hdecA hsysA hsetup hpre hvk hG
    hlogged hcov hacc hpol hentry

/-- **Concrete `OuterRelativizedAfter` discharge from `NarrowCW` (`CompressWrap::verify_root`)**:
composes `RefineG.NarrowCW.verify_root_compressWrap_narrow_strict64G` with
`Oracle.CallsLogMulti.pinnedBatchCheckWeakM_complete_of_outerRoot_multiG` and
`FixedCheckM.fixedCheckWithM_complete_of_batchCheck_outcome` for a `twoKeyEntryRecSystemWeakM`
aggregation child with zero rewinding and zero `ChildKnowledgeAfter`. -/
theorem outerRelativizedAfter_of_narrow_compressWrap {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {PA PV : Profile} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {chInner : Log ByteAns → ByteNode → List ByteNode}
    {callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hsysA : ∀ e, (keyWith kA e).toPinnedSystem = some (sysA.withFixedCommit e))
    (hstmtA : PA.statementChecks = false)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (hnarrow : ∀ k l₀ l ko cp,
      Outcome (twoKeySetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
      specO.OuterStmt ko cp →
      ∀ c ∈ outerChildren l ko cp, CallsLogged (outerCalls l ko cp c) l →
        ∃ (G : ByteOracleFn) (reserved stmtDig : Ix.Cert.IxVMBridge.Digest8)
          (val : SourceValue Fp)
          (hp : Heap Fp)
          (cs : List (Call Fp)) (tr : List V6Entry),
          ObsFnV6 Refine.Outer.NarrowCW.W G MultiStark.StarkShrinkNarrow.compressWrapEntry
            [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
            [] val hp cs tr ∧
          FieldArgsBoundedOn (· ∈ retainedNamesRec) cs (2 ^ 39) ∧
          RefineG.Transcript.SampleBoundG G 64 cs ∧
          CallsLogged (oracleTraceToLog tr) (outerCalls l ko cp c) ∧
          (∀ kb cb pb : ByteArray,
            c.1 = kb ∧ c.2.1 = cb ∧ c.2.2 = pb →
            c.1 = encodeKey (keyWith kA k.1) ∧
            KeyChecks.pinnedGateOk PA (sysA.withFixedCommit k.1) = true ∧
            (sysA.withFixedCommit k.1).admissible = true ∧
            Admissible.mainWidthOk (sysA.withFixedCommit k.1) = true ∧
            tensorKeyOk (sysA.withFixedCommit k.1) 3 = true ∧
            kb.size < 2 ^ 40 ∧ pb.size < 2 ^ 40 ∧
            rowsBudgetOfPreset (keyWith kA k.1).params.logBlowup (keyWith kA k.1).params.numQueries ≤
              PA.bounds.rows ∧
            Pinned.lookupRowsBudget (sysA.withFixedCommit k.1)
              (Pinned.aiurSizeBounds (keyWith kA k.1)) ≤ PA.bounds.lookupRows ∧
            (∀ a, decodeBatchPinned pb = some a →
              Admissible.preambleCoveredOk PA.bounds a.batch.preamble = true) ∧
            rootCanonicalScheduleOk kb pb = true ∧
            Ix.Cert.MultiStark.Pinned.batchPolicyOk kA (proofMessagesBytes pb) pb = true ∧
            entryClaimOk idxA c = true) ∧
          (∀ kb cb : ByteArray,
            kb.size ≤ 8 * Refine.callBound + 7 → cb.size ≤ 8 * Refine.callBound + 7 →
            c.1 = kb ∧ c.2.1 = cb ∧ cb.size < 2 ^ 35 ∧
            (∀ pb : ByteArray,
              verifyRootBytesG G
                (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
                (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
                (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
                (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
                (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 →
              c.2.2 = pb)))
    (hInner : RelativizedAfter (twoKeySetup sysA TA sysV TV)
      (fun _ => twoKeyEntryRecSystemWeakM PA PV kA kV proofMessagesBytes
        sysA sysV TA TV idxA chInner callsInner)) :
    OuterRelativizedAfter (twoKeySetup sysA TA sysV TV) specO hvO
      (twoKeyEntryRecSystemWeakM PA PV kA kV proofMessagesBytes
        sysA sysV TA TV idxA chInner callsInner)
      outerChildren outerCalls := by
  refine ⟨fun k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged => ?_, hInner⟩
  obtain ⟨G, reserved, stmtDig, val, hp, cs, tr, ob, hb, h64, htrLog, hmeta, hbind⟩ :=
    hnarrow k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
  obtain ⟨-, kb, cb, -, -, hkbLe, hcbLe, -, -, -, -, -, -, hacc⟩ :=
    RefineG.NarrowCW.verify_root_compressWrap_narrow_strict64G ob hb h64
  obtain ⟨hc1, hc2, hcb35, hpbEq⟩ := hbind kb cb hkbLe hcbLe
  obtain ⟨pb, hroot, hrootLog⟩ := hacc hcb35
  have hc3 : c.2.2 = pb := hpbEq pb hroot
  obtain ⟨hvk, hgate, hadm, hmw, htb, hkb40, hpb40, hBr, hBl, hpreC, hcan, hpol, hentry⟩ :=
    hmeta kb cb pb ⟨hc1, hc2, hc3⟩
  have hlogRoot : CallsLogged
      (oracleTraceToLog (verifyRootBytesGWithLog G
        (reserved 0).val (reserved 1).val (reserved 2).val (reserved 3).val
        (reserved 4).val (reserved 5).val (reserved 6).val (reserved 7).val
        (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
        (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l :=
    fun q y hq => hlogged q y (htrLog q y (hrootLog q y hq))
  have hbatch := Oracle.CallsLogMulti.pinnedBatchCheckWeakM_complete_of_outerRoot_multiG G
    hroot (hc1 ▸ hvk ▸ hdecA k.1) (hsysA k.1) hgate hstmtA hadm hmw htb hkb40 hpb40
    hBr hBl hpreC hcan hlogRoot
  have hfd : familyDigest kA c.1 = k.1 := by
    rw [hvk, familyDigest_encodeKey_keyWith hdecA k.1]
  have hfc := fixedCheckWithM_complete_of_batchCheck_outcome (qlog := fun _ => 0)
    (att := familyAttempt kA c)
    (outcome_twoKeySetup_roots hsetup).1 hpre hfd (by simpa [familyAttempt, hc3] using hbatch)
  have hidx : familyIdx kA kV c = some true := by
    unfold familyIdx
    have hex : ∃ d, c.1 = encodeKey (keyWith kA d) := ⟨k.1, hvk⟩
    simp only [hex, ↓reduceIte]
  have hgateW : familyGateWeak PA kA proofMessagesBytes c = true :=
    familyGateWeak_eq_true_iff.mpr
      ⟨⟨k.1, hvk⟩, ⟨G, by
        rw [hc1, hc2, hc3]
        exact verifyBytesPinnedWeakOf_of_outerRoot_multiG G hroot
          (hc1 ▸ hvk ▸ hdecA k.1) (hsysA k.1) hgate hstmtA hadm hmw htb hkb40 hpb40
          hBr hBl hpreC hcan⟩, hc3 ▸ hpol⟩
  have hdisp := RomVerifier.dispatch_verifyM
    (V := twoKeyVerifiersWeakM PA PV kA kV proofMessagesBytes
      sysA sysV TA TV) (Y := ByteAns) hidx
  have hg : aggrEntryGate kA kV idxA c = true :=
    aggrEntryGate_eq_true_iff.mpr fun _ => hentry
  exact outcome_bind.mpr
    ⟨true, l, by
      change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
        (twoKeyVerifiersWeakM PA PV kA kV proofMessagesBytes
          sysA sysV TA TV)).verifyM c) l true l
      rw [hdisp]
      exact outcome_bind.mpr ⟨true, l, hfc, by simp [hgateW]⟩,
     by simp [hg]⟩

/-- **Concrete `OuterRelativizedAfter` discharge from `NarrowFixedHop` (`FixedHop::verify_root`)**:
composes `RefineG.NarrowFixedHop.verify_root_fixedHop_narrow_strict64G` with
`Oracle.CallsLogMulti.pinnedBatchCheckWeakM_complete_of_outerRoot_multiG` with zero rewinding
and zero `ChildKnowledgeAfter`. -/
theorem outerRelativizedAfter_of_narrow_fixedHop_root {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {PA PV : Profile} {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {chInner : Log ByteAns → ByteNode → List ByteNode}
    {callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hsysA : ∀ e, (keyWith kA e).toPinnedSystem = some (sysA.withFixedCommit e))
    (hstmtA : PA.statementChecks = false)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (hnarrow : ∀ k l₀ l ko cp,
      Outcome (twoKeySetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
      specO.OuterStmt ko cp →
      ∀ c ∈ outerChildren l ko cp, CallsLogged (outerCalls l ko cp c) l →
        ∃ (G : ByteOracleFn) (predKey : ByteArray) (reserved stmtDig : Ix.Cert.IxVMBridge.Digest8)
          (val : SourceValue Fp)
          (hp : Heap Fp)
          (cs : List (Call Fp)) (tr : List V6Entry),
          predKey.size < 2 ^ 40 ∧
          ObsFnV6 (Refine.Outer.NarrowFixedHop.W predKey) G
            MultiStark.StarkShrinkNarrow.FixedHopKey.rootEntry
            [IxVM.Refinement.digest8Value reserved, IxVM.Refinement.digest8Value stmtDig]
            [] val hp cs tr ∧
          Refine.FieldArgsBounded cs Refine.callBound ∧
          RefineG.Transcript.SampleBoundG G 64 cs ∧
          CallsLogged (oracleTraceToLog tr) (outerCalls l ko cp c) ∧
          (∀ cb pb : ByteArray,
            c.1 = predKey ∧ c.2.1 = cb ∧ c.2.2 = pb →
            c.1 = encodeKey (keyWith kA k.1) ∧
            KeyChecks.pinnedGateOk PA (sysA.withFixedCommit k.1) = true ∧
            (sysA.withFixedCommit k.1).admissible = true ∧
            Admissible.mainWidthOk (sysA.withFixedCommit k.1) = true ∧
            tensorKeyOk (sysA.withFixedCommit k.1) 3 = true ∧
            pb.size < 2 ^ 40 ∧
            rowsBudgetOfPreset (keyWith kA k.1).params.logBlowup (keyWith kA k.1).params.numQueries ≤
              PA.bounds.rows ∧
            Pinned.lookupRowsBudget (sysA.withFixedCommit k.1)
              (Pinned.aiurSizeBounds (keyWith kA k.1)) ≤ PA.bounds.lookupRows ∧
            (∀ a, decodeBatchPinned pb = some a →
              Admissible.preambleCoveredOk PA.bounds a.batch.preamble = true) ∧
            rootCanonicalScheduleOk predKey pb = true ∧
            Ix.Cert.MultiStark.Pinned.batchPolicyOk kA (proofMessagesBytes pb) pb = true ∧
            entryClaimOk idxA c = true) ∧
          (∀ cb : ByteArray, cb.size ≤ 8 * Refine.callBound + 7 →
            c.1 = predKey ∧ c.2.1 = cb ∧ cb.size < 2 ^ 35 ∧
            (∀ pb : ByteArray,
              verifyRootBytesG G 0 0 0 0 0 0 0 0
                (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
                (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
                (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 →
              c.2.2 = pb)))
    (hInner : RelativizedAfter (twoKeySetup sysA TA sysV TV)
      (fun _ => twoKeyEntryRecSystemWeakM PA PV kA kV proofMessagesBytes
        sysA sysV TA TV idxA chInner callsInner)) :
    OuterRelativizedAfter (twoKeySetup sysA TA sysV TV) specO hvO
      (twoKeyEntryRecSystemWeakM PA PV kA kV proofMessagesBytes
        sysA sysV TA TV idxA chInner callsInner)
      outerChildren outerCalls := by
  refine ⟨fun k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged => ?_, hInner⟩
  obtain ⟨G, predKey, reserved, stmtDig, val, hp, cs, tr, hpk40, ob, hb, h64, htrLog, hmeta, hbind⟩ :=
    hnarrow k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
  have hpk64 : predKey.size < 2 ^ 64 := lt_trans hpk40 (by decide)
  obtain ⟨-, cb, -, hcbLe, -, -, hacc⟩ :=
    RefineG.NarrowFixedHop.verify_root_fixedHop_narrow_strict64G hpk64 ob hb h64
  obtain ⟨hc1, hc2, hcb35, hpbEq⟩ := hbind cb hcbLe
  obtain ⟨pb, hroot, hrootLog⟩ := hacc hcb35
  have hc3 : c.2.2 = pb := hpbEq pb hroot
  obtain ⟨hvk, hgate, hadm, hmw, htb, hpb40, hBr, hBl, hpreC, hcan, hpol, hentry⟩ :=
    hmeta cb pb ⟨hc1, hc2, hc3⟩
  have hlogRoot : CallsLogged
      (oracleTraceToLog (verifyRootBytesGWithLog G 0 0 0 0 0 0 0 0
        (stmtDig 0).val (stmtDig 1).val (stmtDig 2).val (stmtDig 3).val
        (stmtDig 4).val (stmtDig 5).val (stmtDig 6).val (stmtDig 7).val
        (ofBytes predKey.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l :=
    fun q y hq => hlogged q y (htrLog q y (hrootLog q y hq))
  have hbatch := Oracle.CallsLogMulti.pinnedBatchCheckWeakM_complete_of_outerRoot_multiG G
    hroot (hc1 ▸ hvk ▸ hdecA k.1) (hsysA k.1) hgate hstmtA hadm hmw htb hpk40 hpb40
    hBr hBl hpreC hcan hlogRoot
  have hfd : familyDigest kA c.1 = k.1 := by
    rw [hvk, familyDigest_encodeKey_keyWith hdecA k.1]
  have hfc := fixedCheckWithM_complete_of_batchCheck_outcome (qlog := fun _ => 0)
    (att := familyAttempt kA c)
    (outcome_twoKeySetup_roots hsetup).1 hpre hfd (by simpa [familyAttempt, hc3] using hbatch)
  have hidx : familyIdx kA kV c = some true := by
    unfold familyIdx
    have hex : ∃ d, c.1 = encodeKey (keyWith kA d) := ⟨k.1, hvk⟩
    simp only [hex, ↓reduceIte]
  have hgateW : familyGateWeak PA kA proofMessagesBytes c = true :=
    familyGateWeak_eq_true_iff.mpr
      ⟨⟨k.1, hvk⟩, ⟨G, by
        rw [hc1, hc2, hc3]
        exact verifyBytesPinnedWeakOf_of_outerRoot_multiG G hroot
          (hc1 ▸ hvk ▸ hdecA k.1) (hsysA k.1) hgate hstmtA hadm hmw htb hpk40 hpb40
          hBr hBl hpreC hcan⟩, hc3 ▸ hpol⟩
  have hdisp := RomVerifier.dispatch_verifyM
    (V := twoKeyVerifiersWeakM PA PV kA kV proofMessagesBytes
      sysA sysV TA TV) (Y := ByteAns) hidx
  have hg : aggrEntryGate kA kV idxA c = true :=
    aggrEntryGate_eq_true_iff.mpr fun _ => hentry
  exact outcome_bind.mpr
    ⟨true, l, by
      change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
        (twoKeyVerifiersWeakM PA PV kA kV proofMessagesBytes
          sysA sysV TA TV)).verifyM c) l true l
      rw [hdisp]
      exact outcome_bind.mpr ⟨true, l, hfc, by simp [hgateW]⟩,
     by simp [hg]⟩

/-- **Concrete `MultiHopRelativizedAfter` discharge for `midHopNodeVerifier` chains** via
`Oracle.CallsLogMulti.fixedCheckM_complete_of_outerRoot_multiG` (on `midHopNodeVerifier`
transitions) and `verifyM_of_callsLogged` (at the `m = 0` / `i = 0` inner boundary), with zero
rewinding and zero `ChildKnowledgeAfter`. -/
theorem multiHopRelativizedAfter_of_narrow_midHops {K : Type} {m : ℕ} {AttO : Type}
    (setup : OracleComp ByteAns K)
    (specFinal : ThreeStageOuterSpec Digest AttO)
    (VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool)
    (mid : Fin m → MidHopPinnedSpec)
    (hvMid : ∀ i : Fin m, ComputesByteVerifier
      (fixedCheckOf (mid i).P (mid i).key (mid i).sys (mid i).T)
      (mid i).verifyQueries
      (fun att => fixedCheckM (mid i).P (mid i).key (mid i).sys (mid i).T att))
    (RInner : RecSystem ByteAns ByteNode)
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hFinalInner : m = 0 → ∀ k l₀ l ko cp,
      Outcome setup [] k l₀ → l₀ <+: l →
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        VFinal G (specFinal.attemptO ko cp) = true) →
      specFinal.OuterStmt ko cp →
      ∀ c ∈ chFinal l ko cp, CallsLogged (callsFinal l ko cp c) l →
        ∃ G : DomainSep.KeyedInput → Digest,
          (∀ q y, l.dlookup q = some y → G q = y) ∧
          (∀ q ∈ runQueries G (RInner.verifier.verifyM c),
            ∃ y, (callsFinal l ko cp c).dlookup q = some y) ∧
          (RInner.verifier.verifyM c).run G = true)
    (hFinalMid : ∀ (m' : ℕ) (hm : m = m' + 1) k l₀ l ko cp,
      Outcome setup [] k l₀ → l₀ <+: l →
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        VFinal G (specFinal.attemptO ko cp) = true) →
      specFinal.OuterStmt ko cp →
      ∀ c ∈ chFinal l ko cp, CallsLogged (callsFinal l ko cp c) l →
        let idx : Fin m := hm ▸ Fin.last m'
        ∃ (G : ByteOracleFn) (d : Digest) (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
          (kb cb pb : ByteArray),
          Outcome (keygenRoot (mid idx).sys (mid idx).T) l₀ d l₀ ∧
          c.1 = kb ∧ c.2.1 = cb ∧ c.2.2 = pb ∧
          familyDigest (mid idx).key c.1 = d ∧
          decodeKey kb = some (keyWith (mid idx).key d) ∧
          (keyWith (mid idx).key d).toPinnedSystem = some ((mid idx).sys.withFixedCommit d) ∧
          KeyChecks.pinnedGateOk (mid idx).P ((mid idx).sys.withFixedCommit d) = true ∧
          (mid idx).P.statementChecks = false ∧
          ((mid idx).sys.withFixedCommit d).admissible = true ∧
          Admissible.mainWidthOk ((mid idx).sys.withFixedCommit d) = true ∧
          tensorKeyOk ((mid idx).sys.withFixedCommit d) 3 = true ∧
          kb.size < 2 ^ 40 ∧ pb.size < 2 ^ 40 ∧
          rowsBudgetOfPreset (keyWith (mid idx).key d).params.logBlowup
            (keyWith (mid idx).key d).params.numQueries ≤ (mid idx).P.bounds.rows ∧
          Pinned.lookupRowsBudget ((mid idx).sys.withFixedCommit d)
            (Pinned.aiurSizeBounds (keyWith (mid idx).key d)) ≤ (mid idx).P.bounds.lookupRows ∧
          (∀ a, decodeBatchPinned pb = some a →
            Admissible.preambleCoveredOk (mid idx).P.bounds a.batch.preamble = true) ∧
          (∀ (a : PinnedBatch) (ii : Nat) (P' : Wire.ShardProof),
            decodeBatchPinned pb = some a → a.batch.proofs[ii]? = some P' →
            ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
              P'.logDegrees.getD pos 0 +
                Nat.log2 (((mid idx).sys.withFixedCommit d).circuits.getD ci default).quotientDegree ≤
                32 - (keyWith (mid idx).key d).params.logBlowup) ∧
          verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          rootCanonicalScheduleOk kb pb = true ∧
          CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G
            r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l)
    (hMidInner : ∀ k l₀ (i : Fin m) l bn,
      i.val = 0 →
      Outcome setup [] k l₀ → l₀ <+: l →
      Accepts (midHopNodeVerifier (mid i).P (mid i).key proofMessagesBytes (hvMid i)) l bn →
      midHopGood (mid i).P (mid i).key (mid i).sys (mid i).T (mid i).pre.theta l bn →
      ∀ c ∈ chMid i l bn, CallsLogged (callsMid i l bn c) l →
        ∃ G : DomainSep.KeyedInput → Digest,
          (∀ q y, l.dlookup q = some y → G q = y) ∧
          (∀ q ∈ runQueries G (RInner.verifier.verifyM c),
            ∃ y, (callsMid i l bn c).dlookup q = some y) ∧
          (RInner.verifier.verifyM c).run G = true)
    (hMidStep : ∀ k l₀ (i : Fin m) (j : ℕ) (hj : j + 1 = i.val) l bn,
      Outcome setup [] k l₀ → l₀ <+: l →
      Accepts (midHopNodeVerifier (mid i).P (mid i).key proofMessagesBytes (hvMid i)) l bn →
      midHopGood (mid i).P (mid i).key (mid i).sys (mid i).T (mid i).pre.theta l bn →
      ∀ c ∈ chMid i l bn, CallsLogged (callsMid i l bn c) l →
        let idx : Fin m := ⟨j, by omega⟩
        ∃ (G : ByteOracleFn) (d : Digest) (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
          (kb cb pb : ByteArray),
          Outcome (keygenRoot (mid idx).sys (mid idx).T) l₀ d l₀ ∧
          c.1 = kb ∧ c.2.1 = cb ∧ c.2.2 = pb ∧
          familyDigest (mid idx).key c.1 = d ∧
          decodeKey kb = some (keyWith (mid idx).key d) ∧
          (keyWith (mid idx).key d).toPinnedSystem = some ((mid idx).sys.withFixedCommit d) ∧
          KeyChecks.pinnedGateOk (mid idx).P ((mid idx).sys.withFixedCommit d) = true ∧
          (mid idx).P.statementChecks = false ∧
          ((mid idx).sys.withFixedCommit d).admissible = true ∧
          Admissible.mainWidthOk ((mid idx).sys.withFixedCommit d) = true ∧
          tensorKeyOk ((mid idx).sys.withFixedCommit d) 3 = true ∧
          kb.size < 2 ^ 40 ∧ pb.size < 2 ^ 40 ∧
          rowsBudgetOfPreset (keyWith (mid idx).key d).params.logBlowup
            (keyWith (mid idx).key d).params.numQueries ≤ (mid idx).P.bounds.rows ∧
          Pinned.lookupRowsBudget ((mid idx).sys.withFixedCommit d)
            (Pinned.aiurSizeBounds (keyWith (mid idx).key d)) ≤ (mid idx).P.bounds.lookupRows ∧
          (∀ a, decodeBatchPinned pb = some a →
            Admissible.preambleCoveredOk (mid idx).P.bounds a.batch.preamble = true) ∧
          (∀ (a : PinnedBatch) (ii : Nat) (P' : Wire.ShardProof),
            decodeBatchPinned pb = some a → a.batch.proofs[ii]? = some P' →
            ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
              P'.logDegrees.getD pos 0 +
                Nat.log2 (((mid idx).sys.withFixedCommit d).circuits.getD ci default).quotientDegree ≤
                32 - (keyWith (mid idx).key d).params.logBlowup) ∧
          verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1 ∧
          rootCanonicalScheduleOk kb pb = true ∧
          CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G
            r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l)
    (hInner : RelativizedAfter setup (fun _ => RInner)) :
    MultiHopRelativizedAfter setup specFinal VFinal
      (fun i => midHopNodeVerifier (mid i).P (mid i).key proofMessagesBytes (hvMid i))
      (fun i => midHopGood (mid i).P (mid i).key (mid i).sys (mid i).T (mid i).pre.theta)
      RInner chFinal chMid callsFinal callsMid := by
  cases m with
  | zero =>
    refine ⟨?_, fun _ _ i => i.elim0, hInner⟩
    intro k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
    obtain ⟨G, hG, hcov, hrun⟩ := hFinalInner rfl k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
    exact verifyM_of_callsLogged hlogged hcov hG hrun
  | succ m' =>
    refine ⟨?_, ?_, hInner⟩
    · intro k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
      obtain ⟨G, d, r0, r1, r2, r3, r4, r5, r6, r7, s0, s1, s2, s3, s4, s5, s6, s7,
        kb, cb, pb, hroot0, hc1, hc2, hc3, hfd, hk, hS, hgate, hstmt, hadm, hmw, htb,
        hkb40, hpb40, hBr, hBl, hpreC, hqdom, hacc, hcan, hlog⟩ :=
        hFinalMid m' rfl k l₀ l ko cp hsetup hpre hAcc hStmt c hc hlogged
      have hfc := Oracle.CallsLogMulti.fixedCheckM_complete_of_outerRoot_multiG
        (att := familyAttempt (mid (Fin.last m')).key c) G
        hroot0 hpre hfd (by simp [familyAttempt, hc3]) hk hS hgate hstmt hadm hmw htb hkb40 hpb40
        hBr hBl hpreC hqdom hacc hcan hlog
      have hgateM : midHopGate (mid (Fin.last m')).P (mid (Fin.last m')).key proofMessagesBytes c = true :=
        midHopGate_eq_true_iff.mpr ⟨⟨d, by rw [hc1, ← encodeKey_of_decodeKey hk]⟩, ⟨G, by
          rw [hc1, hc2, hc3]
          exact WireBridgeG.OuterHopWeak.verifyBytesPinnedOf_of_outerRoot_multiG G hacc hk hS
            hgate hstmt hadm hmw htb hkb40 hpb40 hBr hBl hpreC hqdom hcan⟩⟩
      exact outcome_bind.mpr ⟨true, l, hfc, by simp [hgateM]⟩
    · intro k l₀ i l bn hsetup hpre hAcc hGood c hc hlogged
      rcases i with ⟨iv, ilt⟩
      cases iv with
      | zero =>
        obtain ⟨G, hG, hcov, hrun⟩ :=
          hMidInner k l₀ ⟨0, ilt⟩ l bn rfl hsetup hpre hAcc hGood c hc hlogged
        exact verifyM_of_callsLogged hlogged hcov hG hrun
      | succ j =>
        obtain ⟨G, d, r0, r1, r2, r3, r4, r5, r6, r7, s0, s1, s2, s3, s4, s5, s6, s7,
          kb, cb, pb, hroot0, hc1, hc2, hc3, hfd, hk, hS, hgate, hstmt, hadm, hmw, htb,
          hkb40, hpb40, hBr, hBl, hpreC, hqdom, hacc, hcan, hlog⟩ :=
          hMidStep k l₀ ⟨j + 1, ilt⟩ j rfl l bn hsetup hpre hAcc hGood c hc hlogged
        have hfc := Oracle.CallsLogMulti.fixedCheckM_complete_of_outerRoot_multiG
          (att := familyAttempt (mid ⟨j, by omega⟩).key c) G
          hroot0 hpre hfd (by simp [familyAttempt, hc3]) hk hS hgate hstmt hadm hmw htb hkb40 hpb40
          hBr hBl hpreC hqdom hacc hcan hlog
        have hgateM : midHopGate (mid ⟨j, by omega⟩).P (mid ⟨j, by omega⟩).key proofMessagesBytes c = true :=
          midHopGate_eq_true_iff.mpr ⟨⟨d, by rw [hc1, ← encodeKey_of_decodeKey hk]⟩, ⟨G, by
            rw [hc1, hc2, hc3]
            exact WireBridgeG.OuterHopWeak.verifyBytesPinnedOf_of_outerRoot_multiG G hacc hk hS
              hgate hstmt hadm hmw htb hkb40 hpb40 hBr hBl hpreC hqdom hcan⟩⟩
        exact outcome_bind.mpr ⟨true, l, hfc, by simp [hgateM]⟩

end NarrowShrinkRelativized

/-! ## Axiom Guards -/

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.outer_relativizedAfter_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_relativizedAfter_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.fourHop_relativizedAfter_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourHop_relativizedAfter_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.ep1_claim_compact_relativized_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1_claim_compact_relativized_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.ep1_claim_balanced_relativized_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1_claim_balanced_relativized_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.ep1_claim_tiling2_compact_relativized_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1_claim_tiling2_compact_relativized_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.ep1_claim_tiling2_balanced_relativized_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1_claim_tiling2_balanced_relativized_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.verifyEp1ClaimCompactPinned_relativized_extract_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_relativized_extract_ep1

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.verifyEp1ClaimBalancedPinned_relativized_extract_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_relativized_extract_ep1

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.verifyEp1ClaimTiling2CompactPinned_relativized_extract_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_relativized_extract_ep1

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.verifyEp1ClaimTiling2BalancedPinned_relativized_extract_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_relativized_extract_ep1

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.setupBound_outer_and_fourHop_relativizedAfter_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms setupBound_outer_and_fourHop_relativizedAfter_nonvacuous

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.ep1_claim_tiling2_compact_deployed_4hop_relativized_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1_claim_tiling2_compact_deployed_4hop_relativized_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.ep1_claim_tiling2_balanced_deployed_4hop_relativized_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1_claim_tiling2_balanced_deployed_4hop_relativized_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.verifyEp1ClaimTiling2CompactPinned_deployed_4hop_relativized_extract_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_deployed_4hop_relativized_extract_ep1

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.verifyEp1ClaimTiling2BalancedPinned_deployed_4hop_relativized_extract_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_deployed_4hop_relativized_extract_ep1

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.verifyM_of_callsLogged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyM_of_callsLogged

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.outerRelativizedAfter_of_callsLogged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerRelativizedAfter_of_callsLogged

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.multiHopRelativizedAfter_of_callsLogged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHopRelativizedAfter_of_callsLogged

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.outerRelativizedAfter_of_narrow_compressWrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerRelativizedAfter_of_narrow_compressWrap

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.outerRelativizedAfter_of_narrow_fixedHop_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerRelativizedAfter_of_narrow_fixedHop_root

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.multiHopRelativizedAfter_of_narrow_midHops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHopRelativizedAfter_of_narrow_midHops

end Refine.EndToEnd.OuterRelEp1Claim
