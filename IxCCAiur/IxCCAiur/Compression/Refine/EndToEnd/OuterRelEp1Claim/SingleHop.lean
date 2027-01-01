import IxCCAiur.Compression.Refine.EndToEnd.OuterRelEp1Claim.SetupAndBounds
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterEp1Claim

set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 300

/-! # 1-Hop Post-Setup Relativized-ROM EP1 Claim Extraction (`OuterClaimPinned`)
(`Refine.EndToEnd.OuterRelEp1Claim.SingleHop`)

Concrete `FixedCheckM.twoKeyEntryRecSystemWeakM` 1-hop extraction (`outer_relativizedAfter_extract_core`,
`outer_relativizedAfter_extract_fixed_ixvm_aggr`) and standalone 1-hop EP1 claim extraction
(`verifyEp1ClaimCompactPinned_relativized_extract_ep1`,
`verifyEp1ClaimBalancedPinned_relativized_extract_ep1`) with axiom fences.

Split from `OuterRelEp1Claim.lean` (Sections 2 and 4).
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
    rw [hE₃Eq, Internal.prob_threeStage_outerEvent_eq setupPre specO adv output
      (fun out l => specO.OuterAccepts out.1.1 (output out.1.2) l ∧
        ¬ specO.OuterStmt out.1.1 (output out.1.2))
      (fun out l₁ l₂ hl => and_congr
        (specO.outerAccepts_dlookup out.1.1 (output out.1.2) () l₁ l₂ hl) Iff.rfl)]
    exact hOuter
  have hAccFalse : prob (fun out l =>
      specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧ out.2 = false) E₃ [] = 0 := by
    rw [hE₃Eq]
    exact Internal.prob_threeStage_accepts_false_eq_zero setupPre specO adv output hAccTrue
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
  exact ⟨Internal.prob_resolveTree_of_logged _ _ _ _ _ _ hlogBound, hlogBound⟩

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

/-! ## Axiom Guards -/

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.outer_relativizedAfter_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outer_relativizedAfter_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.ep1_claim_compact_relativized_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1_claim_compact_relativized_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.ep1_claim_balanced_relativized_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1_claim_balanced_relativized_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.verifyEp1ClaimCompactPinned_relativized_extract_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimCompactPinned_relativized_extract_ep1

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.verifyEp1ClaimBalancedPinned_relativized_extract_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimBalancedPinned_relativized_extract_ep1

end Refine.EndToEnd.OuterRelEp1Claim
