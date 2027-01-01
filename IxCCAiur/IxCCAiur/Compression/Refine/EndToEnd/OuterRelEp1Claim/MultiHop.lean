import IxCCAiur.Compression.Refine.EndToEnd.OuterRelEp1Claim.SetupAndBounds
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterEp1Claim

set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 300

/-! # Multi-Hop & 4-Hop Stage-1 Pinned EP1 Claim Extraction (`OuterClaimTiling2Pinned`)
(`Refine.EndToEnd.OuterRelEp1Claim.MultiHop`)

Parametric `(m + 1)`-hop concrete `FixedCheckM.twoKeyEntryRecSystemWeakM` extraction
(`multiHopAfterTailErr`, `multiHop_relativizedAfter_extract_spec_core`,
`fourHop_relativizedAfter_extract_fixed_ixvm_aggr`) and 4-hop `lean-tiling2-v1` EP1 claim
extraction — both parametric over `Fin 3 → MidHopPinnedSpec` and specialized to the deployed
ladder shape (`DeployedTiling2MidHops`, `DeployedTiling2TerminalAligned`) — with axiom fences.

Split from `OuterRelEp1Claim.lean` (Sections 3 and 5).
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
    (Internal.midHopsSetup_sum_le mid).trans (by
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
    rw [hE₀Eq, Internal.prob_threeStage_outerEvent_eq setupPre specFinal adv output
      (fun out l => specFinal.OuterAccepts out.1.1 (output out.1.2) l ∧
        ¬ specFinal.OuterStmt out.1.1 (output out.1.2))
      (fun out l₁ l₂ hl => and_congr
        (specFinal.outerAccepts_dlookup out.1.1 (output out.1.2) () l₁ l₂ hl) Iff.rfl)]
    exact hOuter
  have hAccFalse : prob (fun out l =>
      specFinal.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧ out.2 = false) E₀ [] = 0 := by
    rw [hE₀Eq]
    exact Internal.prob_threeStage_accepts_false_eq_zero setupPre specFinal adv output hAccTrue
  have hQB_E₀ : E₀.QueryBound ((NS' + Q) + specFinal.queryBoundVerifyO) :=
    Internal.queryBound_multiHopRoot_exp specFinal hvFinal vMid RInner.verifier hSetup
      (fun p => hQ (p.1, specFinal.vkBytesO p.2)) Prod.snd (fun p => output (p.1.1, p.2))
  have hMidErr : ∀ i : Fin m,
      prob (fun _ l => BadLog (vMid i) (goodMid i) l) E₀ [] ≤
        (((NS' + Q) + max specFinal.queryBoundVerifyO (mid i).verifyQueries + WM i : ℕ) : ℝ) /
          2 ^ 124 := by
    intro i
    have hiLe : (mid i).setupQueries ≤ ∑ j : Fin m, (mid j).setupQueries :=
      Finset.single_le_sum (f := fun j : Fin m => (mid j).setupQueries)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hiVer := Internal.midHop_verifyQueries_le_pow46 (mid i)
    have hCost := Internal.queryCost_multiHopRoot_exp specFinal hvFinal vMid RInner.verifier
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
    have hCost := Internal.queryCost_multiHopRoot_exp specFinal hvFinal vMid RInner.verifier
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
    exact Internal.shippedNarrowHop_queries_le_pow36 hLast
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
            (Internal.shippedNarrowHop_queries_le_pow36 (.mixedStrictTransparent h))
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
          (Internal.shippedNarrowHop_queries_le_pow36 (.singleTransparent h))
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

/-! ## Axiom Guards -/

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.fourHop_relativizedAfter_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourHop_relativizedAfter_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.ep1_claim_tiling2_compact_relativized_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1_claim_tiling2_compact_relativized_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.ep1_claim_tiling2_balanced_relativized_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ep1_claim_tiling2_balanced_relativized_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.verifyEp1ClaimTiling2CompactPinned_relativized_extract_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2CompactPinned_relativized_extract_ep1

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.verifyEp1ClaimTiling2BalancedPinned_relativized_extract_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyEp1ClaimTiling2BalancedPinned_relativized_extract_ep1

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

end Refine.EndToEnd.OuterRelEp1Claim
