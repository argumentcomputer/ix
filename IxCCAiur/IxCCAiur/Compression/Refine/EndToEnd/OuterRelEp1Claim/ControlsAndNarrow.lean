import IxCCAiur.Compression.Refine.EndToEnd.OuterRelEp1Claim.SetupAndBounds
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterEp1Claim
import IxCCAiur.Compression.Oracle.CallsLogMulti
import IxCCAiur.Compression.Oracle.RefG.NarrowCompressWrapG
import IxCCAiur.Compression.Oracle.RefG.NarrowFixedHopG

set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 300

/-! # Non-Vacuity Controls, Negative Controls, & Zero-Rewinding `CallsLogged` Discharge
(`Refine.EndToEnd.OuterRelEp1Claim.ControlsAndNarrow`)

Non-vacuity witnesses and separation controls (`setupBound_outer_and_fourHop_relativizedAfter_nonvacuous`),
EP1 wrong-key and wrong-claim negative controls (`ep1_relativized_rejects_*`), and Section 6
zero-rewinding discharge of `OuterRelativizedAfter` and `MultiHopRelativizedAfter` via
`CallsLogged` and `NarrowCompressWrapG` / `NarrowFixedHopG`, with axiom fences.

Split from `OuterRelEp1Claim.lean` (Sections 6a and 6b).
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

/-- info: 'Refine.EndToEnd.OuterRelEp1Claim.setupBound_outer_and_fourHop_relativizedAfter_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms setupBound_outer_and_fourHop_relativizedAfter_nonvacuous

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
