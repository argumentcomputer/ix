import Ix.Cert.Aggr.FixedCheckM
import Ix.Cert.Aggr.RelativizedRomSetup
import IxCCAiur.Compression.Refine.EndToEnd.OuterRelExtract
import IxCCAiur.Compression.Refine.EndToEnd.MultiHopRelExtract

set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 300

/-! # Post-Setup Relativized-ROM Setup, Query Bounds, & Generic Soundness
(`Refine.EndToEnd.OuterRelEp1Claim.SetupAndBounds`)

Concrete `FixedCheckM.fixedCheckWeakM` two-key bounds (`aggrWeakHvM`, `vmWeakHvM`,
`twoKeyEntryRecSystemWeakM_badLog_setup_le_bits_123`), setup-prefix adapters (`outcome_pairSetup`,
`relativizedAfter_pairSetup_left`, `midHopsSetup`), and the generic post-setup relativized-ROM
contracts and extraction cores (`OuterRelativizedAfter`, `outer_relativizedAfter_sound_generic`,
`MultiHopRelativizedAfter`, `multiHop_relativizedAfter_extract_of_bounds`).

Split from `OuterRelEp1Claim.lean` (Section 1 plus the generic cores of Sections 2 and 3).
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
theorem Internal.prob_threeStage_outerEvent_eq {KPre A AttO : Type}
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

theorem Internal.prob_threeStage_accepts_false_eq_zero {KPre A AttO : Type}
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
  rw [Internal.prob_threeStage_outerEvent_eq setupPre specO adv output
    (fun out l => specO.OuterAccepts out.1.1 (output out.1.2) l ∧ out.2 = false)
    (fun out l₁ l₂ hl => and_congr
      (specO.outerAccepts_dlookup out.1.1 (output out.1.2) () l₁ l₂ hl) Iff.rfl)]
  exact prob_eq_zero_of_outcome fun out l hout ⟨hOA, hf⟩ => by
    rw [hAccTrue hout hOA] at hf; cases hf

theorem Internal.prob_resolveTree_of_logged {Node α : Type}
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

theorem Internal.queryBound_multiHopRoot_exp {m : ℕ} {AttO K A : Type}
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

theorem Internal.queryCost_multiHopRoot_exp {m : ℕ} {AttO K A : Type}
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

theorem Internal.midHop_verifyQueries_le_pow46 (h : MidHopPinnedSpec) :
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

theorem Internal.midHopsSetup_sum_le {m : ℕ} (mid : Fin m → MidHopPinnedSpec) :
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

theorem Internal.shippedNarrowHop_queries_le_pow36 (hLast : ShippedNarrowHop) :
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
  Internal.prob_resolveTree_of_logged _ _ _ _ _ _
    (outer_relativizedAfter_sound_logged_generic setup specO hvO hRel hAcc TreeFails d hNotFails
      adv koOf cpOf OuterAcc hOuter hAccFalse hInner)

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
  exact ⟨Internal.prob_resolveTree_of_logged E₀ R (fun r => root r.1) D _ _ hLog, hLog⟩

end Refine.EndToEnd.OuterRelEp1Claim
