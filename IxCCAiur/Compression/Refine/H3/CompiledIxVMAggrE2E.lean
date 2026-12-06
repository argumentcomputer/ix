import IxCCAiur.Compression.Refine.H3.CompiledE2E128
import IxCCAiur.Compression.Refine.H3.CompiledIxVM128
import Ix.Cert.Aggr.CompiledLeaf
import IxCCAiur.IxVM.PartitionGlue
import IxCCAiur.Sq8PartitionCoherence
import Ix.Cert.Aggr.HandwrittenAggrPcd

/-!
# Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` PCD (`Refine.H3.CompiledIxVMAggrE2E`)

Closes Gap 3 by replacing the handwritten `Ix.Cert.IxVMBridge.IxVMLink` leaf in
`Refine.H3.CompiledE2E128` with the certified IxCC-compiled IxVM (`--params-entry` 8-scalar-field
ABI, `IxCCAiur.IxVM.CompiledEndToEnd` & `IxCCAiur.IxVM.CompiledDriverBridge`) inside the exact
two-key depth-`d` 123-bit PCD machinery (`twoKeyRecSystem`, `twoKeySetup`, `twoKeyLoad`,
`ChildKnowledgeAfter`, `twoKeyTightErr_bits_123`):

1. **Compiled-IxVM Leaf Bridge (`LeafFactsWithCap`, `VmChildStatementWithCap`, `CompiledIxVMLeafValid`,
   `compiled_ixvm_leaf_sound`, `IxVMVSetLeafConclusion`):**
   - Connects accepted compiled-IxVM batches (`CompiledIxVMLeafBatchWithCap`, `LeafFactsWithCap` /
     `LeafFacts`, `VmChildStatementWithCap` / `VmChildStatement`) for both `CertifiedIxVMLinkedBelow`
     and direct `Driver.frontCertified` + `Driver.linkTypedWithEnv` + `strictOk = true` +
     `CertifiedBindings23Cert` (BOTH default `rowCap = 2^39` AND parametric `rowCap ≤ 2^39`) directly
     into:
     - `IxVMCompiledConclusion V d` (arbitrary `[Ix.Kernel.SetTheory V]`), and
     - Concrete `VSet.{u}` under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`: non-empty model existence
       and consistency (`Nonempty (Ix.Kernel.Model VSet.{u} env) ∧ Ix.Kernel.Consistent env`) for
       self-contained `Check`, `CheckEnv`, and `Binding` claims, plus pure 3-way run-hashed BLAKE3
       collisions for `False`-typed `Check` (`IxVMNoFalseRunCollision`) AND `CheckEnv`
       (`AxiomsTreeSemantics.verify_checkEnv_no_False_runHashed_anyAdvice`, ZERO
       `ModelAdviceRemapsAddr` escape).

2. **Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` PCD Headlines:**
   - **Track 1 (`CertifiedIxVMLinkedBelow`, ZERO handwritten `IxVMLink`, ZERO `hDepth`):**
     - `compiled_ixvm_aggr_pcd_depth_bits_123_withCap` (parametric `rowCap ≤ 2^39`),
     - `compiled_ixvm_aggr_pcd_depth_bits_123` (default `2^39`, directly over `VmChildStatement`).
   - **Track 2 (Direct `Driver.frontCertified` + `Driver.linkTypedWithEnv` + `strictOk` +
     `CertifiedBindings23Cert`, ZERO `hDepth`/`hbud`/`hentries`/`hEntryTransfer`/`IxVMLink`,
     plus automatic `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`):**
     - `compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap` and
       `compiled_ixvm_driver_aggr_e2e_bits_123_strict`.
   - **Track 3 (Concrete `VSet.{u}` Consistency & Pure 3-Way `Check` + `CheckEnv` `no-False`):**
     - `compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` and
       `compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict`.
   - **Track 4 (Concrete-`κ` and Fixed-Budget `2^60` / `2^80` Corollaries):**
     - `compiled_ixvm_aggr_pcd_depth_concrete_kappa_123`,
     - `compiled_ixvm_driver_aggr_e2e_concrete_kappa_123_strict` (`_withCap`),
     - `compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict` (`_withCap`).
   - **Track 5 (Canonical-Decoder 19-Shape Instantiation, ZERO Global BLAKE3 Injectivity):**
     - `compiled_ixvm_aggr_canonical_bits_123` (`_withCap`),
     - `compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict` (`_withCap`).

All headline theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Refine.H3.CompiledIxVMAggrE2E

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.P3.Wire (Key decodeKey encodeKey PinnedBatch)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor claimFp batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.CompiledVerifierIngress (CheckedBatch DigestLink)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_implies_hyps
   activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.Sq5BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM (blake3PureWords)
open IxCCAiur.IxVM.Wire (DigestWords parseAddrWords)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.ClaimVerify (parseClaimContext)
open IxCCAiur.IxVM.VerifySemantics
  (ClaimBytesSelfContained AuthATreeIn claimStoreFrontier_eq_none_of_claimBytes
   verify_binding_semantic verifySelfContainedSemantic_nonempty_env)
open IxCCAiur.IxVM.AxiomsTreeSemantics
  (IsRefFalseConst ClaimBytesCollision RoleTableBytesCollision ConstBytesCollision
   verify_check_no_False_runHashed_anyAdvice verify_checkEnv_no_False_runHashed_anyAdvice)
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)
open IxCCAiur.IxVM.CompiledVerifyBridge
  (CertifiedIxVMLinkedBelow effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
  (digestWordsOfDigest8 VerifiedIxVMProgramBoundedArgsWithCap
   VerifiedIxVMProgramFields8BoundedWithCap VerifiedIxVMProgramFields8Bounded
   IxVMCompiledConclusion IxVMTwoRunConclusion ixvmTwoRunConclusion_of_conclusions
   IsFalseCheckClaimFor IsFalseCheckEnvClaimFor IxVMNoFalseRunCollision
   rootChecksFields8B rootFactsFields8_of_checks rootFactsFields8_of_checks_result
   compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap)
open IxCCAiur.IxVM.CompiledEndToEnd
  (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow)
open IxCCAiur.IxVM.CompiledDriverBridge
  (linkTypedWithEnv_prepared_entries_eq certifiedIxVMLinkedBelow_of_driverCertified
   bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq)
open Refine.H3.CompiledPcd
  (CompiledAggrEntrySound CompiledAggrStepWitness compiledAggrStepWitness_of_checkedBatch
   CompiledAggregateExecutionRel CompiledAggrWitnessedRel)
open Refine.H3.CompiledE2E128
  (twoKeyTightErr_bits_123 cap_two_root_errors compiled_aggr_pcd_depth_concrete_kappa_123)

universe w u

/-! ## Shared Private Bridges -/

private theorem simBound_nonneg_e2e (NT SQ Qc Wc : ℕ) :
    0 ≤ CertiFri.P3.TightBound.simBound NT SQ Qc Wc := by
  unfold CertiFri.P3.TightBound.simBound CertiFri.P3.ByteLinkHybrid.hybridLossCost
  have hq : (0 : ℝ) ≤ (Qc : ℝ) * ((Qc : ℝ) - 1) + (Qc : ℝ) := by
    have : (Qc : ℝ) * ((Qc : ℝ) - 1) + (Qc : ℝ) = (Qc : ℝ) ^ 2 := by ring
    rw [this]; positivity
  positivity

private theorem strictOk_parts_e2e {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true ∧
    IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true := by
  unfold CertifiedCutoverReport.strictOk at hStrict
  simp only [Bool.and_eq_true] at hStrict
  obtain ⟨⟨hMand, hPtrB⟩, _⟩ := hStrict
  unfold evaluateCertifiedCutoverChecks at hPtrB
  dsimp only at hPtrB
  simp only [Bool.and_eq_true] at hPtrB
  exact ⟨hMand, hPtrB.2⟩

private theorem compiledIxVMKeyPin_facts_e2e
    {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true := by
  have hfacts := checkCompiledIxVMKeyPin_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf cert ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  exact ⟨hfacts, hclaimLen, himported⟩

private theorem programLink_of_cert_exact_e2e
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {argsOf : Digest8 → List (SourceValue Fp)}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d)) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[CertiFri.P3.FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d),
        L.result = R.result ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfCertOf_spec hb hex hk
  obtain ⟨fm', hfm', hroot, hfix⟩ := formalKeyOfCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'
  cases hfm'
  have hsem := Ix.Cert.MultiStark.FormalKey.keyGraphSem_of_refines P.refines hsys
  refine ⟨hroot, ⟨{
    id := id
    cert := cert
    callableId := Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)
    idOk := hidOk
    fixedMaps := fm
    romWidths := Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
    names := P.names
    romNodup := P.romNodup
    romWidthsLt := P.romWidthsLt
    memWidth := P.memWidth
    enables := P.enables
    keyRom := P.keyRom
    sem := by
      unfold Ix.Cert.IxVMBridge.KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal
        Ix.Cert.IxVMBridge.loweredExprVal
      unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal
        Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
      exact hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem
        Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := P.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl, rfl⟩⟩

private theorem verifiedProgWithCap_cast {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest8 → List (SourceValue Fp)}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₂) :
    VerifiedIxVMProgramBoundedArgsWithCap rowCap source entry argsOf c₁ := by
  cases hEq
  exact h

private theorem maxBatchRows_eq_pow39 : Ix.Cert.MultiStark.MAX_BATCH_ROWS = 2 ^ 39 := by
  decide

private theorem batchRowsOkWithCap_2_39 (k : Key) (pre : BatchPreamble Goldilocks Digest) :
    Pinned.batchRowsOkWithCap (2 ^ 39) k pre = Pinned.batchRowsOk k pre := by
  rw [← maxBatchRows_eq_pow39]
  exact Pinned.batchRowsOkWithCap_max k pre

private theorem batchPolicyOkWithCap_keyWith (rowCap : Nat) (k : Key) (e : Digest)
    (messagesBytes proofBytes : ByteArray) :
    Pinned.batchPolicyOkWithCap rowCap (keyWith k e) messagesBytes proofBytes =
      Pinned.batchPolicyOkWithCap rowCap k messagesBytes proofBytes := rfl

private theorem facts_of_accepted_leaf_withCap {rowCap : Nat} {kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    (hks : kV.toPinnedSystem = some sysV)
    (hroot : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith kV d)) = some (keyWith kV d))
    (hfixed : sysV.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {e : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (aiurProfile kV).verifyBytesPinnedOf G (encodeKey (keyWith kV e))
      o.1 o.2.1 o.2.2 = true)
    (hpol : Pinned.batchPolicyOkWithCap rowCap kV o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    Pinned.messagesOk kV pre.headers.size pre.messages = true ∧
    Pinned.batchRowsOkWithCap rowCap kV pre = true ∧
    (∀ q ∈ shardPairs pre,
      (sysV.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sysV.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    CertiFri.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sysV pre + 1 < 2 ^ 63 ∧
    (∀ idx dd, ClaimsFor idx dd o.1 → batchClaimsFp pre = [claimFp idx dd]) := by
  have hsys : ∀ d, (keyWith kV d).toPinnedSystem = some (sysV.withFixedCommit d) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecK e] at hk'
  cases hk'
  rw [hsys e] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [Pinned.batchPolicyOkWithCap, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := CertiFri.Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Pinned.pinnedBuild kV = some sysV := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [Pinned.aiurProfile_bounds hbs] at hlk
    have := Ix.Cert.IxVMBridge.lookupRowsBudget_lt sysV (Pinned.aiurSizeBounds kV)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, Ix.Cert.IxVMBridge.batchClaimsFp_eq, hcl]
    simp [hcc]

private theorem aggrStep_to_tree19
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String}
    {a b : Digest8} {w : AggregatePure.AggrStepWitness}
    (hw : CompiledAggrStepWitness sourceA entryA a b w)
    {tbl : List ByteArray}
    (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
    (t : AggregatePure.AggrTreeWitness)
    (hrootEq : t.rootStep = w)
    (hsub : AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t)
    (hcov : AggregateSpec.AggrTreeCovered tbl t)
    (hadm : AggregateSpec.AllTreeChildrenPinnedAdmissible t) :
    AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
    Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
      (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    _root_.Aggr.AggrDerivation19 sem batchClaim
      (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
    _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b)) := by
  obtain ⟨_, _, _, _, _, hacc⟩ := hw
  rw [← hrootEq] at hacc
  exact AggregateSpec.acceptedAggrTree_of_stepAndSubtrees hacc hsub ctx hcov hadm

/-! ## Section 1: Compiled-IxVM Leaf Bridge to Two-Key PCD (`rowCap ≤ 2^39` and `2^39`) -/

/-- **Parametric `rowCap ≤ 2^39` leaf facts:** generalizes `RecursionConsumer.LeafFacts` to any
verifier-enforced weighted row cap `rowCap ≤ 2^39` (`Pinned.batchRowsOkWithCap rowCap`).
At `rowCap = 2^39` this is equivalent to `RecursionConsumer.LeafFacts`. -/
def LeafFactsWithCap (rowCap : Nat) (kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (d : Digest8)
    (pre : BatchPreamble Goldilocks Digest) : Prop :=
  BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysV TV Goldilocks.toZMod
    (aiurProfile kV).bounds pre ∧
  Pinned.messagesOk kV pre.headers.size pre.messages = true ∧
  Pinned.batchRowsOkWithCap rowCap kV pre = true ∧
  (∀ q ∈ shardPairs pre, (sysV.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
    2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sysV.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
  (∀ q ∈ shardPairs pre,
    q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
  CertiFri.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sysV pre + 1 < 2 ^ 63 ∧
  batchClaimsFp pre = [claimFp idx d]

/-- At `rowCap = 2^39`, `LeafFactsWithCap` is equivalent to `RecursionConsumer.LeafFacts`. -/
theorem leafFactsWithCap_2_39_iff (kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (d : Digest8)
    (pre : BatchPreamble Goldilocks Digest) :
    LeafFactsWithCap (2 ^ 39) kV sysV TV idx d pre ↔ LeafFacts kV sysV TV idx d pre := by
  simp only [LeafFactsWithCap, LeafFacts, batchRowsOkWithCap_2_39]

/-- **Parametric `rowCap ≤ 2^39` IxVM child statement:** generalizes
`RecursionPcdIx.VmChildStatement` to any verifier-enforced `rowCap ≤ 2^39`. -/
def VmChildStatementWithCap (rowCap : Nat) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (c : ByteNode) : Prop :=
  IsVmNode kA kV c → ∀ d : Digest8, ClaimsFor idx d c.2.1 →
    LeafFactsWithCap rowCap kV sysV TV idx d (pinnedBatchOf c.2.2).batch.preamble

/-- At `rowCap = 2^39`, `VmChildStatementWithCap` is equivalent to `VmChildStatement`. -/
theorem vmChildStatementWithCap_2_39_iff (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (c : ByteNode) :
    VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idx c ↔
      VmChildStatement kA kV sysV TV idx c := by
  simp only [VmChildStatementWithCap, VmChildStatement, leafFactsWithCap_2_39_iff]

/-- Single-digest compiled-IxVM counterpart to `CompiledVerifierIngress.CheckedBatch` at an
explicit weighted row cap `rowCap ≤ 2^39`. -/
structure CompiledIxVMLeafBatchWithCap (rowCap : Nat) (kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idxV : Nat)
    (d : Digest8) (bytes : ByteArray × ByteArray × ByteArray) : Prop where
  system : kV.toPinnedSystem = some sysV
  fixedRoot : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV]
  wire : kV.wireOk = true
  template : (keyWith kV default).check = true
  admissible : sysV.admissible = true
  accepted : ∃ G e, (aiurProfile kV).verifyBytesPinnedOf G (encodeKey (keyWith kV e))
    bytes.1 bytes.2.1 bytes.2.2 = true
  policy : Pinned.batchPolicyOkWithCap rowCap kV bytes.2.1 bytes.2.2 = true
  claims : ClaimsFor idxV d bytes.1
  statement : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysV TV
    Goldilocks.toZMod (aiurProfile kV).bounds (pinnedBatchOf bytes.2.2).batch.preamble

/-- Single-digest compiled-IxVM checked batch at the default Goldilocks ceiling `2^39`. -/
abbrev CompiledIxVMLeafBatch (kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idxV : Nat) (d : Digest8)
    (bytes : ByteArray × ByteArray × ByteArray) : Prop :=
  CompiledIxVMLeafBatchWithCap (2 ^ 39) kV sysV TV idxV d bytes

/-- Any `CompiledIxVMLeafBatchWithCap` satisfies `LeafFactsWithCap` on its decoded preamble. -/
theorem leafFactsWithCap_of_leafBatch {rowCap : Nat} {kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV : Nat} {d : Digest8}
    {bytes : ByteArray × ByteArray × ByteArray}
    (b : CompiledIxVMLeafBatchWithCap rowCap kV sysV TV idxV d bytes) :
    LeafFactsWithCap rowCap kV sysV TV idxV d (pinnedBatchOf bytes.2.2).batch.preamble := by
  obtain ⟨G, e, hacc⟩ := b.accepted
  have hdecK := VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec b.wire) b.template
  have hfixedOk := (CertiFri.Stark.System.admissible_sound b.admissible).1
  obtain ⟨hm, hr, hh, ht, hl, hcl⟩ :=
    facts_of_accepted_leaf_withCap b.system b.fixedRoot hdecK hfixedOk hacc b.policy
  exact ⟨b.statement, hm, hr, hh, ht, hl, hcl idxV d b.claims⟩

/-- Parametric `rowCap` counterpart to `RecursionConsumer.leafFacts_of_accepted`. -/
theorem leafFactsWithCap_of_accepted {rowCap : Nat} {kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    (hks : kV.toPinnedSystem = some sysV)
    (hroot : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith kV d)) = some (keyWith kV d))
    (hfixed : sysV.FixedOk) {n : ByteNode}
    (hfam : ∃ d, n.1 = encodeKey (keyWith kV d))
    (hacc : ∃ G : DomainSep.KeyedInput → Digest,
      (aiurProfile kV).verifyBytesPinnedOf G n.1 n.2.1 (Pinned.proofMessagesBytes n.2.2) n.2.2 = true)
    (hpol : Pinned.batchPolicyOkWithCap rowCap kV (Pinned.proofMessagesBytes n.2.2) n.2.2 = true)
    {idx : ℕ} {d : Digest8} (hcl : ClaimsFor idx d n.2.1)
    (hs : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysV TV Goldilocks.toZMod
      (aiurProfile kV).bounds (pinnedBatchOf n.2.2).batch.preamble) :
    LeafFactsWithCap rowCap kV sysV TV idx d (pinnedBatchOf n.2.2).batch.preamble := by
  obtain ⟨e, he⟩ := hfam
  obtain ⟨G, hG⟩ := hacc
  rw [he] at hG
  obtain ⟨hm, hr, hh, ht, hl, hc⟩ :=
    facts_of_accepted_leaf_withCap (o := (n.2.1, Pinned.proofMessagesBytes n.2.2, n.2.2))
      hks hroot hdecK hfixed hG hpol
  exact ⟨hs, hm, hr, hh, ht, hl, hc idx d hcl⟩

private theorem exists_root_of_isVmNode_e2e {kA kV : Key} {n : ByteNode}
    (hV : IsVmNode kA kV n) : ∃ d, n.1 = encodeKey (keyWith kV d) := by
  unfold IsVmNode familyIdx at hV
  split at hV
  · cases hV
  · split at hV
    · assumption
    · cases hV

private theorem keyOk_keyWith_e2e (k : Key) (d d' : Digest) :
    Pinned.keyOk (keyWith k d) = Pinned.keyOk (keyWith k d') := by
  unfold Pinned.keyOk
  congr 1
  congr 1
  unfold Pinned.keyAdmissionOk Pinned.pinnedBuild Key.buildSystem
  by_cases h : (k.params.capHeight != 0) = true
  · simp [keyWith, h]
  · simp only [keyWith, h, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    rfl

private theorem keyOk_family_e2e {k : Key} {r : Digest} (h : k.preprocessedCommit = some #[r])
    (hk : Pinned.keyOk k = true) (d : Digest) : Pinned.keyOk (keyWith k d) = true := by
  have hself : keyWith k r = k := by
    show { k with preprocessedCommit := some #[r] } = k
    rw [← h]
  rw [keyOk_keyWith_e2e k d r, hself]
  exact hk

/-- Parametric `rowCap` counterpart to `WireBridge.NativeRootConsumer.vmChildStatement_of_pinned`:
a kind-0 node accepted by `Pinned.verifyBatchBytesPinnedWithCap rowCap` with `VmChildHolds`
satisfies `VmChildStatementWithCap rowCap`. -/
theorem vmChildStatementWithCap_of_pinned {rowCap : Nat} {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk) (hkey : Pinned.keyOk kV = true) {c : ByteNode}
    (hpin : ∀ k, decodeKey c.1 = some k → Pinned.keyOk k = true →
      Pinned.verifyBatchBytesPinnedWithCap rowCap c.1 c.2.1 c.2.2 = true)
    (hH : VmChildHolds kA kV sysV TV c) : VmChildStatementWithCap rowCap kA kV sysV TV idx c := by
  intro hV d hcl
  obtain ⟨e, he⟩ := exists_root_of_isVmNode_e2e hV
  have hk : decodeKey c.1 = some (keyWith kV e) := he ▸ hdecK e
  obtain ⟨key, hk', -, hpol, hv⟩ :=
    Pinned.verifyBatchBytesPinnedWithCap_eq_true (hpin _ hk (keyOk_family_e2e hrootV hkey e))
  obtain rfl : key = keyWith kV e := Option.some.inj (hk'.symm.trans hk)
  rw [batchPolicyOkWithCap_keyWith] at hpol
  obtain ⟨-, -, _, -, hbs, -⟩ := Pinned.keyOk_checks hkey
  rw [Pinned.aiurProfile_keyWith hbs e, ← CertiFri.Stark.Profile.verifyBytesPinnedOf_keyedDigest] at hv
  exact leafFactsWithCap_of_accepted hsV hrootV hdecK hfixed ⟨e, he⟩ ⟨_, hv⟩ hpol hcl (hH hV)

/-- **Concrete `VSet.{u}` semantic & `no-False` conclusion for a compiled-IxVM leaf at `d8`:**
Under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`:
1. Full `IxVMCompiledConclusion VSet.{u} d8`;
2. A single run-tied witness `p` (`ParamsByteListOk p ∧ verify p d = 1 ∧ blake3PureWords p.claim = d`)
   simultaneously establishing:
   - For any self-contained `Check` or `CheckEnv` claim, or any `Binding` claim:
     a strictly non-empty verified environment `env` with
     `Nonempty (Ix.Kernel.Model VSet.{u} env) ∧ Ix.Kernel.Consistent env`;
   - For any self-contained `False`-typed `Check` claim (`IsFalseCheckClaimFor`):
     a pure 3-way run-hashed BLAKE3 collision (zero `ModelAdviceRemapsAddr` escape) and
     `IxVMNoFalseRunCollision`;
   - For any self-contained `False`-typed `CheckEnv` claim (`IsFalseCheckEnvClaimFor` with
     `refConstBytes` authenticated in the seed tree):
     a pure 3-way run-hashed BLAKE3 collision directly via
     `AxiomsTreeSemantics.verify_checkEnv_no_False_runHashed_anyAdvice` (zero
     `ModelAdviceRemapsAddr` escape) and `IxVMNoFalseRunCollision`. -/
def IxVMVSetLeafConclusion (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) (d8 : Digest8) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  let d := digestWordsOfDigest8 d8
  IxVMCompiledConclusion Ix.Kernel.VSet.{u} d8 ∧
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 ∧
    blake3PureWords p.claim = d ∧
    (((((IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .check ∨
        (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .checkEnv) ∧
       ClaimBytesSelfContained p.claim) ∨
      (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .binding) →
      ∃ env : Ix.Kernel.Env .anon,
        env.consts ≠ [] ∧
        IxCCAiur.IxVM.Soundness.KernelModelBundle Ix.Kernel.VSet.{u} env ∧
        Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
        Ix.Kernel.Consistent env) ∧
    (∀ (refClaim refRoleBytes refConstBytes : ByteArray) (rt : WRoleTable) (falseAddr : DigestWords),
      IsFalseCheckClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr →
        (ClaimBytesCollision p refClaim ∨
         RoleTableBytesCollision p
           (parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         ConstBytesCollision p refConstBytes) ∧
        IxVMNoFalseRunCollision d8 refClaim refRoleBytes refConstBytes) ∧
    (∀ (refClaim refRoleBytes refConstBytes : ByteArray) (rt : WRoleTable) (falseAddr : DigestWords),
      IsFalseCheckEnvClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr →
      (∀ seeds,
        AuthATreeIn p
          (parseAddrWords
            (parseClaimContext
              (IxCCAiur.IxVM.Wire.parseClaimHeader
                (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
          seeds →
        IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds) →
        (ClaimBytesCollision p refClaim ∨
         RoleTableBytesCollision p
           (parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         ConstBytesCollision p refConstBytes) ∧
        IxVMNoFalseRunCollision d8 refClaim refRoleBytes refConstBytes)

/-- Upgrade `IxVMCompiledConclusion VSet.{u} d8` directly to `IxVMVSetLeafConclusion hΩ d8`. -/
theorem ixvmVSetLeafConclusion_of_compiledConclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {d8 : Digest8}
    (hConc : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d8) :
    IxVMVSetLeafConclusion hΩ d8 := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  refine ⟨hConc, ?_⟩
  obtain ⟨p, hOk, hv, hHash, _, hKernel, _, _, _⟩ := hConc
  let d := digestWordsOfDigest8 d8
  refine ⟨p, hOk, hv, hHash, ?_, ?_, ?_⟩
  · intro hCase
    rcases hCase with ⟨hChk, hSC⟩ | hBind
    · have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes
        (p := p) (d0 := d.w0) (d1 := d.w1) (d2 := d.w2) (d3 := d.w3)
        (d4 := d.w4) (d5 := d.w5) (d6 := d.w6) (d7 := d.w7) hSC
      have hKind :
          (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .check ∨
          (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .checkEnv ∨
          (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .eval ∨
          (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .binding := by
        rcases hChk with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      obtain ⟨_, env, hNe, hB, hMod, hCons⟩ :=
        hKernel hKind (fun rt st hSome => by rw [hNoAsm] at hSome; cases hSome)
      exact ⟨env, hNe, hB, hMod, hCons⟩
    · have hSemB := @verify_binding_semantic.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7
        hv hBind
      obtain ⟨env, hNe, _, hB, hMod, hCons⟩ :=
        @verifySelfContainedSemantic_nonempty_env.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p
          ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩ (.binding hSemB)
      exact ⟨env, hNe, hB, hMod, hCons⟩
  · intro refClaim refRoleBytes refConstBytes rt falseAddr hFalse
    obtain ⟨hRef, hKind, hSC, hRoleHash, hRoleParse, hConstHash, hFalseConst⟩ := hFalse
    have hCol := @verify_check_no_False_runHashed_anyAdvice.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
      p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 refClaim refRoleBytes refConstBytes rt falseAddr
      hv hOk hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst
    exact ⟨hCol, ⟨p, hOk, hv, hHash, hCol⟩⟩
  · intro refClaim refRoleBytes refConstBytes rt falseAddr hFalse hSeedMem
    obtain ⟨hRef, hKind, hSC, hRoleHash, hRoleParse, hFalseConst⟩ := hFalse
    have hCol := @verify_checkEnv_no_False_runHashed_anyAdvice.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
      p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 refClaim refRoleBytes refConstBytes rt falseAddr
      hv hOk hRef hKind hSC hRoleHash hRoleParse hSeedMem hFalseConst
    exact ⟨hCol, ⟨p, hOk, hv, hHash, hCol⟩⟩

/-- **Compiled-IxVM leaf validity predicate (`SetTheory V`):**
every kind-0 node (`IsVmNode kA kV n`) carrying `ClaimsFor idxV dd n.2.1` establishes
`IxVMCompiledConclusion V dd`. -/
def CompiledIxVMLeafValid (V : Type w) [Ix.Kernel.SetTheory V]
    (kA kV : Key) (idxV : ℕ) (n : ByteNode) : Prop :=
  IsVmNode kA kV n → ∀ dd : Digest8, ClaimsFor idxV dd n.2.1 → IxVMCompiledConclusion V dd

/-- **Concrete `VSet.{u}` compiled-IxVM leaf validity predicate:**
every kind-0 node (`IsVmNode kA kV n`) carrying `ClaimsFor idxV dd n.2.1` establishes
`IxVMVSetLeafConclusion hΩ dd`. -/
def CompiledIxVMLeafValidVSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxV : ℕ) (n : ByteNode) : Prop :=
  IsVmNode kA kV n → ∀ dd : Digest8, ClaimsFor idxV dd n.2.1 → IxVMVSetLeafConclusion hΩ dd

/-- Upgrade `CompiledIxVMLeafValid VSet.{u}` directly to `CompiledIxVMLeafValidVSet hΩ`. -/
theorem compiledIxVMLeafValidVSet_of_valid (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {n : ByteNode}
    (h : @CompiledIxVMLeafValid.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) kA kV idxV n) :
    CompiledIxVMLeafValidVSet hΩ kA kV idxV n :=
  fun hVm dd hcl => ixvmVSetLeafConclusion_of_compiledConclusion hΩ (h hVm dd hcl)

/-- **Core parametric `rowCap` compiled-IxVM leaf soundness:**
connects any `LeafFactsWithCap rowCap` for a certified compiled IxVM (`--params-entry` 8-field ABI)
directly into `IxVMCompiledConclusion V d` (ZERO handwritten `IxVMLink`). -/
theorem compiled_ixvm_leaf_sound_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV certV)
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
    (hexV : sourceV.exportExecution [entryV] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest8}
    (hFacts : LeafFactsWithCap rowCap kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d := by
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hrootV
  obtain ⟨_, L, hLres, hLcert⟩ :=
    programLink_of_cert_exact_e2e hbV hexV hkV hsV (rootFactsFields8_of_checks hrootV)
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields8_of_checks_result hrootV)
  have hProgL : VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV L.cert :=
    verifiedProgWithCap_cast hLcert hProg
  obtain ⟨hS, hm, hr, hh, ht, hl, hc⟩ := hFacts
  exact compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProgL hLUnit
    hS hm hr hh ht hl hc

/-- **Default `2^39` compiled-IxVM leaf soundness:**
connects any `RecursionConsumer.LeafFacts` directly into `IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_leaf_sound (V : Type w) [Ix.Kernel.SetTheory V]
    {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields8Bounded sourceV entryV certV)
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
    (hexV : sourceV.exportExecution [entryV] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest8}
    (hFacts : LeafFacts kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_withCap V hProg hbV hexV hkV hsV hrootV
    ((leafFactsWithCap_2_39_iff _ _ _ _ _ _).mpr hFacts)

/-- Bridges `VmChildStatementWithCap rowCap` directly into `CompiledIxVMLeafValid V`. -/
theorem compiledIxVMLeafValid_of_vmChildStatementWithCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat} {kA kV : Key} {sysV : System Goldilocks Digest}
    {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV certV)
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
    (hexV : sourceV.exportExecution [entryV] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    {c : ByteNode}
    (hStmt : VmChildStatementWithCap rowCap kA kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV c) :
    CompiledIxVMLeafValid V kA kV idxV c :=
  fun hVm dd hcl => compiled_ixvm_leaf_sound_withCap V hProg hbV hexV hkV hsV hrootV (hStmt hVm dd hcl)

/-- Bridges standard `RecursionPcdIx.VmChildStatement` directly into `CompiledIxVMLeafValid V`. -/
theorem compiledIxVMLeafValid_of_vmChildStatement (V : Type w) [Ix.Kernel.SetTheory V]
    {kA kV : Key} {sysV : System Goldilocks Digest}
    {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields8Bounded sourceV entryV certV)
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
    (hexV : sourceV.exportExecution [entryV] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    {c : ByteNode}
    (hStmt : VmChildStatement kA kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV c) :
    CompiledIxVMLeafValid V kA kV idxV c :=
  compiledIxVMLeafValid_of_vmChildStatementWithCap V hProg hbV hexV hkV hsV hrootV
    ((vmChildStatementWithCap_2_39_iff _ _ _ _ _ _).mpr hStmt)

/-- Direct `CompiledIxVMLeafBatchWithCap` → `IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_leaf_sound_of_leafBatch_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV certV)
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
    (hexV : sourceV.exportExecution [entryV] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    {d : Digest8} {bytes : ByteArray × ByteArray × ByteArray}
    (hBatch : CompiledIxVMLeafBatchWithCap rowCap kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d bytes) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_withCap V hProg hbV hexV hkV hsV hrootV (leafFactsWithCap_of_leafBatch hBatch)

/-- Direct `CompiledIxVMLeafBatch` (default `2^39`) → `IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_leaf_sound_of_leafBatch (V : Type w) [Ix.Kernel.SetTheory V]
    {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf sourceV entryV idV}
    (hProg : VerifiedIxVMProgramFields8Bounded sourceV entryV certV)
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
    (hexV : sourceV.exportExecution [entryV] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    {d : Digest8} {bytes : ByteArray × ByteArray × ByteArray}
    (hBatch : CompiledIxVMLeafBatch kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d bytes) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_of_leafBatch_withCap V hProg hbV hexV hkV hsV hrootV hBatch

/-- Direct `CertifiedIxVMLinkedBelow` leaf soundness (`rowCap ≤ 2^39`). -/
theorem compiled_ixvm_leaf_sound_certifiedBelow_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat} {frontV : Front} {idxF : Nat}
    (cV : CertifiedIxVMLinkedBelow frontV idxF (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly cV.P4)
      cV.shape cV.sched cV.linked.bigNatPlan ptrSlope ptrSlack)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf cV.linked.prepared.environment.source cV.publicEntry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf cV.linked.prepared.environment.source cV.publicEntry groupsV = .ok ⟨idV, certV⟩)
    (hexV : cV.linked.prepared.environment.source.exportExecution [cV.publicEntry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap cV.minFuel
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        cV.bindSlope cV.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlope rowCap)
        0 = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest8}
    (hFacts : LeafFactsWithCap rowCap kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_withCap V
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow cV certV hbud hDepthCap hHfuel)
    hbV hexV hkV hsV hrootV hFacts

/-- Direct `CertifiedIxVMLinkedBelow` leaf soundness (default `2^39`, standard `LeafFacts`). -/
theorem compiled_ixvm_leaf_sound_certifiedBelow (V : Type w) [Ix.Kernel.SetTheory V]
    {frontV : Front} {idxF : Nat}
    (cV : CertifiedIxVMLinkedBelow frontV idxF (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly cV.P4)
      cV.shape cV.sched cV.linked.bigNatPlan ptrSlope ptrSlack)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf cV.linked.prepared.environment.source cV.publicEntry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf cV.linked.prepared.environment.source cV.publicEntry groupsV = .ok ⟨idV, certV⟩)
    (hexV : cV.linked.prepared.environment.source.exportExecution [cV.publicEntry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) cV.minFuel
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        cV.bindSlope cV.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlope (2 ^ 39))
        0 = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest8}
    (hFacts : LeafFacts kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_certifiedBelow_withCap V cV hbud hbV hexV hkV hsV hrootV
    hDepthCap hHfuel ((leafFactsWithCap_2_39_iff _ _ _ _ _ _).mpr hFacts)

/-- Direct driver-certified (`strictOk`) compiled-IxVM leaf soundness (`rowCap ≤ 2^39`) into
`IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_leaf_sound_driver_strict_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest8}
    (hFacts : LeafFactsWithCap rowCap kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_certifiedBelow_withCap V
    (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv
      (strictOk_parts_e2e hStrict).1 hBind hRunTrans c23 hBindFids)
    (bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq
      (strictOk_parts_e2e hStrict).1 (strictOk_parts_e2e hStrict).2)
    hbV hexV hkV hsV hrootV hDepthCap hHfuel hFacts

/-- Direct driver-certified (`strictOk`) compiled-IxVM leaf soundness (default `2^39`, standard
`LeafFacts`) into `IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_leaf_sound_driver_strict (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest8}
    (hFacts : LeafFacts kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_driver_strict_withCap V hFrontDrv hLinkDrv hStrict hBind hRunTrans c23
    hBindFids hbV hexV hkV hsV hrootV hDepthCap hHfuel
    ((leafFactsWithCap_2_39_iff _ _ _ _ _ _).mpr hFacts)

/-- Direct driver-certified (`strictOk`) compiled-IxVM leaf soundness into concrete `VSet.{u}`
(`IxVMVSetLeafConclusion hΩ d`: model + consistency for self-contained `Check`/`CheckEnv`/`Binding`
AND pure 3-way run-hashed BLAKE3 collisions for `False`-typed `Check` and `CheckEnv`). -/
theorem compiled_ixvm_leaf_VSet_sound_driver_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest8}
    (hFacts : LeafFactsWithCap rowCap kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMVSetLeafConclusion hΩ d := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmVSetLeafConclusion_of_compiledConclusion hΩ
    (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hrootV hDepthCap hHfuel hFacts)

/-- Direct driver-certified (`strictOk`) compiled-IxVM leaf soundness (default `2^39`, standard
`LeafFacts`) into concrete `VSet.{u}` (`IxVMVSetLeafConclusion hΩ d`). -/
theorem compiled_ixvm_leaf_VSet_sound_driver_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {kV : Key} {sysV : System Goldilocks Digest}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest8}
    (hFacts : LeafFacts kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMVSetLeafConclusion hΩ d :=
  compiled_ixvm_leaf_VSet_sound_driver_strict_withCap hΩ hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hrootV hDepthCap hHfuel
    ((leafFactsWithCap_2_39_iff _ _ _ _ _ _).mpr hFacts)

/-! ## Section 2: Compiled-IxVM Two-Key Depth-`d` PCD Core Engine (Zero Handwritten `IxVMLink`) -/

/-- **Compiled-IxVM leaf-statement failure event in a depth-`d` aggregation tree (`SetTheory V`):**
Some kind-0 compiled-IxVM node in the tree at depth `≤ d` carrying `ClaimsFor idxV dd n.2.1`
fails `IxVMCompiledConclusion V dd`, OR some two kind-0 compiled-IxVM nodes at depth `≤ d`
carrying `ClaimsFor idxV dB nB.2.1` and `ClaimsFor idxV dA nA.2.1` fail `IxVMTwoRunConclusion V dA dB`.
Replaces `RecursionConsumer.ConsumerFails` with ZERO dependency on handwritten `IxVMLink`. -/
def CompiledIxVMConsumerFails (V : Type w) [Ix.Kernel.SetTheory V]
    (kA kV : Key) (idxV : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  (∃ (p : List ℕ) (n : ByteNode) (dd : Digest8), p.length ≤ d ∧
      nodeAt children l n₀ p = some n ∧ IsVmNode kA kV n ∧ ClaimsFor idxV dd n.2.1 ∧
      ¬ IxVMCompiledConclusion V dd) ∨
    (∃ (pB pA : List ℕ) (nB nA : ByteNode) (dB dA : Digest8),
      pB.length ≤ d ∧ nodeAt children l n₀ pB = some nB ∧ IsVmNode kA kV nB ∧
      ClaimsFor idxV dB nB.2.1 ∧
      pA.length ≤ d ∧ nodeAt children l n₀ pA = some nA ∧ IsVmNode kA kV nA ∧
      ClaimsFor idxV dA nA.2.1 ∧ ¬ IxVMTwoRunConclusion V dA dB)

/-- **Concrete `VSet.{u}` compiled-IxVM leaf-statement failure event in a depth-`d` tree:**
Some kind-0 compiled-IxVM node at depth `≤ d` fails `IxVMVSetLeafConclusion hΩ dd` (covering
`IxVMCompiledConclusion VSet.{u}`, self-contained `Check`/`CheckEnv`/`Binding` model + consistency,
and pure 3-way run-hashed BLAKE3 collisions for `False`-typed `Check` and `CheckEnv` claims), OR
some pair of kind-0 compiled-IxVM nodes at depth `≤ d` fails `IxVMTwoRunConclusion VSet.{u} dA dB`. -/
def CompiledIxVMVSetConsumerFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxV : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  (∃ (p : List ℕ) (n : ByteNode) (dd : Digest8), p.length ≤ d ∧
      nodeAt children l n₀ p = some n ∧ IsVmNode kA kV n ∧ ClaimsFor idxV dd n.2.1 ∧
      ¬ IxVMVSetLeafConclusion hΩ dd) ∨
    (∃ (pB pA : List ℕ) (nB nA : ByteNode) (dB dA : Digest8),
      pB.length ≤ d ∧ nodeAt children l n₀ pB = some nB ∧ IsVmNode kA kV nB ∧
      ClaimsFor idxV dB nB.2.1 ∧
      pA.length ≤ d ∧ nodeAt children l n₀ pA = some nA ∧ IsVmNode kA kV nA ∧
      ClaimsFor idxV dA nA.2.1 ∧
      ¬ IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB)

/-- Deterministic tree-soundness step: if every node at depth `≤ d` of the pruned tree is valid
and every valid kind-0 node satisfies `CompiledIxVMLeafValid V`, then `CompiledIxVMConsumerFails`
is false. -/
theorem not_compiledIxVMConsumerFails_of_valid (V : Type w) [Ix.Kernel.SetTheory V]
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {children : Log ByteAns → ByteNode → List ByteNode}
    (hleaf : ∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValid V kA kV idxV n)
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p : List ℕ, p.length ≤ d → ∀ m,
      nodeAt (pruneLeaves (IsVmNode kA kV) children) l n₀ p = some m → Valid l m) :
    ¬ CompiledIxVMConsumerFails V kA kV idxV (pruneLeaves (IsVmNode kA kV) children) n₀ d l := by
  have hconc : ∀ (p : List ℕ) (n : ByteNode) (dd : Digest8), p.length ≤ d →
      nodeAt (pruneLeaves (IsVmNode kA kV) children) l n₀ p = some n → IsVmNode kA kV n →
      ClaimsFor idxV dd n.2.1 → IxVMCompiledConclusion V dd :=
    fun p n dd hp hn hV hcl => hleaf l n (hall p hp n hn) hV hV dd hcl
  rintro (⟨p, n, dd, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hpB, hnB, hVB, hclB, hpA, hnA, hVA, hclA, hnot⟩)
  · exact hnot (hconc p n dd hp hn hV hcl)
  · exact hnot (ixvmTwoRunConclusion_of_conclusions V
      (hconc pB nB dB hpB hnB hVB hclB) (hconc pA nA dA hpA hnA hVA hclA))

/-- Any `CompiledIxVMVSetConsumerFails` event implies `CompiledIxVMConsumerFails VSet.{u}`. -/
theorem compiledIxVMConsumerFails_of_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {children : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (h : CompiledIxVMVSetConsumerFails hΩ kA kV idxV children n₀ d l) :
    @CompiledIxVMConsumerFails.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) kA kV idxV children n₀ d l := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  rcases h with ⟨p, n, dd, hp, hn, hV, hcl, hnot⟩ | hTwo
  · exact Or.inl ⟨p, n, dd, hp, hn, hV, hcl, fun hConc =>
      hnot (ixvmVSetLeafConclusion_of_compiledConclusion hΩ hConc)⟩
  · exact Or.inr hTwo

/-- **Consistency control (`compiledIxChildKnowledgeWithCap_of_closed_by_kind`):**
when every valid witness satisfies `VmChildStatementWithCap rowCap` and every child of a valid
witness is valid, `ChildKnowledgeAfter` for `VmChildStatementWithCap rowCap` and
`CompiledAggrWitnessedRel` holds at error `0`. -/
theorem compiledIxChildKnowledgeWithCap_of_closed_by_kind {rowCap : Nat}
    {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ} {sourceA : Generic.Source Fp} {entryA : String}
    {execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    (hAgg : CompiledAggregateExecutionRel sourceA entryA (IsAggrNode kA kV)
      (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV children calls)
      execChildren)
    (hstmt : ∀ l n,
      (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV children calls).Good
        l n → VmChildStatementWithCap rowCap kA kV sysV TV idx n)
    (hclosed : ∀ l n,
      (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV children calls).Good
        l n → ∀ c ∈ children l n,
      (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV children calls).Good
        l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idx)
      (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) fun _ _ => 0 := by
  refine childKnowledge_of_forall _ _ _ _ _ _ (fun l n hG _ => hstmt l n hG)
    (fun l n hG _ => ?_) hclosed
  by_cases hA : IsAggrNode kA kV n
  · obtain ⟨a, b, w, hw, hch⟩ := hAgg.execution l n hA hG
    exact Or.inl ⟨hA, a, b, w, hw, hch⟩
  · exact Or.inr ⟨hA, hAgg.leaf l n hA⟩

/-- **Generic depth-`d` load-bounded compiled-IxVM PCD composition (ZERO handwritten `IxVMLink`):**
parameterized over any leaf statement `HoldsV` implying `CompiledIxVMLeafValid V kA kV idxV`
(instantiated at BOTH `VmChildStatementWithCap rowCap` and standard `VmChildStatement`). -/
theorem compiled_ixvm_consumer_depth_le_load_by_kind (V : Type w) [Ix.Kernel.SetTheory V]
    {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxV : ℕ} {sourceA : Generic.Source Fp} {entryA : String}
    {execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K ι : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {HoldsV : ByteNode → Prop}
    {wt : ι → DomainSep.KeyedInput → ℕ} {κ₀ : ℕ → (ι → ℕ) → ℝ} {κ : ℕ → ℕ → ℝ}
    (hLeafSound : ∀ n, HoldsV n → CompiledIxVMLeafValid V kA kV idxV n)
    (h₀ : RootKnowledgeAfterLoad setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV childrenR callsR)
      wt κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) HoldsV
      (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    {W : ι → ℕ} (root : K × A → ByteNode) (hcl : Class A adv root)
    (hW : LoadBounded wt W A adv root) (d : ℕ) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (children : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
        CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (children l n)) ∧
      (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValid V kA kV idxV n) ∧
      (∀ l n, (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV childrenR
        callsR).Good l n → ¬ IsVmNode kA kV n → children l n = childrenR l n) ∧
      (∀ l n, IsVmNode kA kV n → children l n = []) ∧
      prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV children (root r.1) d l)
        (experiment (twoKeyVerifier PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV)
          (afterSetup setup adv) root) [] ≤
        κ₀ Q W + ∑ k : Fin d, κ k Q := by
  set R := twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV childrenR callsR
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  have hleafValid : ∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValid V kA kV idxV n :=
    fun l n hv hVm => hLeafSound n (hleaf l n hv hVm)
  refine ⟨Valid, pruneLeaves (IsVmNode kA kV) ch,
    fun l n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l n hv hL,
    hleafValid,
    fun l n hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l _ ⟨hacc, hF⟩ => ?_).trans
    (add_le_add (h₀ A adv Q W hQ root hW) (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact not_compiledIxVMConsumerFails_of_valid V hleafValid
      (fun p hp m hm => hall p hp m (nodeAt_pruneLeaves hm)) hF
  · exact Or.inl ⟨hacc, hG⟩

/-- **Shared Core Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` Engine:**
Composes any compiled aggregator `(sourceA, entryA, idxA, vkA, kA, sysA, TA, linkA, unitA, hEntryA)`
with any certified compiled IxVM leaf `(sourceV, entryV, certV, exV, idxV, vkV, kV, sysV, hProgV)`
pinned via `checkCompiledIxVMKeyPin` and `rootChecksFields8B` (ZERO handwritten `IxVMLink`),
producing:
1. Verifier acceptance for BOTH compiled aggregator `vkA` AND compiled IxVM `vkV`, plus
   `IxVMKeyPinFacts`, `ixvmClaimLength ≤ max 3 (maxLookupLen kV)`, and `keyChecksPinnedImported`
   for `kV`;
2. Shared-variable `CheckedBatch kA` → `CompiledAggrStepWitness` → 19-shape `PinnedAcceptedAggrTree`
   + `AggrDerivation19` + `AggrNodeHolds`;
3. Two-key 123-bit depth-`d` PCD bound `≤ work / 2^123 + ∑ k : Fin d, κ k Q` where every valid
   aggregation node yields the 19-shape tree AND every valid kind-0 compiled-IxVM leaf establishes
   `CompiledIxVMLeafValid V kA kV idxV` (and every kind-0 leaf / pair at depth `≤ d` satisfies
   `IxVMCompiledConclusion V` / `IxVMTwoRunConclusion V`). -/
theorem compiled_ixvm_aggr_pcd_core_bits_123 (V : Type w) [Ix.Kernel.SetTheory V]
    -- 1. Shared 19-shape semantic domain
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    -- 2. Compiled aggregator
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    -- 3. Certified compiled IxVM leaf (`--params-entry` 8-field ABI, parametric `rowCap`)
    {rowCap : Nat}
    {sourceV : Generic.Source Fp} {entryV : String}
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf sourceV entryV idV}
    (hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCap sourceV entryV certV)
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
    (hexV : sourceV.exportExecution [entryV] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValid V kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  intro TV
  obtain ⟨hpinF, hclV, hchkV⟩ := compiledIxVMKeyPin_facts_e2e hsV hdecV hfixedV hpinV
  obtain ⟨sysA', hsA', hpinA, -, -, -, hcongA, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', hpinV1, -, -, -, hcongV, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  have hLeafSound : ∀ c, VmChildStatementWithCap rowCap kA kV sysV TV idxV c →
      CompiledIxVMLeafValid V kA kV idxV c :=
    fun _ hStmt => compiledIxVMLeafValid_of_vmChildStatementWithCap V hProgV hbV hexV hkV hsV hrootV hStmt
  obtain ⟨vA, hvA, vV, hvV, H⟩ := twoKey_rootKnowledge_tight Pinned.proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨hpinF, hclV, hchkV,
    fun c p m h => (hcongA _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecA hpinA h),
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    fun batch => ?_, vA, hvA, vV, hvV, ?_⟩
  · obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_checkedBatch linkA unitA hEntryA batch
    exact ⟨w, hw, aggrStep_to_tree19 hw⟩
  · intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
    dsimp only [R, NS, work] at hK ⊢
    obtain ⟨Valid, ch, hV, hLeafV, hG, hVm, hprob⟩ :=
      compiled_ixvm_consumer_depth_le_load_by_kind V hLeafSound (H children calls) hK
        adv hQ root hcl hW d
    refine ⟨Valid, ch, hV, ?_, hLeafV, hG, hVm, ?_⟩
    · intro l n hval hAggr
      have hNotVm : ¬ IsVmNode kA kV n := by
        intro hVmN
        unfold IsAggrNode at hAggr
        unfold IsVmNode at hVmN
        rw [hAggr] at hVmN
        cases hVmN
      rcases hV l n hval hNotVm with ⟨_, a, b, w, hw, hexec⟩ | ⟨hNotA, _⟩
      · exact ⟨a, b, w, hw, hexec, aggrStep_to_tree19 hw⟩
      · exact False.elim (hNotA hAggr)
    · rw [Fintype.sum_bool] at hprob
      have hcap := cap_two_root_errors (prob_le_one _ _ _) hprob
        (simBound_nonneg_e2e _ _ _ _) (simBound_nonneg_e2e _ _ _ _)
        (Finset.sum_nonneg fun k _ => hκ0 k Q)
      have h123 := twoKeyTightErr_bits_123 hdecA hchkA hsA hdecV hchkV hsV hvA hvV children calls Q W
      dsimp only at h123
      exact hcap.trans (add_le_add h123 le_rfl)

/-! ## Section 3: Grand Unified `CertifiedIxVMLinkedBelow` 123-Bit Depth-`d` PCD Headlines -/

/-- **Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` PCD Headline
(Parametric `rowCap ≤ 2^39`, `CertifiedIxVMLinkedBelow`, ZERO handwritten `IxVMLink`, ZERO `hDepth`):**
Instantiates directly on any shipped certified row cap (e.g. `rowCap = 2^30` with `fuelEraseMin = 2^55`). -/
theorem compiled_ixvm_aggr_pcd_depth_bits_123_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat} {frontV : Front} {idxF : Nat}
    (cV : CertifiedIxVMLinkedBelow frontV idxF (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly cV.P4)
      cV.shape cV.sched cV.linked.bigNatPlan ptrSlope ptrSlack)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf cV.linked.prepared.environment.source cV.publicEntry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf cV.linked.prepared.environment.source cV.publicEntry groupsV = .ok ⟨idV, certV⟩)
    (hexV : cV.linked.prepared.environment.source.exportExecution [cV.publicEntry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap cV.minFuel
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        cV.bindSlope cV.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlope rowCap)
        0 = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValid V kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q :=
  compiled_ixvm_aggr_pcd_core_bits_123 V (sem := sem) (batchClaim := batchClaim)
    hdecA hchkA hsA linkA unitA hEntryA
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow cV certV hbud hDepthCap hHfuel)
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV s₀

/-- **Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` PCD Headline
(Default `rowCap = 2^39`, `CertifiedIxVMLinkedBelow`, directly over standard `VmChildStatement`):**
Drops all handwritten `IxVMLink` hypotheses and plugs directly into the standard two-key
`ChildKnowledgeAfter ... (VmChildStatement kA kV sysV TV idxV) ...` recursion interface. -/
theorem compiled_ixvm_aggr_pcd_depth_bits_123 (V : Type w) [Ix.Kernel.SetTheory V]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {frontV : Front} {idxF : Nat}
    (cV : CertifiedIxVMLinkedBelow frontV idxF (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly cV.P4)
      cV.shape cV.sched cV.linked.bigNatPlan ptrSlope ptrSlack)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf cV.linked.prepared.environment.source cV.publicEntry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf cV.linked.prepared.environment.source cV.publicEntry groupsV = .ok ⟨idV, certV⟩)
    (hexV : cV.linked.prepared.environment.source.exportExecution [cV.publicEntry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) cV.minFuel
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        cV.bindSlope cV.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlope (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValid V kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_aggr_pcd_depth_bits_123_withCap V (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA cV hbud hbV hexV hkV hsV hdecV hfixedV hrootV hpinV
      hDepthCap hHfuel s₀

/-! ## Section 4: Direct Driver-Certified (`strictOk`) 123-Bit Depth-`d` PCD Headlines -/

/-- **Direct Driver-Certified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` PCD Headline
(Parametric `rowCap ≤ 2^39`, `strictOk = true`, ZERO `hDepth`/`hbud`/`hentries`/`hEntryTransfer`/`IxVMLink`):**
Also delivers `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)` automatically from `hLinkDrv`
and `hStrict`. -/
theorem compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    -- Compiled aggregator
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    -- Driver-certified compiled IxVM leaf (`strictOk`, parametric `rowCap`)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValid V kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hMand := (strictOk_parts_e2e hStrict).1
  have hPtr := (strictOk_parts_e2e hStrict).2
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact ⟨⟨certV.toModulesArtifact l.prepared hentries⟩,
    compiled_ixvm_aggr_pcd_depth_bits_123_withCap V (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids)
      (bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq hMand hPtr)
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀⟩

/-- **Direct Driver-Certified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` PCD Headline
(Default `2^39`, `strictOk = true`, directly over standard `VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_e2e_bits_123_strict (V : Type w) [Ix.Kernel.SetTheory V]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValid V kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap V (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-! ## Section 5: Concrete `VSet.{u}` Consistency & Pure 3-Way `Check` + `CheckEnv` `no-False` Headlines -/

/-- **Concrete `VSet.{u}` Grand Unified Consistency & `no-False` (`Check` + `CheckEnv`)
123-Bit Depth-`d` PCD Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`:
- Every valid aggregation node yields the 19-shape `PinnedAcceptedAggrTree` / `AggrDerivation19` /
  `AggrNodeHolds`;
- Every valid kind-0 compiled-IxVM leaf establishes `IxVMVSetLeafConclusion hΩ dd` (model existence
  and consistency in `VSet.{u}` for self-contained `Check`/`CheckEnv`/`Binding`, AND pure 3-way
  run-hashed BLAKE3 collisions for any self-contained `False`-typed `Check` OR `CheckEnv` claim,
  with ZERO `ModelAdviceRemapsAddr` escape);
- `Pr[root accepted ∧ CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (root r.1) d l]
   ≤ work / 2^123 + ∑ k : Fin d, κ k Q`. -/
theorem compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, htree, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hAggrBr,
    fun l n hval hVmN => compiledIxVMLeafValidVSet_of_valid hΩ (hLeafV l n hval hVmN),
    hG, hVm, ?_⟩
  exact (prob_mono (fun r l ⟨hacc, hF⟩ => ⟨hacc, compiledIxVMConsumerFails_of_VSet hΩ hF⟩) _ _).trans
    hprob

/-- **Concrete `VSet.{u}` Grand Unified Consistency & `no-False` (`Check` + `CheckEnv`)
123-Bit Depth-`d` PCD Headline (Default `2^39`, `strictOk = true`, over standard `VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-! ## Section 6: Concrete-`κ` and Fixed-Budget (`2^60` / `2^80`) Corollaries -/

/-- **Concrete-`κ` Depth-`d` Arithmetic Corollary (`≤ (1 + d) · work / 2^123` + `2^60` / `2^80`):**
Under `∀ k : Fin d, κ k Q ≤ work / 2^124`, the total depth-`d` failure probability is at most
`(1 + d) * (work / 2^123)`, specializing to `≤ (1 + d) / 2^63` at `work ≤ 2^60` and
`≤ (1 + d) / 2^43` at `work ≤ 2^80`. -/
theorem compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 {p work : ℝ} {d : ℕ} {κ : ℕ → ℕ → ℝ} {Q : ℕ}
    (hp : p ≤ work / 2 ^ 123 + ∑ k : Fin d, κ k Q)
    (hκ : ∀ k : Fin d, κ k Q ≤ work / 2 ^ 124)
    (hwork : 0 ≤ work) :
    p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
    (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
    (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) :=
  compiled_aggr_pcd_depth_concrete_kappa_123 hp hκ hwork

/-- **End-to-End Concrete-`κ` + Fixed-Budget Driver-Certified `VSet.{u}` Corollary (`rowCap ≤ 2^39`):**
Packages `compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap` directly
with `∀ k : Fin d, κ k Q ≤ work / 2^124`, concluding `≤ (1 + d) * (work / 2^123)`,
`work ≤ 2^60 → ≤ (1 + d) / 2^63`, and `work ≤ 2^80 → ≤ (1 + d) / 2^43`. -/
theorem compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work hκ
  obtain ⟨Valid, ch, hV, -, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hLeafV, hG, hVm, ?_⟩
  exact compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 hprob hκ (Nat.cast_nonneg _)

/-- **End-to-End Concrete-`κ` + Fixed-Budget Driver-Certified `VSet.{u}` Corollary (`2^39`):**
Default `rowCap = 2^39` specialization over standard `VmChildStatement`. -/
theorem compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-! ## Section 7: Canonical-Decoder 19-Shape Instantiation (ZERO Global BLAKE3 Injectivity) -/

/-- **Canonical-Decoder Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d`
Headline (`CertifiedIxVMLinkedBelow`, parametric `rowCap ≤ 2^39`, ZERO global BLAKE3 injectivity,
ZERO handwritten `IxVMLink`):**
Instantiates the 19-shape tree with `AggregateSpec.canonicalAggrDecodersOn tbl` so any finite
preimage table `tbl` covering `t` yields either a concrete `Blake3CollisionWitness tbl` or the full
`AggregateRootAccepted`, `PinnedAcceptedAggrTree`, `AggrDerivation19`, and `AggrNodeHolds`. -/
theorem compiled_ixvm_aggr_canonical_bits_123_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hLeaf : ∀ (a : Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl →
      AggregateSpec.AggrTreeLeafProps sem batchClaim (digest32OfDigest8 a) tbl
        (AggregateSpec.canonicalAggrDecodersOn tbl))
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat} {frontV : Front} {idxF : Nat}
    (cV : CertifiedIxVMLinkedBelow frontV idxF (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly cV.P4)
      cV.shape cV.sched cV.linked.bigNatPlan ptrSlope ptrSlack)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf cV.linked.prepared.environment.source cV.publicEntry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf cV.linked.prepared.environment.source cV.publicEntry groupsV = .ok ⟨idV, certV⟩)
    (hexV : cV.linked.prepared.environment.source.exportExecution [cV.publicEntry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap cV.minFuel
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        cV.bindSlope cV.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlope rowCap)
        0 = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
      ∃ w : AggregatePure.AggrStepWitness,
        CompiledAggrStepWitness sourceA entryA a b w ∧
        ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
          t.rootStep = w →
          AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
          AggregateSpec.AggrTreeCovered tbl t →
          AggregateSpec.AllTreeChildrenPinnedAdmissible t →
          AggregateSpec.Blake3CollisionWitness tbl ∨
          (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
           Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
           _root_.Aggr.AggrDerivation19 sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
           _root_.Aggr.AggrNodeHolds sem
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.Blake3CollisionWitness tbl ∨
                  (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                   Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
                   _root_.Aggr.AggrDerivation19 sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
                   _root_.Aggr.AggrNodeHolds sem
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValid V kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  obtain ⟨hpinF, hclV, hchkV, hverA, hverV, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_aggr_pcd_depth_bits_123_withCap V (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA cV hbud hbV hexV hkV hsV hdecV hfixedV hrootV hpinV
      hDepthCap hHfuel s₀
  refine ⟨hpinF, hclV, hchkV, hverA, hverV, ?_, vA, hvA, vV, hvV, ?_⟩
  · intro a b bytes hbatch
    obtain ⟨w, hw, hbr⟩ := htree hbatch
    refine ⟨w, hw, fun t tbl hroot hsub hcov hadm => ?_⟩
    rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
    · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
        t hroot hsub hcov hadm)
    · exact Or.inl hCol
  · intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
    obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
      hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
    refine ⟨Valid, ch, hV, ?_, hLeafV, hG, hVm, hprob⟩
    intro l n hval hAggr
    obtain ⟨a, b, w, hw, hexec, hbr⟩ := hAggrBr l n hval hAggr
    refine ⟨a, b, w, hw, hexec, fun t tbl hroot hsub hcov hadm => ?_⟩
    rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
    · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
        t hroot hsub hcov hadm)
    · exact Or.inl hCol

/-- **Canonical-Decoder Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d`
Headline (Default `2^39`, directly over standard `VmChildStatement`).** -/
theorem compiled_ixvm_aggr_canonical_bits_123 (V : Type w) [Ix.Kernel.SetTheory V]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hLeaf : ∀ (a : Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl →
      AggregateSpec.AggrTreeLeafProps sem batchClaim (digest32OfDigest8 a) tbl
        (AggregateSpec.canonicalAggrDecodersOn tbl))
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {frontV : Front} {idxF : Nat}
    (cV : CertifiedIxVMLinkedBelow frontV idxF (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly cV.P4)
      cV.shape cV.sched cV.linked.bigNatPlan ptrSlope ptrSlack)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf cV.linked.prepared.environment.source cV.publicEntry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf cV.linked.prepared.environment.source cV.publicEntry groupsV = .ok ⟨idV, certV⟩)
    (hexV : cV.linked.prepared.environment.source.exportExecution [cV.publicEntry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) cV.minFuel
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        cV.bindSlope cV.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlope (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
      ∃ w : AggregatePure.AggrStepWitness,
        CompiledAggrStepWitness sourceA entryA a b w ∧
        ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
          t.rootStep = w →
          AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
          AggregateSpec.AggrTreeCovered tbl t →
          AggregateSpec.AllTreeChildrenPinnedAdmissible t →
          AggregateSpec.Blake3CollisionWitness tbl ∨
          (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
           Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
           _root_.Aggr.AggrDerivation19 sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
           _root_.Aggr.AggrNodeHolds sem
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.Blake3CollisionWitness tbl ∨
                  (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                   Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
                   _root_.Aggr.AggrDerivation19 sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
                   _root_.Aggr.AggrNodeHolds sem
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValid V kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_aggr_canonical_bits_123_withCap V (sem := sem) (batchClaim := batchClaim) hLeaf
      hdecA hchkA hsA linkA unitA hEntryA cV hbud hbV hexV hkV hsV hdecV hfixedV hrootV hpinV
      hDepthCap hHfuel s₀

/-- **Ultimate Driver-Certified Canonical-Decoder Concrete-`VSet.{u}` 123-Bit Depth-`d` PCD
Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Combines in ONE theorem:
- Direct `Driver.frontCertified` + `Driver.linkTypedWithEnv` + `strictOk = true` +
  `CertifiedBindings23Cert` + `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`
  (ZERO `hDepth`, ZERO `hbud`, ZERO `hentries`, ZERO `hEntryTransfer`, ZERO handwritten `IxVMLink`);
- Canonical lossless 19-shape decoders `AggregateSpec.canonicalAggrDecodersOn tbl` with ZERO global
  BLAKE3 injectivity (`Blake3CollisionWitness tbl ∨ (AggregateRootAccepted ∧ PinnedAcceptedAggrTree
  ∧ AggrDerivation19 ∧ AggrNodeHolds)`);
- Concrete `VSet.{u}` consistency & pure 3-way run-hashed `Check` + `CheckEnv` `no-False`
  (`IxVMVSetLeafConclusion hΩ` + `CompiledIxVMVSetConsumerFails hΩ`) at `≤ work / 2^123 + ∑ κ`. -/
theorem compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hLeaf : ∀ (a : Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl →
      AggregateSpec.AggrTreeLeafProps sem batchClaim (digest32OfDigest8 a) tbl
        (AggregateSpec.canonicalAggrDecodersOn tbl))
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
      ∃ w : AggregatePure.AggrStepWitness,
        CompiledAggrStepWitness sourceA entryA a b w ∧
        ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
          t.rootStep = w →
          AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
          AggregateSpec.AggrTreeCovered tbl t →
          AggregateSpec.AllTreeChildrenPinnedAdmissible t →
          AggregateSpec.Blake3CollisionWitness tbl ∨
          (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
           Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
           _root_.Aggr.AggrDerivation19 sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
           _root_.Aggr.AggrNodeHolds sem
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.Blake3CollisionWitness tbl ∨
                  (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                   Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
                   _root_.Aggr.AggrDerivation19 sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
                   _root_.Aggr.AggrNodeHolds sem
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  obtain ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, ?_, vA, hvA, vV, hvV, ?_⟩
  · intro a b bytes hbatch
    obtain ⟨w, hw, hbr⟩ := htree hbatch
    refine ⟨w, hw, fun t tbl hroot hsub hcov hadm => ?_⟩
    rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
    · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
        t hroot hsub hcov hadm)
    · exact Or.inl hCol
  · intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
    obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
      hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
    refine ⟨Valid, ch, hV, ?_, hLeafV, hG, hVm, hprob⟩
    intro l n hval hAggr
    obtain ⟨a, b, w, hw, hexec, hbr⟩ := hAggrBr l n hval hAggr
    refine ⟨a, b, w, hw, hexec, fun t tbl hroot hsub hcov hadm => ?_⟩
    rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
    · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
        t hroot hsub hcov hadm)
    · exact Or.inl hCol

/-- **Ultimate Driver-Certified Canonical-Decoder Concrete-`VSet.{u}` 123-Bit Depth-`d` PCD
Headline (Default `2^39`, `strictOk = true`, over standard `VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hLeaf : ∀ (a : Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl →
      AggregateSpec.AggrTreeLeafProps sem batchClaim (digest32OfDigest8 a) tbl
        (AggregateSpec.canonicalAggrDecodersOn tbl))
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
      ∃ w : AggregatePure.AggrStepWitness,
        CompiledAggrStepWitness sourceA entryA a b w ∧
        ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
          t.rootStep = w →
          AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
          AggregateSpec.AggrTreeCovered tbl t →
          AggregateSpec.AllTreeChildrenPinnedAdmissible t →
          AggregateSpec.Blake3CollisionWitness tbl ∨
          (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
           Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
           _root_.Aggr.AggrDerivation19 sem batchClaim
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
           _root_.Aggr.AggrNodeHolds sem
             ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ (t : AggregatePure.AggrTreeWitness) (tbl : List ByteArray),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.Blake3CollisionWitness tbl ∨
                  (AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                   Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) ∧
                   _root_.Aggr.AggrDerivation19 sem batchClaim
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)) ∧
                   _root_.Aggr.AggrNodeHolds sem
                     ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b)))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) hLeaf
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-! ## Section 8a: Track 6 Part A — Full Two-Run (`Binding + Check` & `Binding + CheckEnv`) & Two-Run `no-False` Events -/

/-- **Full concrete `VSet.{u}` leaf conclusion (`IxVMVSetFullLeafConclusion`):**
extends `IxVMVSetLeafConclusion hΩ d8` by also recording the full unconditional
`IxVMNoFalseCheckEnvRunCollision` conclusion for any self-contained `False`-typed `CheckEnv`
claim (`IsFalseCheckEnvClaimFor`). Keeps `IxVMVSetLeafConclusion` untouched for backwards
compatibility. -/
def IxVMVSetFullLeafConclusion (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) (d8 : Digest8) : Prop :=
  IxVMVSetLeafConclusion hΩ d8 ∧
  (∀ (refClaim refRoleBytes refConstBytes : ByteArray) (rt : WRoleTable) (falseAddr : DigestWords),
    IsFalseCheckEnvClaimFor d8 refClaim refRoleBytes refConstBytes rt falseAddr →
      IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision d8 refClaim refRoleBytes refConstBytes)

/-- Upgrade `IxVMCompiledConclusion VSet.{u} d8` directly to `IxVMVSetFullLeafConclusion hΩ d8`. -/
theorem ixvmVSetFullLeafConclusion_of_compiledConclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {d8 : Digest8}
    (hConc : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d8) :
    IxVMVSetFullLeafConclusion hΩ d8 :=
  ⟨ixvmVSetLeafConclusion_of_compiledConclusion hΩ hConc, fun _ _ _ _ _ hF =>
    IxCCAiur.IxVM.CompiledChain.ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hF⟩

/-- **Full concrete `VSet.{u}` compiled-IxVM leaf validity predicate:**
every kind-0 node (`IsVmNode kA kV n`) carrying `ClaimsFor idxV dd n.2.1` establishes
`IxVMVSetFullLeafConclusion hΩ dd`. -/
def CompiledIxVMLeafValidFullVSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxV : ℕ) (n : ByteNode) : Prop :=
  IsVmNode kA kV n → ∀ dd : Digest8, ClaimsFor idxV dd n.2.1 → IxVMVSetFullLeafConclusion hΩ dd

/-- Upgrade `CompiledIxVMLeafValid VSet.{u}` directly to `CompiledIxVMLeafValidFullVSet hΩ`. -/
theorem compiledIxVMLeafValidFullVSet_of_valid (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {n : ByteNode}
    (h : @CompiledIxVMLeafValid.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) kA kV idxV n) :
    CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n :=
  fun hVm dd hcl => ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (h hVm dd hcl)

/-- **Full concrete `VSet.{u}` two-run conclusion (`IxVMVSetFullTwoRunConclusion`):**
combines on `(dB, dA)` (`Binding` run `dB`, typing run `dA`):
1. `IxVMTwoRunConclusion VSet.{u} dA dB` (`Binding + Check` composed model + role-table agreement +
   `PrimEqnEnv` + `EnvExt` transport),
2. `IxVMTwoRunCheckEnvConclusion VSet.{u} dA dB` (`Binding + CheckEnv` composed model + role-table
   agreement + `PrimEqnEnv` + `EnvExt`/`EnvExtThmBlind` transport + non-empty seed tree),
3. `IxVMNoFalseBindingAndCheckCollision VSet.{u} dB dA` (two-run `Binding + Check` `no-False`
   modulo pure 3-way run-hashed BLAKE3 collision), AND
4. `IxVMNoFalseBindingAndCheckEnvCollision VSet.{u} dB dA` (two-run `Binding + CheckEnv` `no-False`
   modulo pure 3-way run-hashed BLAKE3 collision). -/
def IxVMVSetFullTwoRunConclusion (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (dA dB : Digest8) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB ∧
  IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet.{u} dA dB ∧
  (∀ (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
      (rt : WRoleTable) (falseAddr : DigestWords),
    IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA
      refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr →
    IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet.{u} dB dA
      refClaimB refClaimT refRoleBytes refConstBytes rt) ∧
  (∀ (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
      (rt : WRoleTable) (falseAddr : DigestWords),
    IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA
      refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr →
    IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet.{u} dB dA
      refClaimB refClaimT refRoleBytes refConstBytes rt)

/-- Compose any two accepted compiled `VSet.{u}` leaf conclusions (`hB` on `dB`, `hA` on `dA`) into
`IxVMVSetFullTwoRunConclusion hΩ dA dB`. -/
theorem ixvmVSetFullTwoRunConclusion_of_conclusions
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {dA dB : Digest8}
    (hB : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dB)
    (hA : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA) :
    IxVMVSetFullTwoRunConclusion hΩ dA dB := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hTwo : IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB :=
    ixvmTwoRunConclusion_of_conclusions Ix.Kernel.VSet.{u} hB hA
  have hCheckEnv : IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet.{u} dA dB :=
    IxCCAiur.IxVM.CompiledChain.ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hB hA
  exact ⟨hTwo, hCheckEnv,
    fun _ _ _ _ _ _ hF =>
      IxCCAiur.IxVM.CompiledChain.ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hF,
    fun _ _ _ _ _ _ hFCE =>
      IxCCAiur.IxVM.CompiledChain.ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hCheckEnv hFCE⟩

/-- **Full concrete `VSet.{u}` compiled-IxVM depth-`d` failure event (`CompiledIxVMVSetFullConsumerFails`):**
extends `CompiledIxVMVSetConsumerFails` (kept untouched for backwards compatibility) so that every
pair `(nB, nA)` of kind-0 leaves at depth `≤ d` also enforces `IxVMVSetFullTwoRunConclusion`
(`IxVMTwoRunConclusion`, `IxVMTwoRunCheckEnvConclusion`, `IxVMNoFalseBindingAndCheckCollision`, AND
`IxVMNoFalseBindingAndCheckEnvCollision`) and every leaf enforces `IxVMVSetFullLeafConclusion`. -/
def CompiledIxVMVSetFullConsumerFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxV : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  (∃ (p : List ℕ) (n : ByteNode) (dd : Digest8), p.length ≤ d ∧
      nodeAt children l n₀ p = some n ∧ IsVmNode kA kV n ∧ ClaimsFor idxV dd n.2.1 ∧
      ¬ IxVMVSetFullLeafConclusion hΩ dd) ∨
    (∃ (pB pA : List ℕ) (nB nA : ByteNode) (dB dA : Digest8),
      pB.length ≤ d ∧ nodeAt children l n₀ pB = some nB ∧ IsVmNode kA kV nB ∧
      ClaimsFor idxV dB nB.2.1 ∧
      pA.length ≤ d ∧ nodeAt children l n₀ pA = some nA ∧ IsVmNode kA kV nA ∧
      ClaimsFor idxV dA nA.2.1 ∧
      ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)

/-- Any `CompiledIxVMVSetFullConsumerFails` event reduces deterministically to
`CompiledIxVMConsumerFails VSet.{u}`. -/
theorem compiledIxVMConsumerFails_of_fullVSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {children : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (h : CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV children n₀ d l) :
    @CompiledIxVMConsumerFails.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) kA kV idxV children n₀ d l := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  rcases h with ⟨p, n, dd, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hpB, hnB, hVB, hclB, hpA, hnA, hVA, hclA, hnot⟩
  · exact Or.inl ⟨p, n, dd, hp, hn, hV, hcl, fun hConc =>
      hnot (ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ hConc)⟩
  · exact Or.inr ⟨pB, pA, nB, nA, dB, dA, hpB, hnB, hVB, hclB, hpA, hnA, hVA, hclA, fun hTwo =>
      hnot (ixvmVSetFullTwoRunConclusion_of_conclusions hΩ hTwo.1 hTwo.2.1)⟩

/-- `CompiledIxVMVSetFullConsumerFails` strictly strengthens `CompiledIxVMVSetConsumerFails`. -/
theorem compiledIxVMVSetConsumerFails_imp_full (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {children : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (h : CompiledIxVMVSetConsumerFails hΩ kA kV idxV children n₀ d l) :
    CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV children n₀ d l := by
  rcases h with ⟨p, n, dd, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hpB, hnB, hVB, hclB, hpA, hnA, hVA, hclA, hnot⟩
  · exact Or.inl ⟨p, n, dd, hp, hn, hV, hcl, fun hFull => hnot hFull.1⟩
  · exact Or.inr ⟨pB, pA, nB, nA, dB, dA, hpB, hnB, hVB, hclB, hpA, hnA, hVA, hclA,
      fun hFull => hnot hFull.1⟩

/-- **Track 6 Part A Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Full `VSet.{u}` two-run (`Binding + Check` & `Binding + CheckEnv`) consistency and single/two-run
`no-False` (`Check`, `CheckEnv`, `Binding + Check`, and `Binding + CheckEnv`) in 123-bit depth-`d`
PCD over `CompiledIxVMVSetFullConsumerFails` (`≤ work / 2^123 + ∑ k : Fin d, κ k Q`). -/
theorem compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, htree, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hAggrBr,
    fun l n hval hVmN => compiledIxVMLeafValidFullVSet_of_valid hΩ (hLeafV l n hval hVmN),
    hG, hVm, ?_⟩
  exact (prob_mono (fun r l ⟨hacc, hF⟩ => ⟨hacc, compiledIxVMConsumerFails_of_fullVSet hΩ hF⟩) _ _).trans
    hprob

/-- **Track 6 Part A Headline (Default `2^39`, `strictOk = true`, over standard `VmChildStatement`):**
Full `VSet.{u}` two-run (`Binding + Check` & `Binding + CheckEnv`) consistency and single/two-run
`no-False` in 123-bit depth-`d` PCD. -/
theorem compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for Track 6 Part A (`rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_aggr_full_VSet_concrete_kappa_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work hκ
  obtain ⟨Valid, ch, hV, -, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hLeafV, hG, hVm, ?_⟩
  exact compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 hprob hκ (Nat.cast_nonneg _)

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for Track 6 Part A (`2^39`):** -/
theorem compiled_ixvm_driver_aggr_full_VSet_concrete_kappa_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_full_VSet_concrete_kappa_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-! ## Section 8b: Track 6 Part B — Concrete `CompiledLeaf` Instantiation & Sharded Multi-Leaf `PartitionGlue` Gluing -/

section Track6PartB

/-! ### B1: Wire/Claim Extraction Helpers from `Ix.Claim.de` and `IxCCAiur.IxVM.verify = 1` -/

private theorem getU8_ok_bytes_b {s s' : Ixon.GetState} {b : UInt8}
    (h : Ixon.getU8 s = .ok b s') :
    Ixon.Verify.TagN.Consumed s s' [b].toByteArray ∧ s'.idx ≤ s.bytes.size ∧ s'.bytes = s.bytes := by
  obtain ⟨hc, _⟩ := Ixon.Verify.TagN.getU8_ok h
  have hlt : s.idx < s.bytes.size := by
    unfold Ixon.getU8 at h
    change EStateM.bind EStateM.get _ s = _ at h
    simp only [EStateM.bind, EStateM.get] at h
    split at h
    · assumption
    · cases h
  obtain ⟨rfl, hex⟩ := hc
  exact ⟨⟨rfl, hex⟩, by simp only [List.size_toByteArray, List.length_cons, List.length_nil]; omega, rfl⟩

private theorem getBytes_ok_size_b {n : Nat} {s s' : Ixon.GetState} {chunk : ByteArray}
    (h : Ixon.getBytes n s = .ok chunk s') :
    chunk.size = n := by
  unfold Ixon.getBytes at h
  change EStateM.bind EStateM.get _ s = _ at h
  simp only [EStateM.bind, EStateM.get] at h
  split at h
  · rename_i hle
    change EStateM.Result.ok _ _ = _ at h
    cases h
    have h1 : (s.bytes.extract s.idx (s.idx + n)).size = min (s.idx + n) s.bytes.size - s.idx := by simp
    omega
  · cases h

private theorem getAddr_ok_size_b {s s' : Ixon.GetState} {a : _root_.Address}
    (h : (Ixon.Serialize.get : Ixon.GetM _root_.Address) s = .ok a s') :
    a.hash.size = 32 := by
  change (_root_.Address.mk <$> Ixon.getBytes 32) s = .ok a s' at h
  rw [map_eq_pure_bind] at h
  obtain ⟨chunk, s1, hgb, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv hp
  exact getBytes_ok_size_b hgb

private theorem getScope_ok_inv_b {v : UInt64} {s s' : Ixon.GetState} {val : UInt8}
    (h : Ix.Claim.getScope v s = .ok val s') :
    Ixon.Verify.TagN.Consumed s s' ([4].toByteArray ++ [val].toByteArray) ∧
    s'.idx ≤ s.bytes.size ∧
    (val == Ix.Claim.validatorForVariant v ||
     (val == Ix.Claim.VALIDATOR_ERASED_LEAN_ASSUMED && Ix.Claim.variantMayAssume v) ||
     (val == Ix.Claim.VALIDATOR_ERASED_LEAN_CLASS && v == Ix.Claim.VARIANT_CHECK_ENV_CLAIM)) = true := by
  unfold Ix.Claim.getScope at h
  obtain ⟨fmt, t1, hfmt, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
  obtain ⟨hc1, _, hb1⟩ := getU8_ok_bytes_b hfmt
  cases hfe : (fmt == Ixon.Env.OBJECT_FORMAT) with
  | false =>
    simp only [hfe, Bool.false_eq_true, ↓reduceIte] at h
    change EStateM.Result.error _ t1 = .ok val s' at h; cases h
  | true =>
    simp only [hfe, ↓reduceIte] at h
    have hf4 : fmt = 4 := eq_of_beq hfe
    subst hf4
    change (Ixon.getU8 >>= _) t1 = .ok val s' at h
    obtain ⟨found, t2, hfound, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
    obtain ⟨hc2, ht2le, _⟩ := getU8_ok_bytes_b hfound
    have ht2le1 : t2.idx ≤ s.bytes.size := hb1 ▸ ht2le
    split at h
    · rename_i h1
      obtain ⟨rfl, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv h
      exact ⟨hc1.trans hc2, ht2le1, by simp [h1]⟩
    · split at h
      · rename_i h2
        obtain ⟨rfl, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv h
        exact ⟨hc1.trans hc2, ht2le1, by simp [h2]⟩
      · split at h
        · rename_i h3
          obtain ⟨rfl, rfl⟩ := Ixon.Verify.TagN.pure_ok_inv h
          exact ⟨hc1.trans hc2, ht2le1, by simp [h3]⟩
        · split at h <;> first
          | (change EStateM.Result.error _ t2 = .ok val s' at h; cases h)
          | (split at h <;> first
            | (change EStateM.Result.error _ t2 = .ok val s' at h; cases h)
            | (split at h <;> first
              | (change EStateM.Result.error _ t2 = .ok val s' at h; cases h)
              | (split at h <;>
                (change EStateM.Result.error _ t2 = .ok val s' at h; cases h))))

private theorem getPayload_variant_of_claim_b {v : UInt64} {val : UInt8} {s s' : Ixon.GetState}
    {c : Ix.Claim} (h : Ix.Claim.getPayload v val s = .ok c s') :
    v = Ix.Claim.variantOf c := by
  unfold Ix.Claim.getPayload at h
  split at h
  · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
    obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
    obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
    obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
    obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
    exact eq_of_beq hv
  · split at h
    · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
      obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
      obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
      obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
      exact eq_of_beq hv
    · split at h
      · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
        obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
        obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
        obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
        exact eq_of_beq hv
      · split at h
        · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
          obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
          obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
          obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
          exact eq_of_beq hv
        · split at h
          · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
            obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
            obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
            exact eq_of_beq hv
          · split at h
            · rename_i hv; obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
              obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
              exact eq_of_beq hv
            · split at h
              · rename_i hv; obtain ⟨_, _, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv h
                obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
                obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
                exact eq_of_beq hv
              · split at h
                · rename_i hv; obtain ⟨_, _, _, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
                  obtain ⟨rfl, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
                  exact eq_of_beq hv
                · exact (Ixon.Verify.TagN.throw_ok_false h).elim

private theorem claimDe_head_wire_inv {bytes : ByteArray} {c : Ix.Claim}
    (h : Ix.Claim.de bytes = .ok c) :
    let hdr := IxCCAiur.IxVM.Wire.parseClaimHeader (IxCCAiur.IxVM.Wire.byteListOfByteArray bytes)
    (∀ spec b, c = .binding spec b →
      hdr.ok = true ∧ hdr.kind = .binding ∧ hdr.validator = 3 ∧ b.hash.size = 32) ∧
    (∀ ctx tgt asm, c = .check ctx tgt asm →
      hdr.ok = true ∧ hdr.kind = .check ∧ (hdr.validator = 3 ∨ hdr.validator = 4)) ∧
    (∀ ctx root asm, c = .checkEnv ctx root asm →
      hdr.ok = true ∧ hdr.kind = .checkEnv ∧
        (hdr.validator = 3 ∨ hdr.validator = 4 ∨ hdr.validator = 5)) := by
  unfold Ix.Claim.de Ixon.runGetExact at h
  cases hrun : Ix.Claim.get.run { idx := 0, bytes } with
  | error _ _ => rw [hrun] at h; cases h
  | ok a s3 =>
    rw [hrun] at h
    dsimp only at h
    split at h
    · injection h with ha; subst a
      change Ix.Claim.get { idx := 0, bytes } = .ok c s3 at hrun
      unfold Ix.Claim.get at hrun
      obtain ⟨tag, s1, htag, hrun⟩ := Ixon.Verify.TagN.bind_ok_inv hrun
      cases hne : (tag.flag != Ix.Claim.FLAG_CLAIM) with
      | true =>
        simp only [hne, ↓reduceIte] at hrun
        change EStateM.Result.error _ s1 = .ok c s3 at hrun; cases hrun
      | false =>
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hrun
        have hfl : tag.flag = Ix.Claim.FLAG_CLAIM := by
          cases hf : (tag.flag == Ix.Claim.FLAG_CLAIM) with
          | true => exact eq_of_beq hf
          | false => unfold bne at hne; rw [hf] at hne; cases hne
        cases hret : (tag.value == Ix.Claim.VARIANT_RESOURCE_CLAIM_RETIRED) with
        | true =>
          simp only [hret, ↓reduceIte] at hrun
          change EStateM.Result.error _ s1 = .ok c s3 at hrun; cases hrun
        | false =>
          simp only [hret, Bool.false_eq_true, ↓reduceIte] at hrun
          change (Ix.Claim.getScope tag.value >>= fun validator =>
            Ix.Claim.getPayload tag.value validator) s1 = .ok c s3 at hrun
          obtain ⟨val, s2, hsc, hpay⟩ := Ixon.Verify.TagN.bind_ok_inv hrun
          obtain ⟨hcTag, _⟩ := Ixon.Verify.TagN.getTagN_consumed 4 (Or.inr (Or.inr rfl)) htag
          obtain ⟨hcS, hs2le, hvalOk⟩ := getScope_ok_inv_b hsc
          have hv := getPayload_variant_of_claim_b hpay
          have hs1b : s1.bytes = bytes := by obtain ⟨rfl, _⟩ := hcTag; rfl
          have hcAll := hcTag.trans hcS
          let pfx := Ixon.Verify.Codec.tagNBytes 4 tag.flag tag.value ++
            ([4].toByteArray ++ [val].toByteArray)
          have hSplit : bytes = pfx ++ bytes.extract s2.idx bytes.size := by
            have hs2idx : s2.idx = 0 + pfx.size := congrArg Ixon.GetState.idx hcAll.1
            have hexAll : bytes.extract 0 (0 + pfx.size) = pfx := hcAll.2
            have hle' : 0 + pfx.size ≤ bytes.size := by
              rw [← hs1b, ← hs2idx]; exact hs2le
            calc bytes
                = bytes.extract 0 bytes.size := (ByteArray.extract_zero_size (b := bytes)).symm
              _ = bytes.extract 0 (0 + pfx.size) ++ bytes.extract (0 + pfx.size) bytes.size :=
                    ByteArray.extract_eq_extract_append_extract (0 + pfx.size) (Nat.zero_le _) hle'
              _ = pfx ++ bytes.extract s2.idx bytes.size := by rw [hexAll, hs2idx]
          have hRest : IxCCAiur.IxVM.Wire.byteListOfByteArray bytes =
              IxCCAiur.IxVM.Wire.byteListAppend
                (IxCCAiur.IxVM.Wire.byteListOfByteArray
                  (Ixon.Verify.Codec.tagNBytes 4 tag.flag tag.value))
                (.cons 4 (.cons val.toNat
                  (IxCCAiur.IxVM.Wire.byteListOfByteArray (bytes.extract s2.idx bytes.size)))) := by
            conv_lhs => rw [hSplit]
            dsimp only [pfx]
            rw [ByteArray.append_assoc,
              IxCCAiur.IxVM.WireLift.byteListOfByteArray_append,
              IxCCAiur.IxVM.WireLift.byteListOfByteArray_append,
              IxCCAiur.IxVM.WireLift.byteListOfByteArray_append,
              IxCCAiur.IxVM.WireLift.byteListOfByteArray_singleton,
              IxCCAiur.IxVM.WireLift.byteListOfByteArray_singleton]
            rfl
          refine ⟨?_, ?_, ?_⟩
          · intro spec b hc; subst hc
            dsimp only [Ix.Claim.variantOf, Ix.Claim.VARIANT_BINDING_CLAIM] at hv
            rw [hv] at hvalOk hRest
            rw [hfl] at hRest
            have hval3 : val = 3 := by
              rw [show Ix.Claim.validatorForVariant 10 = 3 by decide,
                show Ix.Claim.variantMayAssume 10 = false by decide,
                show ((10 : UInt64) == Ix.Claim.VARIANT_CHECK_ENV_CLAIM) = false by decide] at hvalOk
              simp only [Bool.and_false, Bool.or_false, beq_iff_eq] at hvalOk
              exact hvalOk
            subst hval3
            have hpay10 := hpay
            rw [hv] at hpay10
            unfold Ix.Claim.getPayload at hpay10
            simp only [Ix.Claim.VARIANT_EVAL_CLAIM, Ix.Claim.VARIANT_CHECK_CLAIM,
              Ix.Claim.VARIANT_CHECK_ENV_CLAIM, Ix.Claim.VARIANT_REVEAL_CLAIM,
              Ix.Claim.VARIANT_CONTAINS_CLAIM, Ix.Claim.VARIANT_CATALOG_CLAIM,
              Ix.Claim.VARIANT_BINDING_CLAIM,
              show ((10 : UInt64) == 3) = false by decide, show ((10 : UInt64) == 4) = false by decide,
              show ((10 : UInt64) == 5) = false by decide, show ((10 : UInt64) == 6) = false by decide,
              show ((10 : UInt64) == 7) = false by decide, show ((10 : UInt64) == 8) = false by decide,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hpay10
            obtain ⟨aSp, t1, _, h⟩ := Ixon.Verify.TagN.bind_ok_inv hpay10
            obtain ⟨aBd, t2, haBd, hp⟩ := Ixon.Verify.TagN.bind_ok_inv h
            obtain ⟨hcEq, _⟩ := Ixon.Verify.TagN.pure_ok_inv hp
            injection hcEq with _ hBEq
            have hsz : b.hash.size = 32 := hBEq ▸ getAddr_ok_size_b haBd
            have htag10 : Ixon.Verify.Codec.tagNBytes 4 Ix.Claim.FLAG_CLAIM 10 =
                [232].toByteArray ++ [2].toByteArray := by
              unfold Ixon.Verify.Codec.tagNBytes; dsimp only
              rw [ite_eq_right (by decide), ite_eq_left (by decide)]; rfl
            rw [htag10, IxCCAiur.IxVM.WireLift.byteListOfByteArray_append,
              IxCCAiur.IxVM.WireLift.byteListOfByteArray_singleton,
              IxCCAiur.IxVM.WireLift.byteListOfByteArray_singleton] at hRest
            rw [hRest]
            exact ⟨rfl, rfl, rfl, hsz⟩
          · intro ctx tgt asm hc; subst hc
            dsimp only [Ix.Claim.variantOf, Ix.Claim.VARIANT_CHECK_CLAIM] at hv
            rw [hv] at hvalOk hRest
            rw [hfl] at hRest
            have hval34 : val = 3 ∨ val = 4 := by
              rw [show Ix.Claim.validatorForVariant 4 = 3 by decide,
                show Ix.Claim.variantMayAssume 4 = true by decide,
                show ((4 : UInt64) == Ix.Claim.VARIANT_CHECK_ENV_CLAIM) = false by decide] at hvalOk
              simp only [Ix.Claim.VALIDATOR_ERASED_LEAN_ASSUMED, Bool.and_true, Bool.and_false,
                Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hvalOk
              exact hvalOk
            have htag4 : Ixon.Verify.Codec.tagNBytes 4 Ix.Claim.FLAG_CLAIM 4 = [228].toByteArray := by
              unfold Ixon.Verify.Codec.tagNBytes; dsimp only
              rw [ite_eq_left (by decide)]; rfl
            rw [htag4, IxCCAiur.IxVM.WireLift.byteListOfByteArray_singleton] at hRest
            rw [hRest]
            refine ⟨rfl, rfl, ?_⟩
            rcases hval34 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
          · intro ctx root asm hc; subst hc
            dsimp only [Ix.Claim.variantOf, Ix.Claim.VARIANT_CHECK_ENV_CLAIM] at hv
            rw [hv] at hvalOk hRest
            rw [hfl] at hRest
            have hval345 : val = 3 ∨ val = 4 ∨ val = 5 := by
              rw [show Ix.Claim.validatorForVariant 5 = 3 by decide,
                show Ix.Claim.variantMayAssume 5 = true by decide,
                show ((5 : UInt64) == Ix.Claim.VARIANT_CHECK_ENV_CLAIM) = true by decide] at hvalOk
              simp only [Ix.Claim.VALIDATOR_ERASED_LEAN_ASSUMED, Ix.Claim.VALIDATOR_ERASED_LEAN_CLASS,
                Bool.and_true, Bool.or_eq_true, beq_iff_eq] at hvalOk
              rcases hvalOk with (h3 | h4) | h5
              · exact Or.inl h3
              · exact Or.inr (Or.inl h4)
              · exact Or.inr (Or.inr h5)
            have htag5 : Ixon.Verify.Codec.tagNBytes 4 Ix.Claim.FLAG_CLAIM 5 = [229].toByteArray := by
              unfold Ixon.Verify.Codec.tagNBytes; dsimp only
              rw [ite_eq_left (by decide)]; rfl
            rw [htag5, IxCCAiur.IxVM.WireLift.byteListOfByteArray_singleton] at hRest
            rw [hRest]
            refine ⟨rfl, rfl, ?_⟩
            rcases hval345 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
    · cases h

theorem claimDe_binding_b_size {bytes : ByteArray} {spec b : _root_.Address}
    (h : Ix.Claim.de bytes = .ok (.binding spec b)) :
    b.hash.size = 32 :=
  ((claimDe_head_wire_inv h).1 spec b rfl).2.2.2

private theorem verifyBindingStore_wire_ok {s : IxCCAiur.IxVM.Store} {val : Nat}
    {payload : IxCCAiur.IxVM.Wire.ByteList}
    (h : IxCCAiur.IxVM.verifyBindingStore s val payload = 1) :
    Nat.beq val 3 = true ∧
    (parseAddrWords payload).ok = true ∧
    IxCCAiur.IxVM.Wire.digestWordsEq (parseAddrWords payload).addr
      IxCCAiur.IxVM.Wire.specDigestWords = true ∧
    (parseAddrWords (parseAddrWords payload).rest).ok = true ∧
    (parseAddrWords (parseAddrWords payload).rest).rest = .nil := by
  unfold IxCCAiur.IxVM.verifyBindingStore at h
  cases hv : Nat.beq val 3 <;> rw [hv] at h <;> dsimp only at h
  · exact nomatch h
  · cases hsp : (parseAddrWords payload).ok &&
        IxCCAiur.IxVM.Wire.digestWordsEq (parseAddrWords payload).addr
          IxCCAiur.IxVM.Wire.specDigestWords <;> rw [hsp] at h <;> dsimp only at h
    · exact nomatch h
    · obtain ⟨hsp1, hsp2⟩ := (Bool.and_eq_true _ _).mp hsp
      cases hbd : (parseAddrWords (parseAddrWords payload).rest).ok <;>
        rw [hbd] at h <;> dsimp only at h
      · exact nomatch h
      · cases hrt : (parseAddrWords (parseAddrWords payload).rest).rest with
        | cons _ _ => rw [hrt] at h; exact nomatch h
        | nil => exact ⟨rfl, hsp1, hsp2, rfl, rfl⟩

private theorem prepareCheckStore_wire_ok {s : IxCCAiur.IxVM.Store} {val : Nat}
    {payload : IxCCAiur.IxVM.Wire.ByteList} {prep : IxCCAiur.IxVM.ClaimVerify.PreparedKernelClaim}
    (h : IxCCAiur.IxVM.prepareCheckStore s val payload = some prep) :
    IxCCAiur.IxVM.ClaimVerify.isCheckValidator val = true ∧
    (parseClaimContext payload).ok = true ∧
    (parseAddrWords (parseClaimContext payload).rest).ok = true ∧
    (IxCCAiur.IxVM.Wire.parseOptAddrWords
      (parseAddrWords (parseClaimContext payload).rest).rest).ok = true ∧
    IxCCAiur.IxVM.checkTrailingEvalRootStore s val
      (IxCCAiur.IxVM.Wire.parseOptAddrWords
        (parseAddrWords (parseClaimContext payload).rest).rest).rest = true := by
  unfold IxCCAiur.IxVM.prepareCheckStore at h
  cases his : IxCCAiur.IxVM.ClaimVerify.isCheckValidator val <;>
    rw [his] at h <;> dsimp only at h
  · exact nomatch h
  · cases hctx : (parseClaimContext payload).ok <;> rw [hctx] at h <;> dsimp only at h
    · exact nomatch h
    · cases htgt : (parseAddrWords (parseClaimContext payload).rest).ok <;>
        rw [htgt] at h <;> dsimp only at h
      · exact nomatch h
      · cases hasm : (IxCCAiur.IxVM.Wire.parseOptAddrWords
            (parseAddrWords (parseClaimContext payload).rest).rest).ok <;>
          rw [hasm] at h <;> dsimp only at h
        · exact nomatch h
        · cases htr : IxCCAiur.IxVM.checkTrailingEvalRootStore s val
              (IxCCAiur.IxVM.Wire.parseOptAddrWords
                (parseAddrWords (parseClaimContext payload).rest).rest).rest <;>
            rw [htr] at h <;> dsimp only at h
          · exact nomatch h
          · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem verifyCheckStore_wire_ok {s : IxCCAiur.IxVM.Store} {val : Nat}
    {payload : IxCCAiur.IxVM.Wire.ByteList}
    (h : IxCCAiur.IxVM.verifyCheckStore s val payload = 1) :
    IxCCAiur.IxVM.ClaimVerify.isCheckValidator val = true ∧
    (parseClaimContext payload).ok = true ∧
    (parseAddrWords (parseClaimContext payload).rest).ok = true ∧
    (IxCCAiur.IxVM.Wire.parseOptAddrWords
      (parseAddrWords (parseClaimContext payload).rest).rest).ok = true ∧
    IxCCAiur.IxVM.checkTrailingEvalRootStore s val
      (IxCCAiur.IxVM.Wire.parseOptAddrWords
        (parseAddrWords (parseClaimContext payload).rest).rest).rest = true := by
  unfold IxCCAiur.IxVM.verifyCheckStore at h
  cases hp : IxCCAiur.IxVM.prepareCheckStore s val payload with
  | none => rw [hp] at h; exact nomatch h
  | some prep => exact prepareCheckStore_wire_ok hp

private theorem prepareCheckEnvStore_wire_ok {s : IxCCAiur.IxVM.Store} {val : Nat}
    {payload : IxCCAiur.IxVM.Wire.ByteList} {prep : IxCCAiur.IxVM.ClaimVerify.PreparedKernelClaim}
    (h : IxCCAiur.IxVM.prepareCheckEnvStore s val payload = some prep) :
    IxCCAiur.IxVM.ClaimVerify.isCheckValidator val = true ∧
    (parseClaimContext payload).ok = true ∧
    (parseAddrWords (parseClaimContext payload).rest).ok = true ∧
    (IxCCAiur.IxVM.Wire.parseOptAddrWords
      (parseAddrWords (parseClaimContext payload).rest).rest).ok = true ∧
    IxCCAiur.IxVM.checkTrailingEvalRootStore s val
      (IxCCAiur.IxVM.Wire.parseOptAddrWords
        (parseAddrWords (parseClaimContext payload).rest).rest).rest = true := by
  unfold IxCCAiur.IxVM.prepareCheckEnvStore at h
  cases his : IxCCAiur.IxVM.ClaimVerify.isCheckValidator val <;>
    rw [his] at h <;> dsimp only at h
  · exact nomatch h
  · cases hctx : (parseClaimContext payload).ok <;> rw [hctx] at h <;> dsimp only at h
    · exact nomatch h
    · cases hrt : (parseAddrWords (parseClaimContext payload).rest).ok <;>
        rw [hrt] at h <;> dsimp only at h
      · exact nomatch h
      · cases hasm : (IxCCAiur.IxVM.Wire.parseOptAddrWords
            (parseAddrWords (parseClaimContext payload).rest).rest).ok <;>
          rw [hasm] at h <;> dsimp only at h
        · exact nomatch h
        · cases htr : IxCCAiur.IxVM.checkTrailingEvalRootStore s val
              (IxCCAiur.IxVM.Wire.parseOptAddrWords
                (parseAddrWords (parseClaimContext payload).rest).rest).rest <;>
            rw [htr] at h <;> dsimp only at h
          · exact nomatch h
          · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem verifyCheckEnvStore_wire_ok {s : IxCCAiur.IxVM.Store} {val : Nat}
    {payload : IxCCAiur.IxVM.Wire.ByteList}
    (h : IxCCAiur.IxVM.verifyCheckEnvStore s val payload = 1) :
    IxCCAiur.IxVM.ClaimVerify.isCheckValidator val = true ∧
    (parseClaimContext payload).ok = true ∧
    (parseAddrWords (parseClaimContext payload).rest).ok = true ∧
    (IxCCAiur.IxVM.Wire.parseOptAddrWords
      (parseAddrWords (parseClaimContext payload).rest).rest).ok = true ∧
    IxCCAiur.IxVM.checkTrailingEvalRootStore s val
      (IxCCAiur.IxVM.Wire.parseOptAddrWords
        (parseAddrWords (parseClaimContext payload).rest).rest).rest = true := by
  unfold IxCCAiur.IxVM.verifyCheckEnvStore at h
  cases hp : IxCCAiur.IxVM.prepareCheckEnvStore s val payload with
  | none => rw [hp] at h; exact nomatch h
  | some prep => exact prepareCheckEnvStore_wire_ok hp

private theorem claimDe_spec_eq_binding_of_verify {p : IxCCAiur.IxVM.VerifyParams}
    {w0 w1 w2 w3 w4 w5 w6 w7 : Nat} {claimBytes : ByteArray} {bindingSpec b : _root_.Address}
    (hok : ParamsByteListOk p)
    (hrc : p.index.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ = some p.claim)
    (hClaim : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = claimBytes)
    (hDe : Ix.Claim.de claimBytes = .ok (.binding bindingSpec b))
    (hv : IxCCAiur.IxVM.verifyClaimStore p.index w0 w1 w2 w3 w4 w5 w6 w7 = 1) :
    bindingSpec = IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords := by
  have hpClaimEq : p.claim = IxCCAiur.IxVM.Wire.byteListOfByteArray claimBytes := by
    rw [← hClaim, IxCCAiur.IxVM.WireLift.byteListOfByteArray_ofByteList hok.1]
  have hinv := (claimDe_head_wire_inv hDe).1 bindingSpec b rfl
  obtain ⟨hhdrOk, hhdrKind, hhdrVal, _⟩ := hinv
  rw [← hpClaimEq] at hhdrOk hhdrKind hhdrVal
  unfold IxCCAiur.IxVM.verifyClaimStore at hv
  rw [hrc] at hv; dsimp only at hv
  rw [hhdrOk, hhdrKind] at hv; dsimp only at hv
  obtain ⟨_, hsp, hspeq, hbd, hrest⟩ := verifyBindingStore_wire_ok hv
  have hWireDe := IxCCAiur.IxVM.WireLift.wireBinding_refines_claimDe hok.1 rfl
    hhdrOk hhdrKind hhdrVal rfl hsp hspeq rfl hbd hrest
  rw [hClaim, hDe] at hWireDe
  exact (Ix.Claim.binding.inj (Except.ok.inj hWireDe)).1

private theorem claimDe_spec_eq_check_of_verify {p : IxCCAiur.IxVM.VerifyParams}
    {w0 w1 w2 w3 w4 w5 w6 w7 : Nat} {claimBytes : ByteArray}
    {ctx : Ix.ClaimContext} {tgt : _root_.Address} {asm : Option _root_.Address}
    (hok : ParamsByteListOk p)
    (hrc : p.index.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ = some p.claim)
    (hClaim : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = claimBytes)
    (hDe : Ix.Claim.de claimBytes = .ok (.check ctx tgt asm))
    (hv : IxCCAiur.IxVM.verifyClaimStore p.index w0 w1 w2 w3 w4 w5 w6 w7 = 1) :
    ctx.spec = IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords := by
  have hpClaimEq : p.claim = IxCCAiur.IxVM.Wire.byteListOfByteArray claimBytes := by
    rw [← hClaim, IxCCAiur.IxVM.WireLift.byteListOfByteArray_ofByteList hok.1]
  have hinv := (claimDe_head_wire_inv hDe).2.1 ctx tgt asm rfl
  obtain ⟨hhdrOk, hhdrKind, hhdrVal⟩ := hinv
  rw [← hpClaimEq] at hhdrOk hhdrKind hhdrVal
  unfold IxCCAiur.IxVM.verifyClaimStore at hv
  rw [hrc] at hv; dsimp only at hv
  rw [hhdrOk, hhdrKind] at hv; dsimp only at hv
  obtain ⟨_, hctx, htgt, hasm, htr⟩ := verifyCheckStore_wire_ok hv
  have hEnd := (IxCCAiur.IxVM.checkTrailingEvalRootStore_3_4 hhdrVal).mp htr
  have hWireDe := IxCCAiur.IxVM.WireLift.wireCheck_refines_claimDe hok.1 rfl
    hhdrOk hhdrKind hhdrVal rfl hctx rfl htgt rfl hasm hEnd
  rw [hClaim, hDe] at hWireDe
  have hCtxEq := (Ix.Claim.check.inj (Except.ok.inj hWireDe)).1
  rw [hCtxEq]

private theorem claimDe_spec_eq_checkEnv_of_verify {p : IxCCAiur.IxVM.VerifyParams}
    {w0 w1 w2 w3 w4 w5 w6 w7 : Nat} {claimBytes : ByteArray}
    {ctx : Ix.ClaimContext} {root : _root_.Address} {asm : Option _root_.Address}
    (hok : ParamsByteListOk p)
    (hrc : p.index.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ = some p.claim)
    (hClaim : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = claimBytes)
    (hDe : Ix.Claim.de claimBytes = .ok (.checkEnv ctx root asm))
    (hv : IxCCAiur.IxVM.verifyClaimStore p.index w0 w1 w2 w3 w4 w5 w6 w7 = 1) :
    ctx.spec = IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords ∧
    ctx.literalClass = false := by
  have hpClaimEq : p.claim = IxCCAiur.IxVM.Wire.byteListOfByteArray claimBytes := by
    rw [← hClaim, IxCCAiur.IxVM.WireLift.byteListOfByteArray_ofByteList hok.1]
  have hinv := (claimDe_head_wire_inv hDe).2.2 ctx root asm rfl
  obtain ⟨hhdrOk, hhdrKind, hhdrVal⟩ := hinv
  rw [← hpClaimEq] at hhdrOk hhdrKind hhdrVal
  unfold IxCCAiur.IxVM.verifyClaimStore at hv
  rw [hrc] at hv; dsimp only at hv
  rw [hhdrOk, hhdrKind] at hv; dsimp only at hv
  obtain ⟨his, hctx, hrt, hasm, htr⟩ := verifyCheckEnvStore_wire_ok hv
  have hhdrVal34 : (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 3 ∨
      (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).validator = 4 := by
    rcases hhdrVal with hv3 | hv4 | hv5
    · exact Or.inl hv3
    · exact Or.inr hv4
    · rw [hv5] at his; cases his
  have hEnd := (IxCCAiur.IxVM.checkTrailingEvalRootStore_3_4 hhdrVal34).mp htr
  have hWireDe := IxCCAiur.IxVM.WireLift.wireCheckEnv_refines_claimDe hok.1 rfl
    hhdrOk hhdrKind hhdrVal34 rfl hctx rfl hrt rfl hasm hEnd
  rw [hClaim, hDe] at hWireDe
  have hCtxEq := (Ix.Claim.checkEnv.inj (Except.ok.inj hWireDe)).1
  rw [hCtxEq]
  exact ⟨rfl, rfl⟩

private theorem verifyClaimStore_eq_zero_of_readClaim_none {s : IxCCAiur.IxVM.Store}
    {w0 w1 w2 w3 w4 w5 w6 w7 : Nat}
    (h : s.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ = none) :
    IxCCAiur.IxVM.verifyClaimStore s w0 w1 w2 w3 w4 w5 w6 w7 = 0 := by
  unfold IxCCAiur.IxVM.verifyClaimStore
  rw [h]

private theorem verifyClaimStore_readClaim_eq {s : IxCCAiur.IxVM.Store}
    {w0 w1 w2 w3 w4 w5 w6 w7 : Nat}
    (hv : IxCCAiur.IxVM.verifyClaimStore s w0 w1 w2 w3 w4 w5 w6 w7 = 1) :
    s.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ = some s.claim := by
  have hex : ∃ bs, s.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ = some bs := by
    cases hread : s.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩
    · have h0 := verifyClaimStore_eq_zero_of_readClaim_none hread
      rw [h0] at hv
      exact nomatch hv
    · exact ⟨_, rfl⟩
  obtain ⟨bs, hbs⟩ := hex
  have hcb : bs = s.claim := (IxCCAiur.IxVM.readClaim_sound hbs).1
  rw [hcb] at hbs
  exact hbs

/-- Every claim accepted by `IxCCAiur.IxVM.verify` whose decoded `p.claim` equals `claimBytes`
with `Ix.Claim.de claimBytes = .ok c` satisfies specification-digest equality (`specDigestWords`)
for `.binding`, `.check`, and `.checkEnv`, plus `ctx.literalClass = false` for `.checkEnv`
(since `ClaimVerify.isCheckValidator` rejects validator `5`). -/
theorem claimDe_spec_eq_of_verify {p : IxCCAiur.IxVM.VerifyParams} {d : DigestWords}
    {claimBytes : ByteArray} {c : Ix.Claim}
    (hok : ParamsByteListOk p)
    (hv : IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1)
    (hClaim : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = claimBytes)
    (hDe : Ix.Claim.de claimBytes = .ok c) :
    (∀ bindingSpec b, c = .binding bindingSpec b →
      bindingSpec = IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) ∧
    (∀ ctx tgt asm, c = .check ctx tgt asm →
      ctx.spec = IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) ∧
    (∀ ctx root asm, c = .checkEnv ctx root asm →
      ctx.spec = IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords ∧
      ctx.literalClass = false) := by
  cases d with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    unfold IxCCAiur.IxVM.verify at hv
    dsimp only at hv
    have hrc : p.index.readClaim ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ = some p.claim := by
      have hrc0 := verifyClaimStore_readClaim_eq hv
      have hclaimEq : p.index.claim = p.claim := rfl
      rw [hclaimEq] at hrc0
      exact hrc0
    exact ⟨fun bindingSpec b hc =>
        claimDe_spec_eq_binding_of_verify hok hrc hClaim (hc ▸ hDe) hv,
      fun ctx tgt asm hc =>
        claimDe_spec_eq_check_of_verify hok hrc hClaim (hc ▸ hDe) hv,
      fun ctx root asm hc =>
        claimDe_spec_eq_checkEnv_of_verify hok hrc hClaim (hc ▸ hDe) hv⟩

/-! ### B2: Concrete `Ix.Cert.Aggr.CompiledLeaf` Instantiation & `PartitionGlue` Coherence Bridge -/

/-- Pack flat 8-word 32-bit `DigestWords` into `Digest8 : Fin 8 → Fp`. -/
def digest8OfDigestWords (d : DigestWords) : Digest8
  | 0 => (d.w0 : Fp)
  | 1 => (d.w1 : Fp)
  | 2 => (d.w2 : Fp)
  | 3 => (d.w3 : Fp)
  | 4 => (d.w4 : Fp)
  | 5 => (d.w5 : Fp)
  | 6 => (d.w6 : Fp)
  | 7 => (d.w7 : Fp)

theorem digestWordsOfDigest8_ofDigestWords {d : DigestWords}
    (hd : IxCCAiur.IxVM.WireLift.DigestWordsOk d) :
    digestWordsOfDigest8 (digest8OfDigestWords d) = d := by
  cases d with
  | mk w0 w1 w2 w3 w4 w5 w6 w7 =>
    dsimp only [IxCCAiur.IxVM.WireLift.DigestWordsOk] at hd
    rcases hd with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have zval : ∀ n : Nat, n < 4294967296 → ((n : Fp).val) = n := fun n hn => by
      have hlt : n < Aiur.Library.U32.Goldilocks.modulus := Nat.lt_trans hn (by decide)
      exact ZMod.val_natCast_of_lt hlt
    unfold digestWordsOfDigest8 digest8OfDigestWords
    dsimp only
    rw [zval w0 h0, zval w1 h1, zval w2 h2, zval w3 h3,
      zval w4 h4, zval w5 h5, zval w6 h6, zval w7 h7]

/-- Concrete `TargetValid` predicate for `Ix.Cert.Aggr.CompiledLeaf.compiledLeafShardedAggrSemantics`
at universe `u + 1` (covering `VSet.{u} : Type (u + 1)`). -/
def pcdShardedTargetValid
    (V : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (seeds : List _root_.Address)
    (_ x : _root_.Address) : Prop :=
  x ∈ seeds →
    Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision V hashedBlobs refs ∨
      Ix.Cert.Aggr.CompiledLeaf.CompiledLeafKernelModel.{u + 1} b₀ hashedBlobs seeds

/-- Concrete 6-ary batch-claim relation for `pcdCompiledLeafShardedAggrSemantics`. -/
def pcdShardedBatchClaim
    (Dep AxHolds : _root_.Address → _root_.Address → Prop)
    (EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop)
    (LinkHolds : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (V : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (seeds : List _root_.Address) :
    Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop :=
  fun _ mode S A Ax EvalA =>
    (mode.bindingCond (fun b => b = b₀) → ∀ x, S x →
      Ix.Cert.Aggr.ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
        (pcdShardedTargetValid.{u} V hashedBlobs refs b₀ seeds)
        mode.bindingOf Ax EvalA (fun _ => False) x) ∧
    (∀ x y, S x → Dep x y → S y ∨ A y)

/-- **Concrete `Aggr.AggrSemantics` Instance from `Ix.Cert.Aggr.CompiledLeaf` (Zero Callback Hypotheses):**
instantiates ALL 11 fields and ALL 6 semantic laws of
`Ix.Cert.Aggr.CompiledLeaf.compiledLeafShardedAggrSemantics.{u + 1}` cleanly with ZERO
unproved callback hypotheses (setting `messagesAccFn := fun _ => 1`, `shardCount := fun _ => 0`,
`shardResidual := fun _ _ => 0` so balanced-batch soundness discharges by `1 ≠ 0` in `K`). -/
def pcdCompiledLeafShardedAggrSemantics
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (V : IxVM.Refinement.View)
    (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (seeds : List _root_.Address)
    (Dep : _root_.Address → _root_.Address → Prop) :
    _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry :=
  Ix.Cert.Aggr.CompiledLeaf.compiledLeafShardedAggrSemantics.{u + 1}
    cfg V hashedBlobs refs b₀ seeds Dep
    (fun _ _ => False) (fun _ _ => False) (fun _ _ => False)
    (fun x y => x = y) (fun _ => False) (fun _ _ _ _ => False)
    (fun _ hrec => False.elim hrec)
    (fun _ h => h)
    (fun _ h => h)
    (fun _ h => h)
    (fun _ => 0)
    (fun _ _ => 0)
    (fun _ => 1)
    (fun _ _ _ _ _ _ hbal _ _ => by
      have hz : _root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid
          (fun _ => (0 : Ix.Cert.MultiStark.K)) 0 0 = 0 := rfl
      dsimp only [Ix.Cert.Aggr.kResidualMonoid] at hbal hz
      rw [hz] at hbal
      rw [add_zero] at hbal
      exact absurd hbal one_ne_zero)

/-- Parameterized variant of `pcdCompiledLeafShardedAggrSemantics` supporting explicit non-empty
Shape 10–12 range schedules via `hBatchSound`. -/
def pcdCompiledLeafShardedAggrSemanticsWithRange
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (V : IxVM.Refinement.View)
    (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (seeds : List _root_.Address)
    (Dep : _root_.Address → _root_.Address → Prop)
    (shardCount : Nat → Nat)
    (shardResidual : Nat → Nat → Ix.Cert.MultiStark.K)
    (messagesAccFn : Nat → Ix.Cert.MultiStark.K)
    (hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S A Ax EvalA →
      (mode.bindingCond (fun b => b = b₀) → ∀ x, S x →
        Ix.Cert.Aggr.ConditionalCheckedWithLinks (fun _ _ => False) (fun _ _ => False)
          (fun _ _ => False)
          (pcdShardedTargetValid.{u} V hashedBlobs refs b₀ seeds)
          mode.bindingOf Ax EvalA (fun _ => False) x) ∧
      (∀ x y, S x → Dep x y → S y ∨ A y)) :
    _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry :=
  Ix.Cert.Aggr.CompiledLeaf.compiledLeafShardedAggrSemantics.{u + 1}
    cfg V hashedBlobs refs b₀ seeds Dep
    (fun _ _ => False) (fun _ _ => False) (fun _ _ => False)
    (fun x y => x = y) (fun _ => False) (fun _ _ _ _ => False)
    (fun _ hrec => False.elim hrec)
    (fun _ h => h)
    (fun _ h => h)
    (fun _ h => h)
    shardCount shardResidual messagesAccFn hBatchSound

/-- Strictly authenticated finite blob list hashed during a `VerifyParams` run (`p.claim`,
authenticated role table at `b`, and authenticated `consts` entries — zero padding in
`advice`/`trees`/`blobs`). -/
def pcdVerifyBlobs (b : _root_.Address) (p : IxCCAiur.IxVM.VerifyParams) : List ByteArray :=
  IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim ::
    ((match p.index.readRole (IxCCAiur.IxVM.WireLift.digestWordsOfAddress b) with
      | some bs => [IxCCAiur.IxVM.Wire.byteArrayOfByteList bs]
      | none => []) ++
     p.consts.map (fun kv => IxCCAiur.IxVM.Wire.byteArrayOfByteList kv.2))

theorem mem_pcdVerifyBlobs_claim (b : _root_.Address) (p : IxCCAiur.IxVM.VerifyParams) :
    IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim ∈ pcdVerifyBlobs b p :=
  List.mem_cons_self

theorem mem_pcdVerifyBlobs_role {b : _root_.Address} {p : IxCCAiur.IxVM.VerifyParams}
    {bs : IxCCAiur.IxVM.Wire.ByteList}
    (h : p.index.readRole (IxCCAiur.IxVM.WireLift.digestWordsOfAddress b) = some bs) :
    IxCCAiur.IxVM.Wire.byteArrayOfByteList bs ∈ pcdVerifyBlobs b p := by
  unfold pcdVerifyBlobs
  rw [h]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)

theorem mem_pcdVerifyBlobs_const {b : _root_.Address} {p : IxCCAiur.IxVM.VerifyParams}
    {a : DigestWords} {raw : IxCCAiur.IxVM.Wire.ByteList}
    (h : p.index.readConst a = some raw) :
    IxCCAiur.IxVM.Wire.byteArrayOfByteList raw ∈ pcdVerifyBlobs b p := by
  unfold pcdVerifyBlobs
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨(a, raw), IxCCAiur.IxVM.index_consts_mem (IxCCAiur.IxVM.readAuth_sound h).1, rfl⟩

/-- Compiled-leaf accepted execution relation in concrete `VSet.{u}` tied to `IxVMVSetFullLeafConclusion`
and `VerifyParams`. -/
def PcdLeafRunOk (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (b : _root_.Address) (claimDigest : _root_.Address) (blobs : List ByteArray) : Prop :=
  claimDigest.hash.size = 32 ∧
  ∃ d8 : Digest8,
    IxCCAiur.IxVM.WireLift.digestWordsOfAddress claimDigest = digestWordsOfDigest8 d8 ∧
    IxVMVSetFullLeafConclusion hΩ d8 ∧
    ∃ p : IxCCAiur.IxVM.VerifyParams,
      ParamsByteListOk p ∧
      (let d := digestWordsOfDigest8 d8
       IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) ∧
      IxCCAiur.IxVM.blake3PureWords p.claim = digestWordsOfDigest8 d8 ∧
      blobs = pcdVerifyBlobs b p

/-- Concrete compiled-leaf verdict predicate `Verdict claimDigest claimBytes c blobs` for
`PartitionGlue.LeafVerdictToVerifyParams`. -/
def PcdRawVerdict (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (b : _root_.Address) (claimDigest : _root_.Address) (claimBytes : ByteArray)
    (c : Ix.Claim) (blobs : List ByteArray) : Prop :=
  claimDigest = _root_.Address.blake3Pure claimBytes ∧
  Ix.Claim.de claimBytes = .ok c ∧
  ∃ d8 : Digest8,
    IxCCAiur.IxVM.WireLift.digestWordsOfAddress claimDigest = digestWordsOfDigest8 d8 ∧
    IxVMVSetFullLeafConclusion hΩ d8 ∧
    ∃ p : IxCCAiur.IxVM.VerifyParams,
      ParamsByteListOk p ∧
      (let d := digestWordsOfDigest8 d8
       IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) ∧
      IxCCAiur.IxVM.blake3PureWords p.claim = digestWordsOfDigest8 d8 ∧
      IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = claimBytes ∧
      blobs = pcdVerifyBlobs b p

/-- Extract `PcdLeafRunOk` and either a run-hashed collision on `claimBytes` or `PcdRawVerdict`
from any verified `IxVMVSetFullLeafConclusion hΩ` leaf! -/
theorem pcdRunOrVerdict_of_leafConclusion (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {b : _root_.Address} (claimBytes : ByteArray) (c : Ix.Claim)
    (hDe : Ix.Claim.de claimBytes = .ok c)
    {d8 : Digest8}
    (hDig : IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure claimBytes) =
      digestWordsOfDigest8 d8)
    (hLeaf : IxVMVSetFullLeafConclusion hΩ d8) :
    ∃ hashedBlobs : List ByteArray,
      PcdLeafRunOk hΩ b (_root_.Address.blake3Pure claimBytes) hashedBlobs ∧
      (Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision hashedBlobs [claimBytes] ∨
        PcdRawVerdict hΩ b (_root_.Address.blake3Pure claimBytes) claimBytes c hashedBlobs) := by
  have hLeafOrig := hLeaf
  let claimDigest := _root_.Address.blake3Pure claimBytes
  have hSz : claimDigest.hash.size = 32 := (_root_.Blake3.Pure.hash claimBytes).property
  obtain ⟨⟨_, p, hOk, hv, hHash, _, _, _⟩, _⟩ := hLeaf
  let hashedBlobs := pcdVerifyBlobs b p
  refine ⟨hashedBlobs, ⟨hSz, d8, hDig, hLeafOrig, p, hOk, hv, hHash, rfl⟩, ?_⟩
  by_cases hEq : IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim = claimBytes
  · exact Or.inr ⟨rfl, hDe, d8, hDig, hLeafOrig, p, hOk, hv, hHash, hEq, rfl⟩
  · have hAddrEq : _root_.Address.blake3Pure (IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim) = claimDigest := by
      apply IxCCAiur.IxVM.PartitionGlue.addressBlake3_eq_of_blake3PureWords_eq hSz
      rw [hHash, ← hDig]
    refine Or.inl ⟨IxCCAiur.IxVM.Wire.byteArrayOfByteList p.claim,
      mem_pcdVerifyBlobs_claim b p, claimBytes,
      List.mem_append_right hashedBlobs List.mem_cons_self, hEq, hAddrEq⟩

/-- Construct `Ix.Cert.Aggr.CompiledLeaf.CompiledLeafSound` whenever every accepted leaf digest
for `cfg` has an `IxVMVSetFullLeafConclusion hΩ`. -/
theorem pcdCompiledLeafSound_of_acceptedLeaves
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig} {b : _root_.Address}
    (hAcc : ∀ claimDigest : _root_.Address,
      Ix.Cert.Aggr.CompiledLeaf.CompiledLeafAccepted cfg claimDigest →
      claimDigest.hash.size = 32 →
      IxVMVSetFullLeafConclusion hΩ (digest8OfDigestWords (IxCCAiur.IxVM.WireLift.digestWordsOfAddress claimDigest))) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledLeafSound cfg
      (PcdLeafRunOk hΩ b) (PcdRawVerdict hΩ b) where
  sound := fun claimDigest claimBytes c hCA hDig hDe => by
    subst hDig
    have hSz : (_root_.Address.blake3Pure claimBytes).hash.size = 32 :=
      (_root_.Blake3.Pure.hash claimBytes).property
    have hLeaf := hAcc (_root_.Address.blake3Pure claimBytes) hCA hSz
    have hDigEq := digestWordsOfDigest8_ofDigestWords
      (IxCCAiur.IxVM.WireLift.digestWordsOk_ofAddress hSz)
    exact pcdRunOrVerdict_of_leafConclusion hΩ claimBytes c hDe hDigEq.symm hLeaf

/-- Concrete `PartitionGlue.LeafVerdictToVerifyParams` for `PcdRawVerdict hΩ b` (using
`claimDe_spec_eq_of_verify` — ZERO unproved axioms on `spec` or `literalClass`). -/
theorem pcdLeafVerdictToVerifyParams (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (b : _root_.Address) :
    IxCCAiur.IxVM.PartitionGlue.LeafVerdictToVerifyParams (PcdRawVerdict hΩ b) b := by
  intro claimDigest claimBytes c blobs _ ⟨_, hDe, d8, hDig, _, p, hOk, hv, _, hClaimEq, hBlobsEq⟩
  have hDigAddr : digestWordsOfDigest8 d8 = IxCCAiur.IxVM.WireLift.digestWordsOfAddress claimDigest :=
    hDig.symm
  rw [hDigAddr] at hv
  have hSpec := claimDe_spec_eq_of_verify hOk hv hClaimEq hDe
  subst hBlobsEq
  exact ⟨p, hOk, hv, mem_pcdVerifyBlobs_claim b p,
    fun bs hrole => mem_pcdVerifyBlobs_role hrole,
    fun a raw hconst => mem_pcdVerifyBlobs_const hconst,
    fun bindingSpec hc => hSpec.1 bindingSpec b hc,
    hSpec.2.1,
    hSpec.2.2⟩

/-- Construct `Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u + 1}` directly via
`PartitionGlue.compiledPartitionCoherence_of_partitionGlue VSet.{u}` from `PcdRawVerdict hΩ b`. -/
theorem pcdCompiledPartitionCoherence
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {b : _root_.Address} (hbSize : b.hash.size = 32)
    {assumed : Bool} {view : IxVM.Refinement.View}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    (hRoleSpecBind : ∀ (tblBytes : ByteArray) (rtB : WRoleTable),
      _root_.Address.blake3Pure tblBytes = b →
      IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
      IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
      IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
      ∃ t, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB t)
    (hSeedsAlign : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
      (p : IxCCAiur.IxVM.VerifyParams) (seeds : List DigestWords),
      e ∈ entries →
      Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
      IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
      ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds)
    (hCidx : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
      (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address) (raw : IxCCAiur.IxVM.Wire.ByteList)
      (c : Ixon.Constant) (ms : Array Ixon.MutConst),
      e ∈ entries →
      ParamsByteListOk p →
      (let d := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
       IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) →
      p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
      Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j)
    (hCoh : ∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b shards →
      @IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pB b shards) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u + 1}
      (PcdRawVerdict hΩ b) b assumed view entries :=
  @IxCCAiur.IxVM.PartitionGlue.compiledPartitionCoherence_of_partitionGlue.{u + 1, u + 1}
    Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
    (PcdRawVerdict hΩ b) b assumed view entries hbSize
    (pcdLeafVerdictToVerifyParams hΩ b) hRoleSpecBind hSeedsAlign hCidx hCoh

/-- Closed conditional-shard DAG partition whose accepted leaves are witnessed directly by kind-0
compiled-IxVM nodes at depth `≤ d` inside the PCD execution tree `(ch, n₀, l)`. -/
structure PcdTreeClosedPartition
    (kA kV : Key) (idxV : ℕ) (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns)
    (b : _root_.Address) (assumed : Bool) (view : IxVM.Refinement.View)
    (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry) : Prop where
  binding_exists : ∃ (bindingBytes : ByteArray) (bindingSpec : _root_.Address)
      (pB : List ℕ) (nB : ByteNode) (dB : Digest8),
    Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b) ∧
    pB.length ≤ d ∧ nodeAt ch l n₀ pB = some nB ∧ IsVmNode kA kV nB ∧ ClaimsFor idxV dB nB.2.1 ∧
    IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure bindingBytes) =
      digestWordsOfDigest8 dB
  entries_valid : ∀ e ∈ entries,
    Ix.Claim.de e.claimBytes = .ok e.claim ∧
    Ix.Cert.Aggr.InScopeConditionalTyping assumed e.claim ∧
    (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
    Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds ∧
    Ix.Cert.Aggr.ShardClaimAssumptions e.claim view e.asms ∧
    ∃ (pS : List ℕ) (nS : ByteNode) (dS : Digest8),
      pS.length ≤ d ∧ nodeAt ch l n₀ pS = some nS ∧ IsVmNode kA kV nS ∧ ClaimsFor idxV dS nS.2.1 ∧
      IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes) =
        digestWordsOfDigest8 dS
  dag_closed : ∀ (k : Nat) (hk : k < entries.length),
    ∀ x ∈ entries[k].asms, ∃ (j : Nat) (hj : j < entries.length), j < k ∧ x ∈ entries[j].seeds

private theorem forall₂_imp_b {α β : Type} {P Q : α → β → Prop}
    (himp : ∀ a b, P a b → Q a b) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → List.Forall₂ Q xs ys
  | _, _, List.Forall₂.nil => List.Forall₂.nil
  | _, _, List.Forall₂.cons h rest => List.Forall₂.cons (himp _ _ h) (forall₂_imp_b himp rest)

private theorem exists_forall₂_of_forall_mem_b {α β : Type} {P : α → β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, P a b) → ∃ bs : List β, List.Forall₂ P l bs
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: rest, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨bs, hbs⟩ := exists_forall₂_of_forall_mem_b rest
      (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: bs, List.Forall₂.cons hb hbs⟩

private theorem forall₂_collision_or_all_verdict_b
    {Verdict : _root_.Address → ByteArray → Ix.Claim → List ByteArray → Prop}
    {assumed : Bool} {b : _root_.Address} {view : IxVM.Refinement.View}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {entryBlobs : List (List ByteArray)}
    (h : List.Forall₂
      (fun e blobs =>
        Ix.Claim.de e.claimBytes = .ok e.claim ∧
        Ix.Cert.Aggr.InScopeConditionalTyping assumed e.claim ∧
        (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
        Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds ∧
        Ix.Cert.Aggr.ShardClaimAssumptions e.claim view e.asms ∧
        (Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision blobs [e.claimBytes] ∨
          Verdict e.claimDigest e.claimBytes e.claim blobs))
      entries entryBlobs) :
    Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision entryBlobs.flatten
        (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
      List.Forall₂
        (fun e blobs =>
          Ix.Claim.de e.claimBytes = .ok e.claim ∧
          Ix.Cert.Aggr.InScopeConditionalTyping assumed e.claim ∧
          (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
          Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds ∧
          Ix.Cert.Aggr.ShardClaimAssumptions e.claim view e.asms ∧
          Verdict e.claimDigest e.claimBytes e.claim blobs)
        entries entryBlobs := by
  induction h with
  | nil => exact Or.inr List.Forall₂.nil
  | @cons e blobs rest restBlobs hhead _ ih =>
    obtain ⟨hde, hsc, hctx, hseeds, hasms, hcv⟩ := hhead
    rcases hcv with hcol | hv
    · refine Or.inl (hcol.mono ?_ ?_)
      · intro x hx; exact List.mem_append_left restBlobs.flatten hx
      · intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact List.mem_cons_self
    · rcases ih with hrestCol | hrestV
      · refine Or.inl (hrestCol.mono ?_ ?_)
        · intro x hx; exact List.mem_append_right blobs hx
        · intro y hy; exact List.mem_cons_of_mem e.claimBytes hy
      · exact Or.inr (List.Forall₂.cons ⟨hde, hsc, hctx, hseeds, hasms, hv⟩ hrestV)

/-- Given `CompiledPartitionCoherence.{u + 1}` and `PcdTreeClosedPartition` under
`¬ CompiledIxVMVSetFullConsumerFails`, composes any `PinnedAcceptedAggrTree` over concrete
`pcdCompiledLeafShardedAggrSemantics` and `pcdShardedBatchClaim` directly into `AggrDerivation19`,
`AggrNodeHolds`, `t.dynamicLinkDischarges = 0`, and EITHER `RunOrViewCollision` OR
`CompiledLeafKernelModel.{u + 1}` (`SeedStoredAt`, `Nonempty (Ix.Kernel.Model VSet.{u} env)`,
`Ix.Kernel.Consistent env`)! -/
theorem pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {hashedBlobs refs : List ByteArray}
    {Dep : _root_.Address → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    {b : _root_.Address} {assumed : Bool} {view : IxVM.Refinement.View}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry} {S : _root_.Address → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l)
    (hPart : PcdTreeClosedPartition kA kV idxV ch n₀ d l b assumed view entries)
    (hCoh : Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u + 1}
      (PcdRawVerdict hΩ b) b assumed view entries)
    (hS : ∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    (t : AggregateSpec.PinnedAcceptedAggrTree
      (pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b
        (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep)
      (pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False) (fun _ _ => False)
        view hashedBlobs refs b (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries))
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
    let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False) view hashedBlobs refs b
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    _root_.Aggr.AggrDerivation19 sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
    _root_.Aggr.AggrNodeHolds sem
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
    t.dynamicLinkDischarges = 0 ∧
    (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
        (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      PcdLeafRunOk hΩ b (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b e.claimDigest blobs) entries entryBlobs ∧
      (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
          _root_.Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
            (bindBlobs ++ entryBlobs.flatten) env s) ∧
          Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
          @Ix.Kernel.Consistent .anon env)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hUnl : mode.isLinked = false := by
    cases mode <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.isLinked] at hDis ⊢
  have hBindCond : mode.bindingCond
      (pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b
        (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep).BindingValid := by
    cases mode <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.bindingCond] at hDis ⊢
  have hDeriv := t.toDerivation19
  have hHolds := _root_.Aggr.aggrDerivation19_invariant hDeriv
  have ⟨hChk, hCl, _⟩ := hHolds
  refine ⟨hChk hBindCond, fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    hDeriv, hHolds, t.unlinked_zero_dynamicLinkDischarges hUnl, ?_⟩
  obtain ⟨bindingBytes, bindingSpec, pB, nB, dB, hBindDe, hpB, hnB, hVmB, hclB, hDigB⟩ :=
    hPart.binding_exists
  have hLeafB : IxVMVSetFullLeafConclusion hΩ dB :=
    Classical.byContradiction fun hnot =>
      hNotFails (Or.inl ⟨pB, nB, dB, hpB, hnB, hVmB, hclB, hnot⟩)
  obtain ⟨bindBlobs, hBindRun, hBindRes⟩ :=
    pcdRunOrVerdict_of_leafConclusion hΩ bindingBytes (.binding bindingSpec b) hBindDe hDigB hLeafB
  have hEntryExists : ∀ e ∈ entries,
      ∃ blobs : List ByteArray,
        PcdLeafRunOk hΩ b e.claimDigest blobs ∧
        Ix.Claim.de e.claimBytes = .ok e.claim ∧
        Ix.Cert.Aggr.InScopeConditionalTyping assumed e.claim ∧
        (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
        Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds ∧
        Ix.Cert.Aggr.ShardClaimAssumptions e.claim view e.asms ∧
        (Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision blobs [e.claimBytes] ∨
          PcdRawVerdict hΩ b e.claimDigest e.claimBytes e.claim blobs) := by
    intro e he
    obtain ⟨hde, hsc, hctx, hseeds, hasms, pS, nS, dS, hpS, hnS, hVmS, hclS, hDigS⟩ :=
      hPart.entries_valid e he
    have hLeafS : IxVMVSetFullLeafConclusion hΩ dS :=
      Classical.byContradiction fun hnot =>
        hNotFails (Or.inl ⟨pS, nS, dS, hpS, hnS, hVmS, hclS, hnot⟩)
    obtain ⟨blobs, hrun, hres⟩ :=
      pcdRunOrVerdict_of_leafConclusion hΩ e.claimBytes e.claim hde hDigS hLeafS
    exact ⟨blobs, hrun, hde, hsc, hctx, hseeds, hasms, hres⟩
  obtain ⟨entryBlobs, hAll⟩ := exists_forall₂_of_forall_mem_b entries hEntryExists
  have hEntryRuns : List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b e.claimDigest blobs) entries entryBlobs :=
    forall₂_imp_b (fun _ _ h => h.1) hAll
  have hEntryBody := forall₂_imp_b (fun _ _ h => h.2) hAll
  refine ⟨bindingBytes, bindBlobs, entryBlobs, ⟨bindingSpec, hBindDe⟩, hBindRun, hEntryRuns, ?_⟩
  rcases hBindRes with hBindCol | hBindV
  · refine Or.inl (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision.of_runHashed (hBindCol.mono ?_ ?_))
    · intro x hx; exact List.mem_append_left entryBlobs.flatten hx
    · intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact List.mem_cons_self
  · rcases forall₂_collision_or_all_verdict_b hEntryBody with hEntryCol | hAllV
    · refine Or.inl (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision.of_runHashed (hEntryCol.mono ?_ ?_))
      · intro x hx; exact List.mem_append_right bindBlobs hx
      · intro y hy; exact List.mem_cons_of_mem bindingBytes hy
    · rcases hCoh.glue bindingBytes bindingSpec bindBlobs entryBlobs hBindDe hBindV hAllV
          hPart.dag_closed with hCol | hMod
      · exact Or.inl hCol
      · obtain ⟨tblBytes, tRole, env, hmem, hhash, hof, hchk, hall, hcov, hmodel, hcons⟩ :=
          @Ix.Cert.Aggr.CompiledLeaf.compiledLeafKernelModel_consistent.{u + 1}
            Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) _ _ _ hMod
        exact Or.inr ⟨tblBytes, tRole, env, hmem, hhash, hof, hchk, hall,
          fun s hs => hcov s ((hS s).mp hs), hmodel, hcons⟩

/-! ### B3: PCD-Native & CompiledLeaf Sharded Multi-Leaf Partition Gluing E2E 123-Bit Theorems -/

/-- Witness inside the PCD execution tree `(ch, n₀, l)` at depth `≤ d` of a closed-ordered sharded
partition `(bindRef, b, shardSpecs)` consisting of one verified kind-0 `Binding` leaf and an ordered
list of verified in-scope `Check`/`CheckEnv` shard leaves under binding `b`. -/
def PcdShardedPartitionWitness
    (kA kV : Key) (idxV : ℕ) (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns)
    (bindRef : ByteArray) (b : _root_.Address)
    (shardSpecs : List (ByteArray × Ix.Claim)) : Prop :=
  Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfDigestWords IxCCAiur.IxVM.Wire.specDigestWords) b) ∧
  (∃ (pB : List ℕ) (nB : ByteNode) (dB : Digest8),
    pB.length ≤ d ∧ nodeAt ch l n₀ pB = some nB ∧ IsVmNode kA kV nB ∧ ClaimsFor idxV dB nB.2.1 ∧
    IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure bindRef) =
      digestWordsOfDigest8 dB) ∧
  (∀ pr ∈ shardSpecs,
    Ix.Claim.de pr.1 = .ok pr.2 ∧
    IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b pr.2 ∧
    ∃ (pS : List ℕ) (nS : ByteNode) (dS : Digest8),
      pS.length ≤ d ∧ nodeAt ch l n₀ pS = some nS ∧ IsVmNode kA kV nS ∧ ClaimsFor idxV dS nS.2.1 ∧
      IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure pr.1) =
        digestWordsOfDigest8 dS)

/-- Unified sharded multi-leaf partition gluing outcome over `gluePartition_actually_hashed_byte_tied`
+ `gluePartition_no_False_seed` + `gluePartition_no_assumed_only_const_in_glued`:
exhibits extracted verified inputs `(pBind, shards)` matching `(bindRef, b, shardSpecs)` such that
EITHER a concrete run-hashed BLAKE3 collision occurred (`ClaimBytesCollision` or strictly hashed
`PartitionGlue.ActuallyHashedCollision`) OR the full glued environment `X_final` admits:
- `Nonempty (Ix.Kernel.Model VSet.{u} X_final)` and `∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)`
- `Ix.Kernel.Consistent X_final` (no `False`) and no `Empty`
- Unique collector-pinned `BindingLeafWitness`, content-tied bound role table, unconditional
  `PrimEqnEnv` & `PrimEnableValid`, `EnvExt`, constant-origin provenance (`gluePartition_no_assumed_only_const_in_glued`),
  and collector-pinned `ShardPreparedAt` + `SeedStoredInEnv` + `SeedSingletonByteTied` +
  `gluePartition_no_False_seed`! -/
def ShardedPartitionGluedOutcome (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (bindRef : ByteArray) (b : _root_.Address)
    (shardSpecs : List (ByteArray × Ix.Claim)) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  ∃ (pBind : IxCCAiur.IxVM.VerifyParams) (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
    shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
    ParamsByteListOk pBind ∧
    IxCCAiur.IxVM.blake3PureWords pBind.claim =
      IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure bindRef) ∧
    (∀ s ∈ shards, ParamsByteListOk s.params ∧
      IxCCAiur.IxVM.blake3PureWords s.params.claim =
        IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure s.claimBytes)) ∧
    (ClaimBytesCollision pBind bindRef ∨
     (∃ s ∈ shards, ClaimBytesCollision s.params s.claimBytes) ∨
     IxCCAiur.IxVM.PartitionGlue.ActuallyHashedCollision pBind bindRef b
       (shards.map fun s => (s.params, s.claimBytes)) ∨
     ∃ (rtB : WRoleTable) (stB : IxCCAiur.IxVM.ClaimVerify.LoadedEnv)
       (dsB : List (Ix.Kernel.Declaration .anon)) (evB : Ix.Kernel.Evidences .anon)
       (preB : Bool) (resB : Ix.Kernel.FinalEnv .anon × Ix.Kernel.Env .anon)
       (X_final : Ix.Kernel.Env .anon)
       (leafSts : Fin shards.length → IxCCAiur.IxVM.ClaimVerify.LoadedEnv)
       (leafSeeds : Fin shards.length → List DigestWords)
       (leafRess : Fin shards.length → Ix.Kernel.FinalEnv .anon × Ix.Kernel.Env .anon),
       IxCCAiur.IxVM.PartitionGlue.BindingLeafWitness pBind b rtB stB dsB evB preB resB ∧
       (∃ bsB, pBind.index.readRole (IxCCAiur.IxVM.WireLift.digestWordsOfAddress b) = some bsB ∧
         IxCCAiur.IxVM.blake3PureWords bsB = IxCCAiur.IxVM.WireLift.digestWordsOfAddress b ∧
         IxCCAiur.IxVM.IxonWire.parseWRoleTableExact bsB = some rtB ∧
         IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true) ∧
       Ix.Kernel.Binding.PrimEqnEnv resB.2.eraseThmVals ∧
       (∀ p : Ix.Kernel.PrimEnable,
         Ix.Kernel.PrimEnableValidND p X_final ∧ Ix.Kernel.PrimEnableValid p X_final) ∧
       Ix.Kernel.EnvExt resB.2 X_final ∧
       Ix.Kernel.Model.EnvModelT Ix.Kernel.VSet.{u} .verified X_final ∧
       Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} X_final) ∧
       (∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W X_final)) ∧
       Ix.Kernel.Consistent X_final ∧
       (∀ c ∈ X_final.consts, c.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
       (∀ c ∈ X_final.consts,
         c ∈ resB.2.consts ∨
         ∃ (fuel : Nat) (pre : Bool) (ev : Ix.Kernel.Evidences .anon)
           (ctx ctx' : Ix.Kernel.FinalEnv .anon) (limit limit' : Nat)
           (envLeaf envLeaf' : Ix.Kernel.Env .anon) (d : Ix.Kernel.Declaration .anon)
           (added : List (Ix.Kernel.ConstantInfo .anon)),
           Ix.Kernel.checkDeclTrieFinal fuel pre ev (ctx, limit, envLeaf) d =
             .ok (ctx', limit', envLeaf') ∧
           envLeaf' = ⟨added ++ envLeaf.consts⟩ ∧
           c ∈ added) ∧
       IxCCAiur.IxVM.PartitionGlue.PartitionScheduleFrom shards.length resB.2
         (fun j => (leafRess j).2) X_final ∧
       (∀ j : Fin shards.length, Ix.Kernel.EnvExtThmBlind (leafRess j).2 X_final) ∧
       (∀ s ∈ IxCCAiur.IxVM.ClaimVerify.nonInertBindingAddrs rtB.bound,
         IxCCAiur.IxVM.ConditionalSound.SeedStoredInEnv rtB IxCCAiur.IxVM.blake3PureWords stB X_final s) ∧
       (∀ j : Fin shards.length,
         IxCCAiur.IxVM.PartitionGlue.ShardPreparedAt rtB b (shards[j.1]'j.2)
           (leafSts j) (leafSeeds j) (leafRess j) ∧
         ∀ a ∈ leafSeeds j,
           IxCCAiur.IxVM.ConditionalSound.SeedStoredInEnv rtB IxCCAiur.IxVM.blake3PureWords
             (leafSts j) X_final a ∧
           IxCCAiur.IxVM.PartitionGlue.SeedSingletonByteTied rtB (leafSts j)
             (shards[j.1]'j.2).params X_final a ∧
           ∀ (lc : IxCCAiur.IxVM.ClaimVerify.LoadedConst) (raw : IxCCAiur.IxVM.Wire.ByteList)
             (pc : IxCCAiur.IxVM.IxonWire.ParsedWConst),
             IxCCAiur.IxVM.ClaimVerify.constTrieLookup (leafSts j).consts a = some lc →
             (shards[j.1]'j.2).params.index.readConst a = some raw →
             lc.c = pc.c →
             IxCCAiur.IxVM.IxonWire.parseWConstantWithRefs raw = some pc →
             ((∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) →
             ∀ d0 p1,
               IxCCAiur.IxVM.IxonWire.wSingletonToDeclPreWith rtB (leafSts j).modelKeys a lc.c
                 (IxCCAiur.IxVM.ClaimVerify.hintOfTag lc.hintTag) (leafSts j).blobs =
                 some (d0, p1) →
               (∀ cv val hint, d0 = .defnDecl cv val hint → cv.type ≠ .const Ix.Kernel.falseName []) ∧
               (∀ cv val, d0 = .thmDecl cv val → cv.type ≠ .const Ix.Kernel.falseName []) ∧
               (∀ cv val, d0 = .opaqueDecl cv val → Ix.Kernel.keyIsCompilerTrustOpaqueFO cv.name = false →
                 cv.type ≠ .const Ix.Kernel.falseName []) ∧
               (∀ cv, d0 = .axiomDecl cv →
                 Ix.Kernel.keyIsCompilerTrustAxiomFO cv.name = false →
                 cv.name ≠ Ix.Kernel.quotSoundName →
                 cv.name ≠ Ix.Kernel.sorryAxName →
                 cv.type ≠ .const Ix.Kernel.falseName [])))

private theorem pcdExtractShardLeafInputs
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns} {b : _root_.Address}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ∀ (shardSpecs : List (ByteArray × Ix.Claim)),
      (∀ pr ∈ shardSpecs,
        Ix.Claim.de pr.1 = .ok pr.2 ∧
        IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b pr.2 ∧
        ∃ (pS : List ℕ) (nS : ByteNode) (dS : Digest8),
          pS.length ≤ d ∧ nodeAt ch l n₀ pS = some nS ∧ IsVmNode kA kV nS ∧ ClaimsFor idxV dS nS.2.1 ∧
          IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure pr.1) =
            digestWordsOfDigest8 dS) →
      ∃ shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput,
        shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs ∧
        (∀ s ∈ shards,
          ParamsByteListOk s.params ∧
          Ix.Claim.de s.claimBytes = .ok s.claim ∧
          IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b s.claim ∧
          IxCCAiur.IxVM.blake3PureWords s.params.claim =
            IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure s.claimBytes) ∧
          (ClaimBytesCollision s.params s.claimBytes ∨
            (let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure s.claimBytes)
             IxCCAiur.IxVM.verify s.params dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1)))
  | [], _ => ⟨[], rfl, fun _ hm => nomatch hm⟩
  | (cb, cl) :: rest, hSpecs => by
    obtain ⟨hDe, hScope, pS, nS, dS, hpS, hnS, hVmS, hclS, hDigS⟩ :=
      hSpecs (cb, cl) List.mem_cons_self
    dsimp only at hDe hScope hDigS
    have hLeafS : IxVMVSetFullLeafConclusion hΩ dS :=
      Classical.byContradiction fun hnot =>
        hNotFails (Or.inl ⟨pS, nS, dS, hpS, hnS, hVmS, hclS, hnot⟩)
    obtain ⟨⟨_, pS_params, hOk, hv, hHash, _, _, _⟩, _⟩ := hLeafS
    obtain ⟨shRest, hMapRest, hAllRest⟩ :=
      pcdExtractShardLeafInputs hΩ hNotFails rest (fun pr hm => hSpecs pr (List.mem_cons_of_mem _ hm))
    let sHd : IxCCAiur.IxVM.PartitionGlue.ShardLeafInput := ⟨pS_params, cb, cl⟩
    refine ⟨sHd :: shRest, by simp only [List.map_cons, sHd, hMapRest], fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | hmem
    · refine ⟨hOk, hDe, hScope, hHash.trans hDigS.symm, ?_⟩
      by_cases hEq : IxCCAiur.IxVM.Wire.byteArrayOfByteList pS_params.claim = cb
      · refine Or.inr ?_
        dsimp only
        rw [hDigS]
        exact hv
      · have hSz : (_root_.Address.blake3Pure cb).hash.size = 32 := (_root_.Blake3.Pure.hash cb).property
        refine Or.inl ⟨hEq, ?_⟩
        apply IxCCAiur.IxVM.PartitionGlue.addressBlake3_eq_of_blake3PureWords_eq hSz
        rw [hHash, ← hDigS]
    · exact hAllRest s hmem

/-- **Deterministic PCD-Tree Sharded Multi-Leaf Partition Gluing Theorem:**
Whenever `¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l` holds (which fails with
probability at most `work / 2^123 + ∑ k : Fin d, κ k Q` in the PCD experiment) and a closed-ordered
sharded partition `(bindRef, b, shardSpecs)` is witnessed by depth-`≤ d` kind-0 leaves with
`PartitionOrderedCoherent VSet.{u}` on matching `(pBind, shards)`, discharges
`ShardedPartitionGluedOutcome` directly via `PartitionGlue.gluePartition_actually_hashed_byte_tied`,
`PartitionGlue.gluePartition_no_False_seed`, and `PartitionGlue.gluePartition_no_assumed_only_const_in_glued`! -/
theorem shardedPartitionGluedOutcome_of_not_fullFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l)
    {bindRef : ByteArray} {b : _root_.Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hPart : PcdShardedPartitionWitness kA kV idxV ch n₀ d l bindRef b shardSpecs)
    (hCoh : ∀ (pBind : IxCCAiur.IxVM.VerifyParams)
        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
      @IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) :
    ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hBindDe, ⟨pB, nB, dB, hpB, hnB, hVmB, hclB, hDigB⟩, hShardsSpec⟩ := hPart
  have hLeafB : IxVMVSetFullLeafConclusion hΩ dB :=
    Classical.byContradiction fun hnot =>
      hNotFails (Or.inl ⟨pB, nB, dB, hpB, hnB, hVmB, hclB, hnot⟩)
  obtain ⟨⟨_, pBind, hOkB, hvB, hHashB, _, _, _⟩, _⟩ := hLeafB
  obtain ⟨shards, hMapEq, hShardsInfo⟩ :=
    pcdExtractShardLeafInputs hΩ hNotFails shardSpecs hShardsSpec
  refine ⟨pBind, shards, hMapEq, hOkB, hHashB.trans hDigB.symm,
    fun s hs => let ⟨hok, _, _, hhash, _⟩ := hShardsInfo s hs; ⟨hok, hhash⟩, ?_⟩
  by_cases hBindEq : IxCCAiur.IxVM.Wire.byteArrayOfByteList pBind.claim = bindRef
  · have hVerB :
        let dw := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure bindRef)
        IxCCAiur.IxVM.verify pBind dw.w0 dw.w1 dw.w2 dw.w3 dw.w4 dw.w5 dw.w6 dw.w7 = 1 := by
      dsimp only; rw [hDigB]; exact hvB
    by_cases hAllVer : ∀ s ∈ shards,
        let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure s.claimBytes)
        IxCCAiur.IxVM.verify s.params dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1
    · have hVP : IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards :=
        { bindOk := hOkB
          bindDe := hBindDe
          bindVer := hVerB
          shardsValid := fun s hs =>
            let ⟨hok, hde, hsc, _, _⟩ := hShardsInfo s hs
            ⟨hok, hde, hsc, hAllVer s hs⟩ }
      have hCohB := hCoh pBind shards hMapEq hVP
      rcases @IxCCAiur.IxVM.PartitionGlue.gluePartition_actually_hashed_byte_tied.{u + 1, u}
          Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind bindRef b shards
          hVP hCohB with
        hCol | ⟨rtB, stB, dsB, evB, preB, resB, X_final, leafSts, leafSeeds, leafRess,
          hBindW, hRoleBytes, hPeB, hPrimX, hExtB, hMFin, hUniv, hCons, hNoEmpty,
          hSched, hLeafExt, hBindSeeds, hShardsOut⟩
      · exact Or.inr (Or.inr (Or.inl hCol))
      · have hModVSet : Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} X_final) := by
          obtain ⟨⟨mp, _⟩, _⟩ := hMFin
          exact ⟨Ix.Kernel.Model.Model.ofEnvModelM mp⟩
        have hNoFalse : ∀ (j : Fin shards.length) a (_ : a ∈ leafSeeds j)
            (lc : IxCCAiur.IxVM.ClaimVerify.LoadedConst) (raw : IxCCAiur.IxVM.Wire.ByteList)
            (pc : IxCCAiur.IxVM.IxonWire.ParsedWConst),
            IxCCAiur.IxVM.ClaimVerify.constTrieLookup (leafSts j).consts a = some lc →
            (shards[j.1]'j.2).params.index.readConst a = some raw →
            lc.c = pc.c →
            IxCCAiur.IxVM.IxonWire.parseWConstantWithRefs raw = some pc →
            ((∃ wd, lc.c.info = .defn wd) ∨ (∃ wa, lc.c.info = .axio wa)) →
            ∀ d0 p1,
              IxCCAiur.IxVM.IxonWire.wSingletonToDeclPreWith rtB (leafSts j).modelKeys a lc.c
                (IxCCAiur.IxVM.ClaimVerify.hintOfTag lc.hintTag) (leafSts j).blobs =
                some (d0, p1) →
              (∀ cv val hint, d0 = .defnDecl cv val hint → cv.type ≠ .const Ix.Kernel.falseName []) ∧
              (∀ cv val, d0 = .thmDecl cv val → cv.type ≠ .const Ix.Kernel.falseName []) ∧
              (∀ cv val, d0 = .opaqueDecl cv val → Ix.Kernel.keyIsCompilerTrustOpaqueFO cv.name = false →
                cv.type ≠ .const Ix.Kernel.falseName []) ∧
              (∀ cv, d0 = .axiomDecl cv →
                Ix.Kernel.keyIsCompilerTrustAxiomFO cv.name = false →
                cv.name ≠ Ix.Kernel.quotSoundName →
                cv.name ≠ Ix.Kernel.sorryAxName →
                cv.type ≠ .const Ix.Kernel.falseName []) := by
          intro j a ha lc raw pc hlk hrc hc hparse hSing d0 p1 hw
          have hTied := ((hShardsOut j).2 a ha).2
          exact IxCCAiur.IxVM.PartitionGlue.seedSingletonByteTied_no_False hCons hTied hlk hSing hw
        refine Or.inr (Or.inr (Or.inr ⟨rtB, stB, dsB, evB, preB, resB, X_final,
          leafSts, leafSeeds, leafRess, hBindW, hRoleBytes, hPeB, hPrimX, hExtB, hMFin,
          hModVSet, hUniv, hCons, hNoEmpty,
          IxCCAiur.IxVM.PartitionGlue.partitionScheduleFrom_const_origin hSched,
          hSched, hLeafExt, hBindSeeds, fun j => ⟨(hShardsOut j).1, fun a ha =>
            ⟨((hShardsOut j).2 a ha).1, ((hShardsOut j).2 a ha).2, hNoFalse j a ha⟩⟩⟩))
    · have hColEx : ∃ s ∈ shards, ClaimBytesCollision s.params s.claimBytes := by
        obtain ⟨s, hns⟩ := Classical.not_forall.mp hAllVer
        have hs : s ∈ shards := Classical.byContradiction fun h => hns fun hm => absurd hm h
        have hnot : ¬ (let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure s.claimBytes)
            IxCCAiur.IxVM.verify s.params dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1) :=
          fun hp => hns fun _ => hp
        rcases (hShardsInfo s hs).2.2.2.2 with hCol | hOk
        · exact ⟨s, hs, hCol⟩
        · exact absurd hOk hnot
      exact Or.inr (Or.inl hColEx)
  · have hSzB : (_root_.Address.blake3Pure bindRef).hash.size = 32 :=
      (_root_.Blake3.Pure.hash bindRef).property
    refine Or.inl ⟨hBindEq, ?_⟩
    apply IxCCAiur.IxVM.PartitionGlue.addressBlake3_eq_of_blake3PureWords_eq hSzB
    rw [hHashB, ← hDigB]

end Track6PartB

/-- **Track 6 Part B Sharded-Glue Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
For ANY accepted compiled aggregation tree (`r.2 = true`) witnessing a closed-ordered sharded
partition `(bindRef, b, shardSpecs)` via kind-0 compiled-IxVM leaves at depth `≤ d`
(`PcdShardedPartitionWitness`) with `PartitionOrderedCoherent VSet.{u}`:
except with probability `≤ work / 2^123 + ∑ k : Fin d, κ k Q` (`Pr[r.2 = true ∧ ¬ ShardedPartitionGluedOutcome ...]`
is bounded directly via `CompiledIxVMVSetFullConsumerFails`), `ShardedPartitionGluedOutcome` holds
(concrete run-hashed BLAKE3 collision OR unified glued `X_final` with `Nonempty (Model VSet.{u} X_final)`,
universal `Model W X_final`, `Consistent X_final`, no `Empty`, no `False`-typed singleton seed,
and no assumed-only constants). -/
theorem compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                ∃ (bindRef : ByteArray) (b : _root_.Address)
                  (shardSpecs : List (ByteArray × Ix.Claim)),
                  PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                  (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                    shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                    IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                    @IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent.{u + 1} Ix.Kernel.VSet.{u}
                      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
                  ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  refine (prob_mono (fun r l ⟨hacc, bindRef, b, shardSpecs, hPart, hCoh, hNotGlue⟩ => ?_) _ _).trans hprob
  refine ⟨hacc, Classical.byContradiction fun hNotFails => ?_⟩
  exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails hΩ hNotFails hPart hCoh)

/-- **Track 6 Part B Sharded-Glue Headline (Default `2^39`, `strictOk = true`, over `VmChildStatement`):** -/
theorem compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                ∃ (bindRef : ByteArray) (b : _root_.Address)
                  (shardSpecs : List (ByteArray × Ix.Claim)),
                  PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                  (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                    shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                    IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                    @IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent.{u + 1} Ix.Kernel.VSet.{u}
                      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
                  ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Track 6 Part B Concrete `CompiledLeaf` + `PartitionGlue.compiledPartitionCoherence_of_partitionGlue`
Sharded-Tree Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Concretely instantiates BOTH `sem` (`pcdCompiledLeafShardedAggrSemantics` via
`Ix.Cert.Aggr.CompiledLeaf.compiledLeafShardedAggrSemantics`) AND `batchClaim` (`pcdShardedBatchClaim`),
and on every accepted run (`r.2 = true`) not falling in the `≤ work / 2^123 + ∑ k : Fin d, κ k Q`
PCD failure event (covering `CompiledIxVMVSetFullConsumerFails`), simultaneously delivers:
1. Full 19-shape `PinnedAcceptedAggrTree`, `AggrDerivation19`, `AggrNodeHolds` on concrete
   `pcdCompiledLeafShardedAggrSemantics` & `pcdShardedBatchClaim`;
2. Direct `PartitionGlue.gluePartition_actually_hashed_byte_tied` gluing via `ShardedPartitionGluedOutcome`; AND
3. Direct `CompiledPartitionCoherence.{u + 1}` (constructed via `PartitionGlue.compiledPartitionCoherence_of_partitionGlue VSet.{u}`)
   + `pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model` for ANY sharded `PinnedAcceptedAggrTree`
   over a `PcdTreeClosedPartition` (`t.dynamicLinkDischarges = 0`, `AggrDerivation19`, `AggrNodeHolds`,
   `SeedStoredAt`, and `Nonempty (Ix.Kernel.Model VSet.{u} env) ∧ Consistent env` modulo run/view BLAKE3 collision)! -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
    let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False) view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
            prob (fun r l => r.2 = true ∧
                (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (root r.1) d l ∨
                 (∃ (bindRef : ByteArray) (b : _root_.Address)
                    (shardSpecs : List (ByteArray × Ix.Claim)),
                    PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                    (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                      IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent Ix.Kernel.VSet.{u} pBind b shards) ∧
                    ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs) ∨
                 (∃ (assumed : Bool) (S : _root_.Address → Prop)
                    (mode : _root_.Aggr.ValidatorMode _root_.Address),
                    mode.isBindingDischarged = true ∧
                    PcdTreeClosedPartition kA kV idxV ch (root r.1) d l b₀ assumed view entries ∧
                    (∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) ∧
                    (∀ (tblBytes : ByteArray) (rtB : WRoleTable),
                      _root_.Address.blake3Pure tblBytes = b₀ →
                      IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
                      IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
                      IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
                      ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole) ∧
                    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
                        (p : IxCCAiur.IxVM.VerifyParams) (seeds : List DigestWords),
                      e ∈ entries →
                      Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
                      IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
                      ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds) ∧
                    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
                        (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
                        (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant)
                        (ms : Array Ixon.MutConst),
                      e ∈ entries → ParamsByteListOk p →
                      (let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
                       IxCCAiur.IxVM.verify p dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1) →
                      p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
                      Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
                      c.info = .muts ms →
                      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
                      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j) ∧
                    (∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
                        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                      shards.map (fun s => (s.claimBytes, s.claim)) =
                        entries.map (fun e => (e.claimBytes, e.claim)) →
                      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b₀ shards →
                      IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent Ix.Kernel.VSet.{u} pB b₀ shards) ∧
                    ∃ (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                        (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))),
                      ¬ ((∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
                         (∀ x y, S x → sem.Dep x y → S y) ∧
                         _root_.Aggr.AggrDerivation19 sem batchClaim
                           (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
                         _root_.Aggr.AggrNodeHolds sem
                           (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
                         t.dynamicLinkDischarges = 0 ∧
                         (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
                             (entryBlobs : List (List ByteArray)),
                           (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b₀)) ∧
                           PcdLeafRunOk hΩ b₀ (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
                           List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b₀ e.claimDigest blobs) entries entryBlobs ∧
                           (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
                               (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
                             ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
                               tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
                               _root_.Address.blake3Pure tblBytes = b₀ ∧
                               Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
                               tRole.check = .ok () ∧
                               IxVM.Consistency.AllBound tRole ∧
                               (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
                                 (bindBlobs ++ entryBlobs.flatten) env s) ∧
                               Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
                               @Ix.Kernel.Consistent .anon env))))))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
    (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
  let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
    (fun _ _ => False) view hashedBlobs refs b₀
    (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, htree, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  refine (prob_mono (fun r l ⟨hacc, hBad⟩ => ?_) _ _).trans hprob
  refine ⟨hacc, Classical.byContradiction fun hNotFails => ?_⟩
  rcases hBad with hFull | ⟨bindRef, b, shardSpecs, hPart, hCoh, hNotGlue⟩ |
      ⟨assumed, S, mode, hDis, hPart, hS, hRoleSpecBind, hSeedsAlign, hCidx, hCoh, t, hNotMod⟩
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails hΩ hNotFails hPart hCoh)
  · obtain ⟨_, bindingSpec, _, _, _, hBindDe, _⟩ := hPart.binding_exists
    have hbSize := claimDe_binding_b_size hBindDe
    have hCohCompiled := pcdCompiledPartitionCoherence hΩ hbSize (assumed := assumed)
      hRoleSpecBind hSeedsAlign hCidx hCoh
    exact hNotMod (pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model hΩ hDis hNotFails hPart hCohCompiled hS t)

/-- **Track 6 Part B Concrete `CompiledLeaf` + `PartitionGlue.compiledPartitionCoherence_of_partitionGlue`
Sharded-Tree Headline (Default `2^39`, `strictOk = true`, over `VmChildStatement`):** -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
    let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False) view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
            prob (fun r l => r.2 = true ∧
                (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (root r.1) d l ∨
                 (∃ (bindRef : ByteArray) (b : _root_.Address)
                    (shardSpecs : List (ByteArray × Ix.Claim)),
                    PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                    (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                      IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent Ix.Kernel.VSet.{u} pBind b shards) ∧
                    ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs) ∨
                 (∃ (assumed : Bool) (S : _root_.Address → Prop)
                    (mode : _root_.Aggr.ValidatorMode _root_.Address),
                    mode.isBindingDischarged = true ∧
                    PcdTreeClosedPartition kA kV idxV ch (root r.1) d l b₀ assumed view entries ∧
                    (∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) ∧
                    (∀ (tblBytes : ByteArray) (rtB : WRoleTable),
                      _root_.Address.blake3Pure tblBytes = b₀ →
                      IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
                      IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
                      IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
                      ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole) ∧
                    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
                        (p : IxCCAiur.IxVM.VerifyParams) (seeds : List DigestWords),
                      e ∈ entries →
                      Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
                      IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
                      ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds) ∧
                    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
                        (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
                        (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant)
                        (ms : Array Ixon.MutConst),
                      e ∈ entries → ParamsByteListOk p →
                      (let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
                       IxCCAiur.IxVM.verify p dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1) →
                      p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
                      Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
                      c.info = .muts ms →
                      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
                      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j) ∧
                    (∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
                        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                      shards.map (fun s => (s.claimBytes, s.claim)) =
                        entries.map (fun e => (e.claimBytes, e.claim)) →
                      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b₀ shards →
                      IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent Ix.Kernel.VSet.{u} pB b₀ shards) ∧
                    ∃ (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                        (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))),
                      ¬ ((∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
                         (∀ x y, S x → sem.Dep x y → S y) ∧
                         _root_.Aggr.AggrDerivation19 sem batchClaim
                           (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
                         _root_.Aggr.AggrNodeHolds sem
                           (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
                         t.dynamicLinkDischarges = 0 ∧
                         (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
                             (entryBlobs : List (List ByteArray)),
                           (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b₀)) ∧
                           PcdLeafRunOk hΩ b₀ (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
                           List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b₀ e.claimDigest blobs) entries entryBlobs ∧
                           (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
                               (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
                             ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
                               tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
                               _root_.Address.blake3Pure tblBytes = b₀ ∧
                               Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
                               tRole.check = .ok () ∧
                               IxVM.Consistency.AllBound tRole ∧
                               (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
                                 (bindBlobs ++ entryBlobs.flatten) env s) ∧
                               Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
                               @Ix.Kernel.Consistent .anon env))))))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀


/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for Track 6 Part B Sharded-Glue (`rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_aggr_sharded_glue_concrete_kappa_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                ∃ (bindRef : ByteArray) (b : _root_.Address)
                  (shardSpecs : List (ByteArray × Ix.Claim)),
                  PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                  (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                    shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                    IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                    @IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent.{u + 1} Ix.Kernel.VSet.{u}
                      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
                  ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  obtain ⟨hMod, hpinF, hclV, hchkV, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work hκ
  obtain ⟨Valid, ch, hV, -, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hLeafV, hG, hVm, ?_⟩
  exact compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 hprob hκ (Nat.cast_nonneg _)

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for Track 6 Part B Sharded-Glue (`2^39`):** -/
theorem compiled_ixvm_driver_aggr_sharded_glue_concrete_kappa_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                ∃ (bindRef : ByteArray) (b : _root_.Address)
                  (shardSpecs : List (ByteArray × Ix.Claim)),
                  PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                  (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                    shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                    IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                    @IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent.{u + 1} Ix.Kernel.VSet.{u}
                      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
                  ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_sharded_glue_concrete_kappa_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for Track 6 Part B
`CompiledLeaf` + `PartitionGlue` Sharded-Tree (`rowCap ≤ 2^39`):** -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_concrete_kappa_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
    let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False) view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
            let p := prob (fun r l => r.2 = true ∧
                (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (root r.1) d l ∨
                 (∃ (bindRef : ByteArray) (b : _root_.Address)
                    (shardSpecs : List (ByteArray × Ix.Claim)),
                    PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                    (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                      IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent Ix.Kernel.VSet.{u} pBind b shards) ∧
                    ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs) ∨
                 (∃ (assumed : Bool) (S : _root_.Address → Prop)
                    (mode : _root_.Aggr.ValidatorMode _root_.Address),
                    mode.isBindingDischarged = true ∧
                    PcdTreeClosedPartition kA kV idxV ch (root r.1) d l b₀ assumed view entries ∧
                    (∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) ∧
                    (∀ (tblBytes : ByteArray) (rtB : WRoleTable),
                      _root_.Address.blake3Pure tblBytes = b₀ →
                      IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
                      IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
                      IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
                      ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole) ∧
                    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
                        (p : IxCCAiur.IxVM.VerifyParams) (seeds : List DigestWords),
                      e ∈ entries →
                      Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
                      IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
                      ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds) ∧
                    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
                        (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
                        (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant)
                        (ms : Array Ixon.MutConst),
                      e ∈ entries → ParamsByteListOk p →
                      (let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
                       IxCCAiur.IxVM.verify p dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1) →
                      p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
                      Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
                      c.info = .muts ms →
                      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
                      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j) ∧
                    (∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
                        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                      shards.map (fun s => (s.claimBytes, s.claim)) =
                        entries.map (fun e => (e.claimBytes, e.claim)) →
                      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b₀ shards →
                      IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent Ix.Kernel.VSet.{u} pB b₀ shards) ∧
                    ∃ (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                        (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))),
                      ¬ ((∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
                         (∀ x y, S x → sem.Dep x y → S y) ∧
                         _root_.Aggr.AggrDerivation19 sem batchClaim
                           (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
                         _root_.Aggr.AggrNodeHolds sem
                           (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
                         t.dynamicLinkDischarges = 0 ∧
                         (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
                             (entryBlobs : List (List ByteArray)),
                           (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b₀)) ∧
                           PcdLeafRunOk hΩ b₀ (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
                           List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b₀ e.claimDigest blobs) entries entryBlobs ∧
                           (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
                               (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
                             ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
                               tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
                               _root_.Address.blake3Pure tblBytes = b₀ ∧
                               Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
                               tRole.check = .ok () ∧
                               IxVM.Consistency.AllBound tRole ∧
                               (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
                                 (bindBlobs ++ entryBlobs.flatten) env s) ∧
                               Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
                               @Ix.Kernel.Consistent .anon env))))))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  obtain ⟨hMod, hpinF, hclV, hchkV, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, htree, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work hκ
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  exact compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 hprob hκ (Nat.cast_nonneg _)

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for Track 6 Part B
`CompiledLeaf` + `PartitionGlue` Sharded-Tree (`2^39`):** -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_concrete_kappa_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
    let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False) view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
            let p := prob (fun r l => r.2 = true ∧
                (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (root r.1) d l ∨
                 (∃ (bindRef : ByteArray) (b : _root_.Address)
                    (shardSpecs : List (ByteArray × Ix.Claim)),
                    PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                    (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                      IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent Ix.Kernel.VSet.{u} pBind b shards) ∧
                    ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs) ∨
                 (∃ (assumed : Bool) (S : _root_.Address → Prop)
                    (mode : _root_.Aggr.ValidatorMode _root_.Address),
                    mode.isBindingDischarged = true ∧
                    PcdTreeClosedPartition kA kV idxV ch (root r.1) d l b₀ assumed view entries ∧
                    (∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) ∧
                    (∀ (tblBytes : ByteArray) (rtB : WRoleTable),
                      _root_.Address.blake3Pure tblBytes = b₀ →
                      IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
                      IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
                      IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
                      ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole) ∧
                    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
                        (p : IxCCAiur.IxVM.VerifyParams) (seeds : List DigestWords),
                      e ∈ entries →
                      Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
                      IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
                      ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds) ∧
                    (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
                        (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
                        (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant)
                        (ms : Array Ixon.MutConst),
                      e ∈ entries → ParamsByteListOk p →
                      (let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
                       IxCCAiur.IxVM.verify p dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1) →
                      p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
                      Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
                      c.info = .muts ms →
                      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
                      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j) ∧
                    (∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
                        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                      shards.map (fun s => (s.claimBytes, s.claim)) =
                        entries.map (fun e => (e.claimBytes, e.claim)) →
                      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b₀ shards →
                      IxCCAiur.IxVM.PartitionGlue.PartitionOrderedCoherent Ix.Kernel.VSet.{u} pB b₀ shards) ∧
                    ∃ (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                        (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))),
                      ¬ ((∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
                         (∀ x y, S x → sem.Dep x y → S y) ∧
                         _root_.Aggr.AggrDerivation19 sem batchClaim
                           (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
                         _root_.Aggr.AggrNodeHolds sem
                           (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
                         t.dynamicLinkDischarges = 0 ∧
                         (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
                             (entryBlobs : List (List ByteArray)),
                           (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b₀)) ∧
                           PcdLeafRunOk hΩ b₀ (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
                           List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b₀ e.claimDigest blobs) entries entryBlobs ∧
                           (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
                               (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
                             ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
                               tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
                               _root_.Address.blake3Pure tblBytes = b₀ ∧
                               Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
                               tRole.check = .ok () ∧
                               IxVM.Consistency.AllBound tRole ∧
                               (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
                                 (bindBlobs ++ entryBlobs.flatten) env s) ∧
                               Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
                               @Ix.Kernel.Consistent .anon env))))))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_concrete_kappa_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-! ## Section 7B: `hCoh`-Free Topological Partition Coherence (`Sq8PartitionCoherence.TopoShardOrdered`) PCD Headlines -/

section TopoOrderedSharded

/-- **`hCoh`-free `CompiledPartitionCoherence.{u + 1}` builder** via `Sq8PartitionCoherence`:
replaces `PartitionOrderedCoherent` in `pcdCompiledPartitionCoherence` with structural
`Sq8PartitionCoherence.TopoShardOrdered`. -/
theorem pcdCompiledPartitionCoherence_of_topoOrdered
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {b : _root_.Address} (hbSize : b.hash.size = 32)
    {assumed : Bool} {view : IxVM.Refinement.View}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    (hRoleSpecBind : ∀ (tblBytes : ByteArray) (rtB : WRoleTable),
      _root_.Address.blake3Pure tblBytes = b →
      IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
      IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
      IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
      ∃ t, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB t)
    (hSeedsAlign : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
      (p : IxCCAiur.IxVM.VerifyParams) (seeds : List DigestWords),
      e ∈ entries →
      Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
      IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
      ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds)
    (hCidx : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
      (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address) (raw : IxCCAiur.IxVM.Wire.ByteList)
      (c : Ixon.Constant) (ms : Array Ixon.MutConst),
      e ∈ entries →
      ParamsByteListOk p →
      (let d := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
       IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) →
      p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
      Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j)
    (hTopo : ∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b shards →
      @IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pB b shards) :
    Ix.Cert.Aggr.CompiledLeaf.CompiledPartitionCoherence.{u + 1}
      (PcdRawVerdict hΩ b) b assumed view entries := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact pcdCompiledPartitionCoherence hΩ hbSize hRoleSpecBind hSeedsAlign hCidx
    (fun pB bindingBytes shards hMap hVP =>
      IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
        Ix.Kernel.VSet.{u} (hTopo pB bindingBytes shards hMap hVP))

/-- **`hCoh`-free deterministic PCD-tree sharded partition gluing** via `TopoShardOrdered`. -/
theorem shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l)
    {bindRef : ByteArray} {b : _root_.Address} {shardSpecs : List (ByteArray × Ix.Claim)}
    (hPart : PcdShardedPartitionWitness kA kV idxV ch n₀ d l bindRef b shardSpecs)
    (hTopo : ∀ (pBind : IxCCAiur.IxVM.VerifyParams)
        (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
      @IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) :
    ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact shardedPartitionGluedOutcome_of_not_fullFails hΩ hNotFails hPart
    (fun pBind shards hMap hVP =>
      IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
        Ix.Kernel.VSet.{u} (hTopo pBind shards hMap hVP))

/-- **`hCoh`-free `PinnedAcceptedAggrTree` sharded model bridge** via `TopoShardOrdered`. -/
theorem pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model_topoOrdered
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {hashedBlobs refs : List ByteArray}
    {Dep : _root_.Address → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    {b : _root_.Address} (hbSize : b.hash.size = 32)
    {assumed : Bool} {view : IxVM.Refinement.View}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry} {S : _root_.Address → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l)
    (hPart : PcdTreeClosedPartition kA kV idxV ch n₀ d l b assumed view entries)
    (hRoleSpecBind : ∀ (tblBytes : ByteArray) (rtB : WRoleTable),
      _root_.Address.blake3Pure tblBytes = b →
      IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
      IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
      IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
      ∃ t, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB t)
    (hSeedsAlign : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
      (p : IxCCAiur.IxVM.VerifyParams) (seeds : List DigestWords),
      e ∈ entries →
      Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
      IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
      ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds)
    (hCidx : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
      (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address) (raw : IxCCAiur.IxVM.Wire.ByteList)
      (c : Ixon.Constant) (ms : Array Ixon.MutConst),
      e ∈ entries →
      ParamsByteListOk p →
      (let d := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
       IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1) →
      p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
      Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j)
    (hTopo : ∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b shards →
      @IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pB b shards)
    (hS : ∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    (t : AggregateSpec.PinnedAcceptedAggrTree
      (pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b
        (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep)
      (pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False) (fun _ _ => False)
        view hashedBlobs refs b (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries))
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
    let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False) view hashedBlobs refs b
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
    (∀ x y, S x → sem.Dep x y → S y) ∧
    _root_.Aggr.AggrDerivation19 sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
    _root_.Aggr.AggrNodeHolds sem
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
    t.dynamicLinkDischarges = 0 ∧
    (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
        (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      PcdLeafRunOk hΩ b (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b e.claimDigest blobs) entries entryBlobs ∧
      (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
          _root_.Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
            (bindBlobs ++ entryBlobs.flatten) env s) ∧
          Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
          @Ix.Kernel.Consistent .anon env)) :=
  pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model hΩ hDis hNotFails hPart
    (pcdCompiledPartitionCoherence_of_topoOrdered hΩ hbSize hRoleSpecBind hSeedsAlign hCidx hTopo)
    hS t

/-- **Combined `hCoh`-free `VSet.{u}` + `TopoShardOrdered` Sharded Gluing + `CompiledLeaf`
Depth-`d` Failure Event (`PcdCompiledLeafShardedTopoFails`):**
captures all three simultaneous guarantees on an accepted depth-`d` PCD tree:
1. Full single-leaf and two-run `VSet.{u}` consistency + 3-way run-hashed `no-False`
   (`CompiledIxVMVSetFullConsumerFails`),
2. Direct `PartitionGlue.gluePartition_actually_hashed_byte_tied` gluing under structural
   `Sq8PartitionCoherence.TopoShardOrdered` (`ShardedPartitionGluedOutcome`), AND
3. Concrete `CompiledLeaf` sharded `PinnedAcceptedAggrTree` kernel model (`AggrDerivation19`,
   `AggrNodeHolds`, `t.dynamicLinkDischarges = 0`, `SeedStoredAt`,
   `Nonempty (Ix.Kernel.Model VSet.{u} env) ∧ Consistent env` modulo run/view BLAKE3 collision)
   under structural `Sq8PartitionCoherence.TopoShardOrdered`. -/
def PcdCompiledLeafShardedTopoFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
    (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
  let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
    (fun _ _ => False) view hashedBlobs refs b₀
    (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
  CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l ∨
  (∃ (bindRef : ByteArray) (b : _root_.Address)
      (shardSpecs : List (ByteArray × Ix.Claim)),
      PcdShardedPartitionWitness kA kV idxV ch n₀ d l bindRef b shardSpecs ∧
      (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
          (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
        shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
        IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
        IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pBind b shards) ∧
      ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs) ∨
  (∃ (assumed : Bool) (S : _root_.Address → Prop)
      (mode : _root_.Aggr.ValidatorMode _root_.Address),
      mode.isBindingDischarged = true ∧
      PcdTreeClosedPartition kA kV idxV ch n₀ d l b₀ assumed view entries ∧
      (∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) ∧
      (∀ (tblBytes : ByteArray) (rtB : WRoleTable),
        _root_.Address.blake3Pure tblBytes = b₀ →
        IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
        IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
        IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
        ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole) ∧
      (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
          (p : IxCCAiur.IxVM.VerifyParams) (seeds : List DigestWords),
        e ∈ entries →
        Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
        IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
        ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds) ∧
      (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
          (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
          (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant)
          (ms : Array Ixon.MutConst),
        e ∈ entries → ParamsByteListOk p →
        (let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
         IxCCAiur.IxVM.verify p dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1) →
        p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
        Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
        c.info = .muts ms →
        ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
        ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j) ∧
      (∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
          (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
        shards.map (fun s => (s.claimBytes, s.claim)) =
          entries.map (fun e => (e.claimBytes, e.claim)) →
        IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b₀ shards →
        IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pB b₀ shards) ∧
      ∃ (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
          (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))),
        ¬ ((∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
           (∀ x y, S x → sem.Dep x y → S y) ∧
           _root_.Aggr.AggrDerivation19 sem batchClaim
             (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
           _root_.Aggr.AggrNodeHolds sem
             (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
           t.dynamicLinkDischarges = 0 ∧
           (∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
               (entryBlobs : List (List ByteArray)),
             (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b₀)) ∧
             PcdLeafRunOk hΩ b₀ (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
             List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b₀ e.claimDigest blobs) entries entryBlobs ∧
             (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
                 (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
               ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
                 tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
                 _root_.Address.blake3Pure tblBytes = b₀ ∧
                 Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
                 tRole.check = .ok () ∧
                 IxVM.Consistency.AllBound tRole ∧
                 (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
                   (bindBlobs ++ entryBlobs.flatten) env s) ∧
                 Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
                 @Ix.Kernel.Consistent .anon env))))

/-- Deterministic tree soundness: if `¬ CompiledIxVMVSetFullConsumerFails` holds, then the entire
3-way `PcdCompiledLeafShardedTopoFails` event is ruled out. -/
theorem not_pcdCompiledLeafShardedTopoFails_of_not_fullFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
        kA kV idxV ch n₀ d l := by
  rintro (hFull | ⟨bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩ |
      ⟨assumed, S, mode, hDis, hPart, hS, hRoleSpecBind, hSeedsAlign, hCidx, hTopo, t, hNotMod⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered hΩ hNotFails hPart hTopo)
  · obtain ⟨_, bindingSpec, _, _, _, hBindDe, _⟩ := hPart.binding_exists
    have hbSize := claimDe_binding_b_size hBindDe
    exact hNotMod (pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model_topoOrdered hΩ hbSize hDis
      hNotFails hPart hRoleSpecBind hSeedsAlign hCidx hTopo hS t)

/-- Deterministic tree soundness: if every node at depth `≤ d` is valid and every valid kind-0 node
satisfies `CompiledIxVMLeafValidFullVSet`, then `CompiledIxVMVSetFullConsumerFails` is false. -/
theorem not_compiledIxVMVSetFullConsumerFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) :
    ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l := by
  rintro (⟨p, n, dd, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hpB, hnB, hVB, hclB, hpA, hnA, hVA, hclA, hnot⟩)
  · exact hnot (hleaf l n (hall p n hp hn) hV hV dd hcl)
  · have hB := hleaf l nB (hall pB nB hpB hnB) hVB hVB dB hclB
    have hA := hleaf l nA (hall pA nA hpA hnA) hVA hVA dA hclA
    exact hnot (ixvmVSetFullTwoRunConclusion_of_conclusions hΩ hB.1.1 hA.1.1)

/-- Deterministic tree soundness for `PcdCompiledLeafShardedTopoFails`: any all-valid depth-`≤ d`
tree whose valid kind-0 leaves satisfy `CompiledIxVMLeafValidFullVSet` rules out the entire 3-way
`VSet.{u}` + `TopoShardOrdered` sharded failure event (for both compiled AND handwritten
aggregators). -/
theorem not_pcdCompiledLeafShardedTopoFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) :
    ¬ PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
        kA kV idxV ch n₀ d l :=
  not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ
    (not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall hleaf)

/-- **`hCoh`-Free Sharded-Glue 123-Bit PCD Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
replaces `PartitionOrderedCoherent` with structural `Sq8PartitionCoherence.TopoShardOrdered`. -/
theorem compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                ∃ (bindRef : ByteArray) (b : _root_.Address)
                  (shardSpecs : List (ByteArray × Ix.Claim)),
                  PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                  (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                    shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                    IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                    @IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
                  ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hclV, hchkV, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  refine (prob_mono (fun r l ⟨hacc, bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩ =>
    ⟨hacc, bindRef, b, shardSpecs, hPart,
      fun pBind shards hMap hVP =>
        IxCC.AiurBackend.Sq8PartitionCoherence.partitionOrderedCoherent_of_topoOrdered
          Ix.Kernel.VSet.{u} (hTopo pBind shards hMap hVP),
      hNotGlue⟩) _ _).trans hprob

/-- **`hCoh`-Free Sharded-Glue 123-Bit PCD Headline (Default `2^39`, `strictOk = true`,
over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                ∃ (bindRef : ByteArray) (b : _root_.Address)
                  (shardSpecs : List (ByteArray × Ix.Claim)),
                  PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                  (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                    shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                    IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                    @IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
                  ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **`hCoh`-Free Concrete `CompiledLeaf` + `Sq8PartitionCoherence.TopoShardOrdered` Sharded-Tree
123-Bit PCD Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
replaces `PartitionOrderedCoherent` with structural `TopoShardOrdered` across the entire 3-way
`PcdCompiledLeafShardedTopoFails` event (full `VSet.{u}` single/two-run consistency + 3-way
`no-False`, `ShardedPartitionGluedOutcome`, and `CompiledLeaf` `PinnedAcceptedAggrTree` sharded
kernel model). -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
    let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False) view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
    (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
  let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
    (fun _ _ => False) view hashedBlobs refs b₀
    (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, htree, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  refine (prob_mono (fun r l ⟨hacc, hBad⟩ =>
    ⟨hacc, Classical.byContradiction fun hNotFails =>
      not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ hNotFails hBad⟩) _ _).trans hprob

/-- **`hCoh`-Free Concrete `CompiledLeaf` + `Sq8PartitionCoherence.TopoShardOrdered` Sharded-Tree
123-Bit PCD Headline (Default `2^39`, `strictOk = true`, over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    let sem := pcdCompiledLeafShardedAggrSemantics.{u} cfg view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) Dep
    let batchClaim := pcdShardedBatchClaim.{u} Dep (fun _ _ => False) (fun _ _ => False)
      (fun _ _ => False) view hashedBlobs refs b₀
      (Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for `hCoh`-Free Sharded-Glue
(`rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_concrete_kappa_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                ∃ (bindRef : ByteArray) (b : _root_.Address)
                  (shardSpecs : List (ByteArray × Ix.Claim)),
                  PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                  (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                    shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                    IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                    @IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
                  ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  obtain ⟨hMod, hpinF, hclV, hchkV, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work hκ
  obtain ⟨Valid, ch, hV, -, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hLeafV, hG, hVm, ?_⟩
  exact compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 hprob hκ (Nat.cast_nonneg _)

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for `hCoh`-Free Sharded-Glue
(Default `2^39`).** -/
theorem compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_concrete_kappa_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                ∃ (bindRef : ByteArray) (b : _root_.Address)
                  (shardSpecs : List (ByteArray × Ix.Claim)),
                  PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                  (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                    shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                    IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                    @IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
                  ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_concrete_kappa_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for `hCoh`-Free `CompiledLeaf`
Sharded-Tree (`rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_concrete_kappa_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work hκ
  obtain ⟨Valid, ch, hV, -, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hLeafV, hG, hVm, ?_⟩
  exact compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 hprob hκ (Nat.cast_nonneg _)

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for `hCoh`-Free `CompiledLeaf`
Sharded-Tree (Default `2^39`).** -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_concrete_kappa_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_concrete_kappa_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

end TopoOrderedSharded

/-! ## Section 7C: Production Handwritten Aggregator (`MultiStark::ix_aggr` & `FixedIxvmKey`) × Certified Compiled IxVM + `VSet.{u}` + `TopoShardOrdered` 123-Bit Depth-`d` PCD -/

section HandwrittenAggrCompiledIxVM

/-- **Production Handwritten Aggregator (`MultiStark.aggregateProgram`) × Driver-Certified
Compiled IxVM (`--params-entry` 8-field ABI) + `VSet.{u}` + `TopoShardOrdered` 123-Bit Depth-`d`
PCD Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Instantiates `Ix.Cert.Aggr.HandwrittenAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123` on
the production handwritten 19-shape aggregator `MultiStark.aggregateProgram` (pinning
`AggregateProgramAstPinned` and `RecursionVerifierAstPinned`) with driver-certified compiled IxVM
leaves (`strictOk = true`, `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`,
`IxVMKeyPinFacts`), discharging the full 3-way `PcdCompiledLeafShardedTopoFails` event (full
single/two-run `VSet.{u}` consistency & 3-way run-hashed `no-False`, `hCoh`-free
`TopoShardOrdered` `ShardedPartitionGluedOutcome`, and `hCoh`-free `TopoShardOrdered`
`CompiledLeaf` `PinnedAcceptedAggrTree` sharded kernel model) at
`≤ work / 2^123 + ∑ k : Fin d, κ k Q`. -/
theorem compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    -- Production handwritten aggregator (`MultiStark.aggregateProgram`)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    -- Driver-certified compiled IxVM leaf (`strictOk`, parametric `rowCap ≤ 2^39`)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hMand := (strictOk_parts_e2e hStrict).1
  have hPtr := (strictOk_parts_e2e hStrict).2
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨certV.toModulesArtifact l.prepared hentries⟩
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hpinF, hclV, hchkV⟩ := compiledIxVMKeyPin_facts_e2e hsV hdecV hfixedV hpinV
  obtain ⟨_, _, hpinV1, -, -, -, hcongV, -, -⟩ := deployed_family hdecV hchkV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source l.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids)
      certV (bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq hMand hPtr) hDepthCap hHfuel
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt =>
      compiledIxVMLeafValidFullVSet_of_valid hΩ
        (compiledIxVMLeafValid_of_vmChildStatementWithCap.{u + 1} Ix.Kernel.VSet.{u}
          hProgV hbV hexV hkV hsV hrootV hStmt)
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA,
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
    (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) d
    (fun Valid ch l n₀ hall hleaf _ _ => not_pcdCompiledLeafShardedTopoFails_of_valid hΩ hall hleaf)
    A adv Q hQ root hcl W hW

/-- **Production Handwritten Aggregator (`MultiStark.aggregateProgram`) × Driver-Certified
Compiled IxVM + `VSet.{u}` + `TopoShardOrdered` 123-Bit PCD Headline (Default `2^39`,
`strictOk = true`, over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for Production Handwritten
`MultiStark.aggregateProgram` × Certified Compiled IxVM + `TopoShardOrdered` (`rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_concrete_kappa_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work hκ
  obtain ⟨Valid, ch, hV, hG, hVm, hprob⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK A adv Q hQ root hcl W hW d
  exact ⟨Valid, ch, hV, hG, hVm, compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 hprob hκ (Nat.cast_nonneg _)⟩

/-- **Production Fixed-Leaf-VK Handwritten Aggregator
(`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) × Driver-Certified Compiled IxVM
(`--params-entry` 8-field ABI) + `VSet.{u}` + `TopoShardOrdered` 123-Bit Depth-`d` PCD Headline
(Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Instantiates `Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123` on
the production fixed-VK aggregator `progA` (pinning `FixedIxvmAggregateProgramAstPinned progA = true`
including the fail-closed `2^39` `assert_row_budget_fixed` body, AND
`RecursionVerifierAstPinned MultiStark.recursionProgram = true`) with driver-certified compiled IxVM
leaves (`strictOk = true`, `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`,
`IxVMKeyPinFacts`), discharging the full 3-way `PcdCompiledLeafShardedTopoFails` event at
`≤ work / 2^123 + ∑ k : Fin d, κ k Q`. -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    -- Production fixed-VK handwritten aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure`)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    -- Driver-certified compiled IxVM leaf (`strictOk`, parametric `rowCap ≤ 2^39`)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hMand := (strictOk_parts_e2e hStrict).1
  have hPtr := (strictOk_parts_e2e hStrict).2
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨certV.toModulesArtifact l.prepared hentries⟩
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hpinF, hclV, hchkV⟩ := compiledIxVMKeyPin_facts_e2e hsV hdecV hfixedV hpinV
  obtain ⟨_, _, hpinV1, -, -, -, hcongV, -, -⟩ := deployed_family hdecV hchkV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source l.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids)
      certV (bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq hMand hPtr) hDepthCap hHfuel
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt =>
      compiledIxVMLeafValidFullVSet_of_valid hΩ
        (compiledIxVMLeafValid_of_vmChildStatementWithCap.{u + 1} Ix.Kernel.VSet.{u}
          hProgV hbV hexV hkV hsV hrootV hStmt)
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123
      hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA,
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
    (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) d
    (fun Valid ch l n₀ hall hleaf _ _ => not_pcdCompiledLeafShardedTopoFails_of_valid hΩ hall hleaf)
    A adv Q hQ root hcl W hW

/-- **Production Fixed-Leaf-VK Handwritten Aggregator (`FixedIxvmKey`) × Driver-Certified Compiled
IxVM + `VSet.{u}` + `TopoShardOrdered` 123-Bit PCD Headline (Default `2^39`, `strictOk = true`,
over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for Production Fixed-Leaf-VK
Handwritten Aggregator (`FixedIxvmKey`) × Certified Compiled IxVM + `TopoShardOrdered`
(`rowCap ≤ 2^39`).** -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_concrete_kappa_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work hκ
  obtain ⟨Valid, ch, hV, hG, hVm, hprob⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK A adv Q hQ root hcl W hW d
  exact ⟨Valid, ch, hV, hG, hVm, compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 hprob hκ (Nat.cast_nonneg _)⟩

end HandwrittenAggrCompiledIxVM

/-! ## Section 7D: Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered` 123-Bit Depth-`d` PCD Headlines -/

section CatalogRootE2E

private theorem pinnedAcceptedAggrTree_catalog_zero_dynamicLinkDischarges_aux
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {stmt} (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim stmt) :
    ∀ (members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop),
      stmt = .catalogStmt members → t.dynamicLinkDischarges = 0 := by
  induction t with
  | wrap _ _ sub ih =>
    intro members hEq
    exact ih members hEq
  | catalogJoin _ _ tL tR hSL hSR _ ihL ihR =>
    intro _ _
    have hUL : ∀ m : _root_.Aggr.ValidatorMode _root_.Address,
        m.isBindingDischarged = true → m.isLinked = false := by
      intro m hm
      cases m <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged,
        _root_.Aggr.ValidatorMode.isLinked] at hm ⊢
    have hZeroL : tL.dynamicLinkDischarges = 0 := by
      rcases hSL with ⟨mode, S, Ax, hEq, hDis, _⟩ | hEq
      · subst hEq
        exact tL.unlinked_zero_dynamicLinkDischarges (hUL mode hDis)
      · exact ihL _ hEq
    have hZeroR : tR.dynamicLinkDischarges = 0 := by
      rcases hSR with ⟨mode, S, Ax, hEq, hDis, _⟩ | hEq
      · subst hEq
        exact tR.unlinked_zero_dynamicLinkDischarges (hUL mode hDis)
      · exact ihR _ hEq
    simp [AggregateSpec.PinnedAcceptedAggrTree.dynamicLinkDischarges, hZeroL, hZeroR]
  | leaf _ _ | bindingLeaf _ _ | evalDischargerLeaf _ _
  | pairFlat _ _ _ _ _ _ _ _ _ | pairStructural _ _ _ _ _ _ _ _ _
  | rangeLeaf _ _ _ | rangeJoin _ _ _ _ | rangeRoot _ _ _ _ _
  | dischargeBinding _ _ _ _ _ | crossBinding _ _ _ _ _ _ _ _ _ _
  | dynamicLink _ _ _ _ _ _ | dischargeEvalStep _ _ _ _ _ _ _
  | dischargeEvalAll _ _ _ _ _ _ _ | dischargeEvalLinkedFinal _ _ _ _ _ _ _
  | dischargeEvalViaDynamicLink _ _ _ _ _ _ _ _ =>
    intro _ hEq
    cases hEq

/-- Every `PinnedAcceptedAggrTree` rooted at Shape 16 (`Catalog`) contains zero Shape 18 Mode 3a
external dynamic-circuit discharges (`t.dynamicLinkDischarges = 0`). -/
theorem pinnedAcceptedAggrTree_catalog_zero_dynamicLinkDischarges
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop}
    (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim (.catalogStmt members)) :
    t.dynamicLinkDischarges = 0 :=
  pinnedAcceptedAggrTree_catalog_zero_dynamicLinkDischarges_aux t members rfl

/-- **Per-Member Concrete `VSet.{u}` Sharded Kernel Model Builder (Arbitrary Member Binding `b`):**
Given `¬ CompiledIxVMVSetFullConsumerFails` and ANY closed `TopoShardOrdered` compiled-IxVM
partition `PcdTreeClosedPartition` at an arbitrary member binding `b` (as found in multi-member
`.ixc` catalogs combining distinct Lean toolchains), extracts concrete `bindingBytes`, `bindBlobs`,
`entryBlobs`, and EITHER a run/view BLAKE3 collision OR an admitted fully-bound `RoleTable` at `b`
with a concrete `VSet.{u}` `Model`, `Consistent env`, and `SeedStoredAt` covering every `s ∈ S`. -/
theorem pcdTreeClosedPartition_compiledLeaf_model_topoOrdered
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {ch : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    {b : _root_.Address} {assumed : Bool} {view : IxVM.Refinement.View}
    {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry} {S : _root_.Address → Prop}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l)
    (hPart : PcdTreeClosedPartition kA kV idxV ch n₀ d l b assumed view entries)
    (hS : ∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries)
    (hRoleSpecBind : ∀ (tblBytes : ByteArray) (rtB : WRoleTable),
      _root_.Address.blake3Pure tblBytes = b →
      IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
      IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
      IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
      ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole)
    (hSeedsAlign : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
      (p : IxCCAiur.IxVM.VerifyParams) (seeds : List DigestWords),
      e ∈ entries →
      Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
      IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
      ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds)
    (hCidx : ∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
      (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address) (raw : IxCCAiur.IxVM.Wire.ByteList)
      (c : Ixon.Constant) (ms : Array Ixon.MutConst),
      e ∈ entries →
      ParamsByteListOk p →
      (let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
       IxCCAiur.IxVM.verify p dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1) →
      p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
      Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
      c.info = .muts ms →
      ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
      ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j)
    (hTopo : ∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
      shards.map (fun s => (s.claimBytes, s.claim)) =
        entries.map (fun e => (e.claimBytes, e.claim)) →
      IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b shards →
      @IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pB b shards) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    ∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
      (entryBlobs : List (List ByteArray)),
      (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
      PcdLeafRunOk hΩ b (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
      List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b e.claimDigest blobs) entries entryBlobs ∧
      (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
          (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
        ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
          tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
          _root_.Address.blake3Pure tblBytes = b ∧
          Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
          tRole.check = .ok () ∧
          IxVM.Consistency.AllBound tRole ∧
          (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
            (bindBlobs ++ entryBlobs.flatten) env s) ∧
          Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
          @Ix.Kernel.Consistent .anon env) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨bindingBytes, bindingSpec, pB, nB, dB, hBindDe, hpB, hnB, hVmB, hclB, hDigB⟩ :=
    hPart.binding_exists
  have hbSize := claimDe_binding_b_size hBindDe
  have hCoh := pcdCompiledPartitionCoherence_of_topoOrdered hΩ hbSize (assumed := assumed)
    hRoleSpecBind hSeedsAlign hCidx hTopo
  have hLeafB : IxVMVSetFullLeafConclusion hΩ dB :=
    Classical.byContradiction fun hnot =>
      hNotFails (Or.inl ⟨pB, nB, dB, hpB, hnB, hVmB, hclB, hnot⟩)
  obtain ⟨bindBlobs, hBindRun, hBindRes⟩ :=
    pcdRunOrVerdict_of_leafConclusion hΩ bindingBytes (.binding bindingSpec b) hBindDe hDigB hLeafB
  have hEntryExists : ∀ e ∈ entries,
      ∃ blobs : List ByteArray,
        PcdLeafRunOk hΩ b e.claimDigest blobs ∧
        Ix.Claim.de e.claimBytes = .ok e.claim ∧
        Ix.Cert.Aggr.InScopeConditionalTyping assumed e.claim ∧
        (∃ ctx, e.claim.context? = some ctx ∧ ctx.binding = b) ∧
        Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds ∧
        Ix.Cert.Aggr.ShardClaimAssumptions e.claim view e.asms ∧
        (Ix.Cert.Aggr.CompiledLeaf.RunHashedCollision blobs [e.claimBytes] ∨
          PcdRawVerdict hΩ b e.claimDigest e.claimBytes e.claim blobs) := by
    intro e he
    obtain ⟨hde, hsc, hctx, hseeds, hasms, pS, nS, dS, hpS, hnS, hVmS, hclS, hDigS⟩ :=
      hPart.entries_valid e he
    have hLeafS : IxVMVSetFullLeafConclusion hΩ dS :=
      Classical.byContradiction fun hnot =>
        hNotFails (Or.inl ⟨pS, nS, dS, hpS, hnS, hVmS, hclS, hnot⟩)
    obtain ⟨blobs, hrun, hres⟩ :=
      pcdRunOrVerdict_of_leafConclusion hΩ e.claimBytes e.claim hde hDigS hLeafS
    exact ⟨blobs, hrun, hde, hsc, hctx, hseeds, hasms, hres⟩
  obtain ⟨entryBlobs, hAll⟩ := exists_forall₂_of_forall_mem_b entries hEntryExists
  have hEntryRuns : List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b e.claimDigest blobs) entries entryBlobs :=
    forall₂_imp_b (fun _ _ h => h.1) hAll
  have hEntryBody := forall₂_imp_b (fun _ _ h => h.2) hAll
  refine ⟨bindingBytes, bindBlobs, entryBlobs, ⟨bindingSpec, hBindDe⟩, hBindRun, hEntryRuns, ?_⟩
  rcases hBindRes with hBindCol | hBindV
  · refine Or.inl (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision.of_runHashed (hBindCol.mono ?_ ?_))
    · intro x hx; exact List.mem_append_left entryBlobs.flatten hx
    · intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact List.mem_cons_self
  · rcases forall₂_collision_or_all_verdict_b hEntryBody with hEntryCol | hAllV
    · refine Or.inl (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision.of_runHashed (hEntryCol.mono ?_ ?_))
      · intro x hx; exact List.mem_append_right bindBlobs hx
      · intro y hy; exact List.mem_cons_of_mem bindingBytes hy
    · rcases hCoh.glue bindingBytes bindingSpec bindBlobs entryBlobs hBindDe hBindV hAllV
          hPart.dag_closed with hCol | hMod
      · exact Or.inl hCol
      · obtain ⟨tblBytes, tRole, env, hmem, hhash, hof, hchk, hall, hcov, hmodel, hcons⟩ :=
          @Ix.Cert.Aggr.CompiledLeaf.compiledLeafKernelModel_consistent.{u + 1}
            Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) _ _ _ hMod
        exact Or.inr ⟨tblBytes, tRole, env, hmem, hhash, hof, hchk, hall,
          fun s hs => hcov s ((hS s).mp hs), hmodel, hcons⟩

/-- **Combined Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered`
Depth-`d` Failure Event (`PcdCatalogVSetFails`):**
captures all three simultaneous guarantees on an accepted depth-`d` compiled-IxVM PCD tree for a
`.ixc` catalog root:
1. Full single-leaf and two-run `VSet.{u}` consistency + pure 3-way run-hashed `no-False` across
   every compiled-IxVM leaf and leaf-pair at depth `≤ d` (`CompiledIxVMVSetFullConsumerFails`),
2. Direct `PartitionGlue.gluePartition_actually_hashed_byte_tied` sharded gluing under structural
   `Sq8PartitionCoherence.TopoShardOrdered` (`ShardedPartitionGluedOutcome`) for EVERY member
   binding `b` in the depth-`≤ d` tree, AND
3. Full Shape-16 `Catalog` soundness (`AggrDerivation19`, `AggrNodeHolds`,
   `t.dynamicLinkDischarges = 0`, `∀ b S Ax, members (b, S, Ax) → ∀ x, S x → ValidElem b Ax x`
   under `WellFounded (fun y x => sem.Dep x y)` and `hStep`) TOGETHER WITH per-member unconditional
   (`Ax = ∅`) `CompiledLeaf` concrete `VSet.{u}` `Model` + `Consistent` + `SeedStoredAt` +
   `AllBound` (modulo run/view BLAKE3 collision) for EVERY unconditional catalog member `(b, S, ∅)`
   whose compiled-IxVM leaves form a `PcdTreeClosedPartition` under `TopoShardOrdered`. -/
def PcdCatalogVSetFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l ∨
  (∃ (bindRef : ByteArray) (b : _root_.Address)
      (shardSpecs : List (ByteArray × Ix.Claim)),
      PcdShardedPartitionWitness kA kV idxV ch n₀ d l bindRef b shardSpecs ∧
      (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
          (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
        shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
        IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
        IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pBind b shards) ∧
      ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs) ∨
  (∃ (members : (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop)
      (t : AggregateSpec.PinnedAcceptedAggrTree sem batchClaim (.catalogStmt members)),
      ¬ (_root_.Aggr.AggrDerivation19 sem batchClaim (.catalogStmt members) ∧
         _root_.Aggr.AggrNodeHolds sem (.catalogStmt members) ∧
         t.dynamicLinkDischarges = 0 ∧
         (∀ b S Ax, members (b, S, Ax) → ∀ x, S x → ValidElem b Ax x) ∧
         (∀ (b : _root_.Address) (S : _root_.Address → Prop)
            (assumed : Bool) (view : IxVM.Refinement.View)
            (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry),
           members (b, S, fun _ => False) →
           PcdTreeClosedPartition kA kV idxV ch n₀ d l b assumed view entries →
           (∀ x, S x ↔ x ∈ Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allSeeds entries) →
           (∀ (tblBytes : ByteArray) (rtB : WRoleTable),
             _root_.Address.blake3Pure tblBytes = b →
             IxCCAiur.IxVM.IxonWire.parseWRoleTableExact (IxCCAiur.IxVM.Wire.byteListOfByteArray tblBytes) = some rtB →
             IxCCAiur.IxVM.IxonWire.checkWRoleTable rtB = true →
             IxCCAiur.IxVM.IxonWire.allRolesBoundB rtB = true →
             ∃ tRole, IxCCAiur.IxVM.PartitionGlue.RoleTableRefinesSpec tblBytes rtB tRole) →
           (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
               (p : IxCCAiur.IxVM.VerifyParams) (seeds : List DigestWords),
             e ∈ entries →
             Ix.Cert.Aggr.ShardClaimSeeds e.claim view e.seeds →
             IxCCAiur.IxVM.PartitionGlue.shardSeedsOf p e.claim = some seeds →
             ∀ s ∈ e.seeds, s.hash.size = 32 ∧ IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ seeds) →
           (∀ (e : Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
               (p : IxCCAiur.IxVM.VerifyParams) (s : _root_.Address)
               (raw : IxCCAiur.IxVM.Wire.ByteList) (c : Ixon.Constant)
               (ms : Array Ixon.MutConst),
             e ∈ entries → ParamsByteListOk p →
             (let dS := IxCCAiur.IxVM.WireLift.digestWordsOfAddress (_root_.Address.blake3Pure e.claimBytes)
              IxCCAiur.IxVM.verify p dS.w0 dS.w1 dS.w2 dS.w3 dS.w4 dS.w5 dS.w6 dS.w7 = 1) →
             p.index.readConst (IxCCAiur.IxVM.WireLift.digestWordsOfAddress s) = some raw →
             Ixon.deConstantExact (IxCCAiur.IxVM.Wire.byteArrayOfByteList raw) = .ok c →
             c.info = .muts ms →
             ∀ (i : Nat) (ind : Ixon.Inductive), ms[i]? = some (Ixon.MutConst.indc ind) →
             ∀ j < ind.ctors.size, ∃ ct ∈ ind.ctors.toList, ct.cidx.toNat = j) →
           (∀ (pB : IxCCAiur.IxVM.VerifyParams) (bindingBytes : ByteArray)
               (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
             shards.map (fun s => (s.claimBytes, s.claim)) =
               entries.map (fun e => (e.claimBytes, e.claim)) →
             IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pB bindingBytes b shards →
             IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pB b shards) →
           ∃ (bindingBytes : ByteArray) (bindBlobs : List ByteArray)
             (entryBlobs : List (List ByteArray)),
             (∃ bindingSpec, Ix.Claim.de bindingBytes = .ok (.binding bindingSpec b)) ∧
             PcdLeafRunOk hΩ b (_root_.Address.blake3Pure bindingBytes) bindBlobs ∧
             List.Forall₂ (fun e blobs => PcdLeafRunOk hΩ b e.claimDigest blobs) entries entryBlobs ∧
             (Ix.Cert.Aggr.CompiledLeaf.RunOrViewCollision view (bindBlobs ++ entryBlobs.flatten)
                 (bindingBytes :: Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry.allBytes entries) ∨
               ∃ (tblBytes : ByteArray) (tRole : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon),
                 tblBytes ∈ bindBlobs ++ entryBlobs.flatten ∧
                 _root_.Address.blake3Pure tblBytes = b ∧
                 Ix.Kernel.RoleTable.ofBytes tblBytes = some tRole ∧
                 tRole.check = .ok () ∧
                 IxVM.Consistency.AllBound tRole ∧
                 (∀ s, S s → Ix.Cert.Aggr.CompiledLeaf.SeedStoredAt tRole
                   (bindBlobs ++ entryBlobs.flatten) env s) ∧
                 Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
                 @Ix.Kernel.Consistent .anon env))))

/-- Deterministic tree soundness: if `¬ CompiledIxVMVSetFullConsumerFails` holds, then the entire
3-way `PcdCatalogVSetFails` event is ruled out under `WellFounded (fun y x => sem.Dep x y)` and
`hStep`. -/
theorem not_pcdCatalogVSetFails_of_not_fullFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l := by
  rintro (hFull | ⟨bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩ | ⟨members, t, hNotCat⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered hΩ hNotFails hPart hTopo)
  · refine hNotCat ⟨t.toDerivation19, _root_.Aggr.aggrDerivation19_invariant t.toDerivation19,
      pinnedAcceptedAggrTree_catalog_zero_dynamicLinkDischarges t,
      _root_.Aggr.aggrDerivation19_catalog_sound hWf hStep t.toDerivation19, ?_⟩
    intro b S assumed view entries _ hPart hS hRoleSpecBind hSeedsAlign hCidx hTopo
    exact pcdTreeClosedPartition_compiledLeaf_model_topoOrdered hΩ hNotFails hPart hS
      hRoleSpecBind hSeedsAlign hCidx hTopo

/-- Deterministic tree soundness for `PcdCatalogVSetFails`: any all-valid depth-`≤ d` PCD tree
whose valid kind-0 leaves satisfy `CompiledIxVMLeafValidFullVSet` rules out the entire 3-way
multi-member Shape-16 `Catalog` + `VSet.{u}` + `TopoShardOrdered` failure event (for compiled,
handwritten dynamic-VK, and handwritten fixed-VK aggregators alike). -/
theorem not_pcdCatalogVSetFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) :
    ¬ PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l :=
  not_pcdCatalogVSetFails_of_not_fullFails hΩ hWf hStep
    (not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall hleaf)

/-- **Compiled Aggregator × Driver-Certified Compiled IxVM Multi-Member Shape-16 `Catalog` (`.ixc`)
+ `VSet.{u}` + `TopoShardOrdered` 123-Bit Depth-`d` PCD Headline (Parametric `rowCap ≤ 2^39`,
`strictOk = true`):**
Unites compiled-IxVM leaf soundness (`strictOk = true`, `Nonempty (ModulesArtifact l.prepared)`,
`IxVMKeyPinFacts`), compiled-aggregator 19-shape tree extraction, general Shape-16 `Catalog`
soundness (`AggrDerivation19`, `AggrNodeHolds`, `t.dynamicLinkDischarges = 0`,
`∀ b S Ax, members (b, S, Ax) → ∀ x, S x → ValidElem b Ax x` under `WellFounded Dep`), and
per-member unconditional (`Ax = ∅`) `TopoShardOrdered` concrete `VSet.{u}` `Model` + `Consistent` +
`SeedStoredAt` + 3-way run-hashed `no-False` at `≤ work / 2^123 + ∑ k : Fin d, κ k Q`. -/
theorem compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  obtain ⟨hMod, hpinF, hclV, hchkV, -, -, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hpinF, hclV, hchkV, htree, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  refine ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, ?_⟩
  refine (prob_mono (fun r l ⟨hacc, hBad⟩ =>
    ⟨hacc, Classical.byContradiction fun hNotFails =>
      not_pcdCatalogVSetFails_of_not_fullFails hΩ hWf hStep hNotFails hBad⟩) _ _).trans hprob

/-- **Compiled Aggregator × Driver-Certified Compiled IxVM Multi-Member Shape-16 `Catalog` (`.ixc`)
+ `VSet.{u}` + `TopoShardOrdered` 123-Bit PCD Headline (Default `2^39`, `strictOk = true`, over
`VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ {a b : Digest8} {bytes : ByteArray × ByteArray × ByteArray},
      CheckedBatch kA sysA TA idxA a b bytes →
        ∃ w : AggregatePure.AggrStepWitness,
          CompiledAggrStepWitness sourceA entryA a b w ∧
          ∀ {tbl : List ByteArray}
            (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
            (t : AggregatePure.AggrTreeWitness),
            t.rootStep = w →
            AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
            AggregateSpec.AggrTreeCovered tbl t →
            AggregateSpec.AllTreeChildrenPinnedAdmissible t →
            AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
            Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            _root_.Aggr.AggrDerivation19 sem batchClaim
              (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
            _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsAggrNode kA kV n →
              ∃ (a b : Digest8) (w : AggregatePure.AggrStepWitness),
                CompiledAggrStepWitness sourceA entryA a b w ∧ execChildren a b w (ch l n) ∧
                ∀ {tbl : List ByteArray}
                  (ctx : AggregateSpec.AggrTreeBuildCtx sem batchClaim (digest32OfDigest8 a) tbl)
                  (t : AggregatePure.AggrTreeWitness),
                  t.rootStep = w →
                  AggregateSpec.SubtreesAccepted (digest32OfDigest8 a) t →
                  AggregateSpec.AggrTreeCovered tbl t →
                  AggregateSpec.AllTreeChildrenPinnedAdmissible t →
                  AggregateSpec.AggregateRootAccepted (digest32OfDigest8 a) (digest32OfDigest8 b) t ∧
                  Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
                  _root_.Aggr.AggrDerivation19 sem batchClaim
                    (ctx.stmtOfDigest (digest32OfDigest8 b)) ∧
                  _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Production Handwritten Aggregator (`MultiStark.aggregateProgram`) × Driver-Certified Compiled
IxVM Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered` 123-Bit Depth-`d`
PCD Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Instantiates `Ix.Cert.Aggr.HandwrittenAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123` on
the production dynamic-VK handwritten aggregator (`AggregateProgramAstPinned = true`,
`RecursionVerifierAstPinned = true`) with driver-certified compiled IxVM leaves (`strictOk = true`,
`Nonempty (ModulesArtifact l.prepared)`, `IxVMKeyPinFacts`), discharging the full 3-way
`PcdCatalogVSetFails` event (full `VSet.{u}` single/two-run + 3-way `no-False`, direct
`TopoShardOrdered` sharded gluing, general Shape-16 `Catalog` soundness with
`t.dynamicLinkDischarges = 0`, and per-member unconditional `VSet.{u}` `Model`/`Consistent`) at
`≤ work / 2^123 + ∑ k : Fin d, κ k Q` — directly backing
`ix verify --aggregate --ixc --ixvm-compiled`! -/
theorem compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hMand := (strictOk_parts_e2e hStrict).1
  have hPtr := (strictOk_parts_e2e hStrict).2
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨certV.toModulesArtifact l.prepared hentries⟩
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hpinF, hclV, hchkV⟩ := compiledIxVMKeyPin_facts_e2e hsV hdecV hfixedV hpinV
  obtain ⟨_, _, hpinV1, -, -, -, hcongV, -, -⟩ := deployed_family hdecV hchkV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source l.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids)
      certV (bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq hMand hPtr) hDepthCap hHfuel
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt =>
      compiledIxVMLeafValidFullVSet_of_valid hΩ
        (compiledIxVMLeafValid_of_vmChildStatementWithCap.{u + 1} Ix.Kernel.VSet.{u}
          hProgV hbV hexV hkV hsV hrootV hStmt)
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA,
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
    (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) d
    (fun Valid ch l n₀ hall hleaf _ _ => not_pcdCatalogVSetFails_of_valid hΩ hWf hStep hall hleaf)
    A adv Q hQ root hcl W hW

/-- **Production Handwritten Aggregator (`MultiStark.aggregateProgram`) × Driver-Certified Compiled
IxVM Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered` 123-Bit PCD
Headline (Default `2^39`, `strictOk = true`, over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Production Fixed-Leaf-VK Handwritten Aggregator
(`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) × Driver-Certified Compiled IxVM
Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered` 123-Bit Depth-`d` PCD
Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Instantiates `Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123` on the
production fixed-VK handwritten aggregator (`FixedIxvmAggregateProgramAstPinned progA = true`
including the fail-closed `2^39` `assert_row_budget_fixed` body, `RecursionVerifierAstPinned = true`)
with driver-certified compiled IxVM leaves, discharging the full 3-way `PcdCatalogVSetFails` event
at `≤ work / 2^123 + ∑ k : Fin d, κ k Q` — directly backing
`ix verify --aggregate --ixc --ixvm-compiled --fixed-ixvm-vk`! -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hMand := (strictOk_parts_e2e hStrict).1
  have hPtr := (strictOk_parts_e2e hStrict).2
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨certV.toModulesArtifact l.prepared hentries⟩
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hpinF, hclV, hchkV⟩ := compiledIxVMKeyPin_facts_e2e hsV hdecV hfixedV hpinV
  obtain ⟨_, _, hpinV1, -, -, -, hcongV, -, -⟩ := deployed_family hdecV hchkV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source l.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids)
      certV (bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq hMand hPtr) hDepthCap hHfuel
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt =>
      compiledIxVMLeafValidFullVSet_of_valid hΩ
        (compiledIxVMLeafValid_of_vmChildStatementWithCap.{u + 1} Ix.Kernel.VSet.{u}
          hProgV hbV hexV hkV hsV hrootV hStmt)
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123
      hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA,
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
    (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) d
    (fun Valid ch l n₀ hall hleaf _ _ => not_pcdCatalogVSetFails_of_valid hΩ hWf hStep hall hleaf)
    A adv Q hQ root hcl W hW

/-- **Production Fixed-Leaf-VK Handwritten Aggregator (`FixedIxvmKey`) × Driver-Certified Compiled
IxVM Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered` 123-Bit PCD
Headline (Default `2^39`, `strictOk = true`, over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hEqStmt :
      VmChildStatementWithCap (2 ^ 39) kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV =
      VmChildStatement kA kV sysV
        (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
        idxV :=
    funext fun c => propext (vmChildStatementWithCap_2_39_iff _ _ _ _ _ c)
  simpa only [hEqStmt] using
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

end CatalogRootE2E

/-! ## Section 7E: Shape-17 `DynamicLink` (`EvalSound → R x y` / `PropSound → P x`) & Shape-18 Mode 1 Linked `CheckEnv` 123-Bit Compiled-IxVM PCD Headlines (`DynamicLinkAndLinkedCheckEnvE2E`) -/

section DynamicLinkAndLinkedCheckEnvE2E

/-- **Combined Shape-17 `DynamicLink` (`EvalSound → R x y` & `PropSound → P x`) + `VSet.{u}` +
`TopoShardOrdered` Depth-`d` Failure Event (`PcdDynamicLinkVSetFails`):**
captures all three simultaneous guarantees on an accepted depth-`d` compiled-IxVM PCD tree rooted
at a Shape-17 external dynamic-circuit linking claim (`DynamicLinkStatement`):
1. Full single-leaf and two-run `VSet.{u}` consistency + pure 3-way run-hashed `no-False` across
   every compiled-IxVM leaf and leaf-pair at depth `≤ d` (`CompiledIxVMVSetFullConsumerFails`),
2. Direct `PartitionGlue.gluePartition_actually_hashed_byte_tied` sharded gluing under structural
   `Sq8PartitionCoherence.TopoShardOrdered` (`ShardedPartitionGluedOutcome`), AND
3. Full Shape-17 `DynamicLink` soundness (`AggrDerivation19`, `AggrNodeHolds`,
   `sem.DynamicLinkValid s`, Tier-1 evaluation reification `EvalSound → R x y`, AND Tier-1
   predicate reification `PropSound → P x`) for EVERY `PinnedAcceptedAggrTree` rooted at
   `.dynamicLinkStmt s`. -/
def PcdDynamicLinkVSetFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (accepts : Ix.DynamicLink.TraceRelation)
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l ∨
  (∃ (bindRef : ByteArray) (b : _root_.Address)
      (shardSpecs : List (ByteArray × Ix.Claim)),
      PcdShardedPartitionWitness kA kV idxV ch n₀ d l bindRef b shardSpecs ∧
      (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
          (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
        shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
        IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
        IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pBind b shards) ∧
      ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs) ∨
  (∃ (s : Ix.DynamicLink.DynamicLinkStatement),
      Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim (.dynamicLinkStmt s)) ∧
      ¬ (_root_.Aggr.AggrDerivation19 sem batchClaim (.dynamicLinkStmt s) ∧
         _root_.Aggr.AggrNodeHolds sem (.dynamicLinkStmt s) ∧
         sem.DynamicLinkValid s ∧
         (∀ (α β : Type) (encode : α → β → Array UInt64) (R : α → β → Prop) (x : α) (y : β),
           encode x y = s.expectedMultiStarkClaim →
           Ix.DynamicLink.EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R →
           R x y) ∧
         (∀ (α : Type) (encode : α → Array UInt64) (P : α → Prop) (x : α),
           encode x = s.expectedMultiStarkClaim →
           Ix.DynamicLink.PropSound accepts s.circuit.vkDigest s.circuit.entryIdx encode P →
           P x)))

/-- Deterministic tree soundness for `PcdDynamicLinkVSetFails` from
`¬ CompiledIxVMVSetFullConsumerFails` and the trace acceptance bridge `hDLTrace`. -/
theorem not_pcdDynamicLinkVSetFails_of_not_fullFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch n₀ d l := by
  rintro (hFull | ⟨bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩ | ⟨s, ⟨t⟩, hNotDL⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered hΩ hNotFails hPart hTopo)
  · have hValid : sem.DynamicLinkValid s := _root_.Aggr.aggrDerivation19_dynamicLink_sound t.toDerivation19
    refine hNotDL ⟨t.toDerivation19, _root_.Aggr.aggrDerivation19_invariant t.toDerivation19,
      hValid,
      fun α β encode R x y hEnc hBridge =>
        Ix.DynamicLink.reify_accepted_eval_trace (hDLTrace s hValid) hEnc hBridge,
      fun α encode P x hEnc hBridge =>
        Ix.DynamicLink.reify_accepted_prop_trace (hDLTrace s hValid) hEnc hBridge⟩

/-- Deterministic tree soundness for `PcdDynamicLinkVSetFails`: any all-valid depth-`≤ d` PCD
tree whose valid kind-0 leaves satisfy `CompiledIxVMLeafValidFullVSet` rules out the entire 3-way
Shape-17 `DynamicLink` + `VSet.{u}` + `TopoShardOrdered` failure event. -/
theorem not_pcdDynamicLinkVSetFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) :
    ¬ PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch n₀ d l :=
  not_pcdDynamicLinkVSetFails_of_not_fullFails hΩ hDLTrace
    (not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall hleaf)

/-- **Combined Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` + `VSet.{u}` + `TopoShardOrdered`
Depth-`d` Failure Event (`PcdLinkedCheckEnvVSetFails`):**
captures all three simultaneous guarantees on an accepted depth-`d` compiled-IxVM PCD tree rooted
at a Mode-1 / Mode-3a linked validator (`ValidatorMode.linked b`, validator `12`) `CheckEnv` root:
1. Full single-leaf and two-run `VSet.{u}` consistency + pure 3-way run-hashed `no-False` across
   every compiled-IxVM leaf and leaf-pair at depth `≤ d` (`CompiledIxVMVSetFullConsumerFails`),
2. Direct `PartitionGlue.gluePartition_actually_hashed_byte_tied` sharded gluing under structural
   `Sq8PartitionCoherence.TopoShardOrdered` (`ShardedPartitionGluedOutcome`), AND
3. Full Shape-18 Linked `CheckEnv` soundness (`AggrDerivation19`, `AggrNodeHolds`, and
   `∀ x, S x → ValidLinked b Ax Linked x` under `WellFounded (fun y x => sem.Dep x y)` and
   `hStep`) for EVERY `PinnedAcceptedAggrTree` rooted at
   `.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked`. -/
def PcdLinkedCheckEnvVSetFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l ∨
  (∃ (bindRef : ByteArray) (b : _root_.Address)
      (shardSpecs : List (ByteArray × Ix.Claim)),
      PcdShardedPartitionWitness kA kV idxV ch n₀ d l bindRef b shardSpecs ∧
      (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
          (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
        shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
        IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
        IxCC.AiurBackend.Sq8PartitionCoherence.TopoShardOrdered Ix.Kernel.VSet.{u} pBind b shards) ∧
      ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs) ∨
  (∃ (b : _root_.Address) (S Ax : _root_.Address → Prop)
      (Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop),
      Nonempty (AggregateSpec.PinnedAcceptedAggrTree sem batchClaim
        (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked)) ∧
      ¬ (_root_.Aggr.AggrDerivation19 sem batchClaim
           (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked) ∧
         _root_.Aggr.AggrNodeHolds sem
           (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked) ∧
         (∀ x, S x → ValidLinked b Ax Linked x)))

/-- Deterministic tree soundness for `PcdLinkedCheckEnvVSetFails` from
`¬ CompiledIxVMVSetFullConsumerFails`, `WellFounded Dep`, and `hStep`. -/
theorem not_pcdLinkedCheckEnvVSetFails_of_not_fullFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hNotFails : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l) :
    ¬ PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch n₀ d l := by
  rintro (hFull | ⟨bindRef, b, shardSpecs, hPart, hTopo, hNotGlue⟩ | ⟨b, S, Ax, Linked, ⟨t⟩, hNotL⟩)
  · exact hNotFails hFull
  · exact hNotGlue (shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered hΩ hNotFails hPart hTopo)
  · exact hNotL ⟨t.toDerivation19, _root_.Aggr.aggrDerivation19_invariant t.toDerivation19,
      _root_.Aggr.aggrDerivation19_linked_checkEnv_sound hWf hStep t.toDerivation19⟩

/-- Deterministic tree soundness for `PcdLinkedCheckEnvVSetFails`: any all-valid depth-`≤ d` PCD
tree whose valid kind-0 leaves satisfy `CompiledIxVMLeafValidFullVSet` rules out the entire 3-way
Shape-18 Linked `CheckEnv` + `VSet.{u}` + `TopoShardOrdered` failure event. -/
theorem not_pcdLinkedCheckEnvVSetFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) :
    ¬ PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch n₀ d l :=
  not_pcdLinkedCheckEnvVSetFails_of_not_fullFails hΩ hWf hStep
    (not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall hleaf)

/-- **Production Handwritten Aggregator (`MultiStark.aggregateProgram`) × Driver-Certified Compiled IxVM Shape-17 `DynamicLink` (`EvalSound → R x y` & `PropSound → P x`) + `VSet.{u}` + `TopoShardOrdered`
123-Bit Depth-`d` PCD Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Instantiates `handwritten_aggr_parametric_pcd_depth_bits_123`
with driver-certified compiled IxVM leaves, discharging the full 3-way `PcdDynamicLinkVSetFails`
event at `≤ work / 2^123 + ∑ k : Fin d, κ k Q`. -/
theorem compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hMand := (strictOk_parts_e2e hStrict).1
  have hPtr := (strictOk_parts_e2e hStrict).2
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨certV.toModulesArtifact l.prepared hentries⟩
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hpinF, hclV, hchkV⟩ := compiledIxVMKeyPin_facts_e2e hsV hdecV hfixedV hpinV
  obtain ⟨_, _, hpinV1, -, -, -, hcongV, -, -⟩ := deployed_family hdecV hchkV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source l.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids)
      certV (bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq hMand hPtr) hDepthCap hHfuel
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt =>
      compiledIxVMLeafValidFullVSet_of_valid hΩ
        (compiledIxVMLeafValid_of_vmChildStatementWithCap.{u + 1} Ix.Kernel.VSet.{u}
          hProgV hbV hexV hkV hsV hrootV hStmt)
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA,
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
    (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) d
    (fun Valid ch l n₀ hall hleaf _ _ => not_pcdDynamicLinkVSetFails_of_valid hΩ hDLTrace hall hleaf)
    A adv Q hQ root hcl W hW


/-- **Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) × Driver-Certified Compiled IxVM Shape-17 `DynamicLink` (`EvalSound → R x y` & `PropSound → P x`) + `VSet.{u}` + `TopoShardOrdered`
123-Bit Depth-`d` PCD Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Instantiates `fixed_ixvm_aggr_parametric_pcd_depth_bits_123`
with driver-certified compiled IxVM leaves, discharging the full 3-way `PcdDynamicLinkVSetFails`
event at `≤ work / 2^123 + ∑ k : Fin d, κ k Q`. -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hMand := (strictOk_parts_e2e hStrict).1
  have hPtr := (strictOk_parts_e2e hStrict).2
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨certV.toModulesArtifact l.prepared hentries⟩
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hpinF, hclV, hchkV⟩ := compiledIxVMKeyPin_facts_e2e hsV hdecV hfixedV hpinV
  obtain ⟨_, _, hpinV1, -, -, -, hcongV, -, -⟩ := deployed_family hdecV hchkV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source l.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids)
      certV (bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq hMand hPtr) hDepthCap hHfuel
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt =>
      compiledIxVMLeafValidFullVSet_of_valid hΩ
        (compiledIxVMLeafValid_of_vmChildStatementWithCap.{u + 1} Ix.Kernel.VSet.{u}
          hProgV hbV hexV hkV hsV hrootV hStmt)
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123
      hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA,
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
    (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) d
    (fun Valid ch l n₀ hall hleaf _ _ => not_pcdDynamicLinkVSetFails_of_valid hΩ hDLTrace hall hleaf)
    A adv Q hQ root hcl W hW


/-- **Production Handwritten Aggregator (`MultiStark.aggregateProgram`) × Driver-Certified Compiled IxVM Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` + `VSet.{u}` + `TopoShardOrdered`
123-Bit Depth-`d` PCD Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Instantiates `handwritten_aggr_parametric_pcd_depth_bits_123`
with driver-certified compiled IxVM leaves, discharging the full 3-way `PcdLinkedCheckEnvVSetFails`
event at `≤ work / 2^123 + ∑ k : Fin d, κ k Q`. -/
theorem compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hMand := (strictOk_parts_e2e hStrict).1
  have hPtr := (strictOk_parts_e2e hStrict).2
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨certV.toModulesArtifact l.prepared hentries⟩
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hpinF, hclV, hchkV⟩ := compiledIxVMKeyPin_facts_e2e hsV hdecV hfixedV hpinV
  obtain ⟨_, _, hpinV1, -, -, -, hcongV, -, -⟩ := deployed_family hdecV hchkV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source l.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids)
      certV (bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq hMand hPtr) hDepthCap hHfuel
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt =>
      compiledIxVMLeafValidFullVSet_of_valid hΩ
        (compiledIxVMLeafValid_of_vmChildStatementWithCap.{u + 1} Ix.Kernel.VSet.{u}
          hProgV hbV hexV hkV hsV hrootV hStmt)
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA,
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
    (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) d
    (fun Valid ch l n₀ hall hleaf _ _ => not_pcdLinkedCheckEnvVSetFails_of_valid hΩ hWf hStep hall hleaf)
    A adv Q hQ root hcl W hW


/-- **Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) × Driver-Certified Compiled IxVM Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` + `VSet.{u}` + `TopoShardOrdered`
123-Bit Depth-`d` PCD Headline (Parametric `rowCap ≤ 2^39`, `strictOk = true`):**
Instantiates `fixed_ixvm_aggr_parametric_pcd_depth_bits_123`
with driver-certified compiled IxVM leaves, discharging the full 3-way `PcdLinkedCheckEnvVSetFails`
event at `≤ work / 2^123 + ∑ k : Fin d, κ k Q`. -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCap :
      groupedCallDepth rowCap
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kV)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  have hMand := (strictOk_parts_e2e hStrict).1
  have hPtr := (strictOk_parts_e2e hStrict).2
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨certV.toModulesArtifact l.prepared hentries⟩
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hpinF, hclV, hchkV⟩ := compiledIxVMKeyPin_facts_e2e hsV hdecV hfixedV hpinV
  obtain ⟨_, _, hpinV1, -, -, -, hcongV, -, -⟩ := deployed_family hdecV hchkV
  have hProgV : VerifiedIxVMProgramFields8BoundedWithCap rowCap l.prepared.environment.source l.entry certV :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
      (certifiedIxVMLinkedBelow_of_driverCertified hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids)
      certV (bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq hMand hPtr) hDepthCap hHfuel
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt =>
      compiledIxVMLeafValidFullVSet_of_valid hΩ
        (compiledIxVMLeafValid_of_vmChildStatementWithCap.{u + 1} Ix.Kernel.VSet.{u}
          hProgV hbV hexV hkV hsV hrootV hStmt)
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.HandwrittenAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123
      hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA,
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf
    (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) d
    (fun Valid ch l n₀ hall hleaf _ _ => not_pcdLinkedCheckEnvVSetFails_of_valid hΩ hWf hStep hall hleaf)
    A adv Q hQ root hcl W hW

end DynamicLinkAndLinkedCheckEnvE2E

/-! ## Section 8: Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_of_leafBatch_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_of_leafBatch_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_of_leafBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_of_leafBatch

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_certifiedBelow_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_certifiedBelow_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_certifiedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_certifiedBelow

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_driver_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_driver_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_driver_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_driver_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_leaf_VSet_sound_driver_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_VSet_sound_driver_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_leaf_VSet_sound_driver_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_VSet_sound_driver_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.ixvmVSetLeafConclusion_of_compiledConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmVSetLeafConclusion_of_compiledConclusion

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.vmChildStatementWithCap_of_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vmChildStatementWithCap_of_pinned

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_aggr_pcd_core_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_pcd_core_bits_123

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_aggr_pcd_depth_bits_123_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_pcd_depth_bits_123_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_aggr_pcd_depth_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_pcd_depth_bits_123

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_e2e_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_aggr_pcd_depth_concrete_kappa_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_pcd_depth_concrete_kappa_123

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_aggr_canonical_bits_123_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_canonical_bits_123_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_aggr_canonical_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_canonical_bits_123

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.ixvmVSetFullLeafConclusion_of_compiledConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmVSetFullLeafConclusion_of_compiledConclusion

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiledIxVMLeafValidFullVSet_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVMLeafValidFullVSet_of_valid

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.ixvmVSetFullTwoRunConclusion_of_conclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmVSetFullTwoRunConclusion_of_conclusions

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiledIxVMConsumerFails_of_fullVSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVMConsumerFails_of_fullVSet

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiledIxVMVSetConsumerFails_imp_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVMVSetConsumerFails_imp_full

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_concrete_kappa_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_full_VSet_concrete_kappa_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_full_VSet_concrete_kappa_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.claimDe_spec_eq_of_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms claimDe_spec_eq_of_verify

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.pcdRunOrVerdict_of_leafConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdRunOrVerdict_of_leafConclusion

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.pcdCompiledLeafSound_of_acceptedLeaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdCompiledLeafSound_of_acceptedLeaves

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.pcdLeafVerdictToVerifyParams' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdLeafVerdictToVerifyParams

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.pcdCompiledPartitionCoherence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdCompiledPartitionCoherence

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.shardedPartitionGluedOutcome_of_not_fullFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardedPartitionGluedOutcome_of_not_fullFails

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_concrete_kappa_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_concrete_kappa_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_concrete_kappa_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_concrete_kappa_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_concrete_kappa_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_concrete_kappa_123_strict


/-- info: 'Refine.H3.CompiledIxVMAggrE2E.pcdCompiledPartitionCoherence_of_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdCompiledPartitionCoherence_of_topoOrdered

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardedPartitionGluedOutcome_of_not_fullFails_topoOrdered

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcd_pinnedAcceptedAggrTree_compiledLeaf_sharded_model_topoOrdered

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.not_pcdCompiledLeafShardedTopoFails_of_not_fullFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdCompiledLeafShardedTopoFails_of_not_fullFails

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.not_compiledIxVMVSetFullConsumerFails_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_compiledIxVMVSetFullConsumerFails_of_valid

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.not_pcdCompiledLeafShardedTopoFails_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdCompiledLeafShardedTopoFails_of_valid

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_concrete_kappa_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_concrete_kappa_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_concrete_kappa_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_concrete_kappa_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_concrete_kappa_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_concrete_kappa_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_concrete_kappa_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_concrete_kappa_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_concrete_kappa_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_concrete_kappa_123_strict_withCap


/-- info: 'Refine.H3.CompiledIxVMAggrE2E.pinnedAcceptedAggrTree_catalog_zero_dynamicLinkDischarges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinnedAcceptedAggrTree_catalog_zero_dynamicLinkDischarges

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.pcdTreeClosedPartition_compiledLeaf_model_topoOrdered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcdTreeClosedPartition_compiledLeaf_model_topoOrdered

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.not_pcdCatalogVSetFails_of_not_fullFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdCatalogVSetFails_of_not_fullFails

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.not_pcdCatalogVSetFails_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdCatalogVSetFails_of_valid

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.not_pcdDynamicLinkVSetFails_of_not_fullFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdDynamicLinkVSetFails_of_not_fullFails

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.not_pcdDynamicLinkVSetFails_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdDynamicLinkVSetFails_of_valid

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.not_pcdLinkedCheckEnvVSetFails_of_not_fullFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdLinkedCheckEnvVSetFails_of_not_fullFails

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.not_pcdLinkedCheckEnvVSetFails_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_pcdLinkedCheckEnvVSetFails_of_valid

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap

/-- info: 'Refine.H3.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap

end AxiomFences

end Refine.H3.CompiledIxVMAggrE2E
