import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMLeaf
import IxCCAiur.Compression.Refine.EndToEnd.CompiledE2E128
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVM128
import IxCCAiur.IxVM.PartitionGlue
import Ix.Cert.Aggr.MultiStarkAggrPcd

/-!
# Compiled-IxVM-in-Aggregation Core Bridges, PCD Engine, Combinators, & `CertifiedBelow` Headlines

Submodule 1 of `Refine.EndToEnd.CompiledIxVMAggrE2E`:
- Shared bridges (`LeafFactsWithCap`, `VmChildStatementWithCap`, `CompiledIxVMLeafBatchWithCap`,
  `CompiledIxVMLeafValid`, `CompiledIxVMLeafValidVSet`, `compiled_ixvm_leaf_sound*`),
- Two-key depth-`d` 123-bit PCD core engine (`compiled_ixvm_aggr_pcd_core_bits_123`,
  `compiled_ixvm_aggr_pcd_depth_concrete_kappa_123`),
- Full two-run & IX-19 fidelity failure events (`CompiledIxVMLeafValidFullVSet`,
  `CompiledIxVMVSetFullConsumerFails`, `IxVMVSetFullFidelityLeafConclusion`,
  `CompiledIxVMVSetFullFidelityConsumerFails`),
- Shared master PCD proof combinators (`CompiledAggrPcdBody`, `HandwrittenAggrHeadline`,
  `compiled_aggr_pcd_map_event`, `leaf_fullVSet_setup_of_prog`, `handwritten_aggr_fullVSet_of_fails`,
  `fixed_ixvm_aggr_fullVSet_of_fails`),
- Track 1 `CertifiedIxVMLinkedBelow` 123-bit PCD headlines (`Section 4`).
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMAggrE2E

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey PinnedBatch)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor claimFp batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.CompiledVerifierIngress (CheckedBatch DigestLink)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_opt_implies_hyps
   activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM (b2m16PureAddr64)
open IxCCAiur.IxVM.Wire (DigestWords Addr64 parseAddr64)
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
  (addr64OfDigest16 VerifiedIxVMProgramBoundedArgsWithCap
   VerifiedIxVMProgramFields16BoundedWithCap VerifiedIxVMProgramFields16Bounded
   IxVMCompiledConclusion IxVMTwoRunConclusion ixvmTwoRunConclusion_of_conclusions
   IsFalseCheckClaimFor IsFalseCheckEnvClaimFor IxVMNoFalseRunCollision
   rootChecksFields16B rootFactsFields16_of_checks rootFactsFields16_of_checks_result
   compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap)
open IxCCAiur.IxVM.CompiledEndToEnd
  (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
   verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold)
open IxCCAiur.IxVM.CompiledDriverBridge
  (linkTypedWithEnv_prepared_entries_eq certifiedIxVMLinkedBelow_of_driverCertifiedOpt
   bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq strictOk_parts_opt_cdb)
open Refine.EndToEnd.CompiledPcd
  (CompiledAggrEntrySound CompiledAggrStepWitness compiledAggrStepWitness_of_checkedBatch
   CompiledAggregateExecutionRel CompiledAggrWitnessedRel)
open Refine.EndToEnd.CompiledE2E128
  (twoKeyTightErr_bits_123 cap_two_root_errors compiled_aggr_pcd_depth_concrete_kappa_123)

universe w u

/-! ## Shared Private Bridges -/

private theorem simBound_nonneg_e2e (NT SQ Qc Wc : ℕ) :
    0 ≤ Cryptix.CertiFRI.P3.TightBound.simBound NT SQ Qc Wc := by
  unfold Cryptix.CertiFRI.P3.TightBound.simBound Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLossCost
  have hq : (0 : ℝ) ≤ (Qc : ℝ) * ((Qc : ℝ) - 1) + (Qc : ℝ) := by
    have : (Qc : ℝ) * ((Qc : ℝ) - 1) + (Qc : ℝ) = (Qc : ℝ) ^ 2 := by ring
    rw [this]; positivity
  positivity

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
    {argsOf : Digest16 → List (SourceValue Fp)}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d)) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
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

theorem verifiedProgWithCap_cast {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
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
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sysV pre + 1 < 2 ^ 63 ∧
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
  obtain ⟨-, -, hlk⟩ := Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_spec hchk.1.2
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

theorem driver_strict_to_certified_and_artifact
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    {idV : String → Except String Nat}
    (certV : CompiledCertOf l.prepared.environment.source l.entry idV)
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
        0 constFold = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source l.entry certV := by
  obtain ⟨hMand, hPtr⟩ := strictOk_parts_opt_cdb hStrict
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact ⟨⟨certV.toModulesArtifact l.prepared hentries⟩,
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_constFold
      (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids)
      certV (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hMand hPtr) hDepthCap hHfuel⟩

theorem driver_strict_fused_to_certified_and_artifact
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    (hStubs : (l.loweredPreFuse?.map fun lpRun =>
      IxCC.AiurBackend.CertifiedBindings23.checkCertifiedBindings23EntryStubs
        lpRun.program.functions c23.bindings23) = some true)
    {idV : String → Except String Nat}
    (certV : CompiledCertOf l.prepared.environment.source l.entry idV)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          certV.compiled.inlined.program.functions.length
          certV.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source l.entry certV := by
  obtain ⟨hMand, hPtr⟩ := IxCCAiur.IxVM.CompiledDriverBridge.strictOk_parts_fused_cdb hStrict
  have hCut := IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_fused_implies_hyps
    l fuelEraseMin rootIdx (some fr) constFold hMand
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact ⟨⟨certV.toModulesArtifact l.prepared hentries⟩,
    IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow_fused
      (IxCCAiur.IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelow_of_driverCertifiedFused_cert23
        hFrontDrv hLinkDrv hMand hBind hRunTrans c23 hBindFids hStubs)
      certV
      (IxCCAiur.IxVM.CompiledDriverBridge.bigPtrEqClockBudgetRelative_of_cutoverFused_checkActivePtrEq hMand hPtr)
      hDepthCap hHfuel⟩

/-! ## Section 1: Compiled-IxVM Leaf Bridge to Two-Key PCD (`rowCap ≤ 2^39` and `2^39`) -/

/-- **Parametric `rowCap ≤ 2^39` leaf facts:** generalizes `RecursionConsumer.LeafFacts` to any
verifier-enforced weighted row cap `rowCap ≤ 2^39` (`Pinned.batchRowsOkWithCap rowCap`).
At `rowCap = 2^39` this is equivalent to `RecursionConsumer.LeafFacts`. -/
def LeafFactsWithCap (rowCap : Nat) (kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (d : Digest16)
    (pre : BatchPreamble Goldilocks Digest) : Prop :=
  BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sysV TV Goldilocks.toZMod
    (aiurProfile kV).bounds pre ∧
  Pinned.messagesOk kV pre.headers.size pre.messages = true ∧
  Pinned.batchRowsOkWithCap rowCap kV pre = true ∧
  (∀ q ∈ shardPairs pre, (sysV.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
    2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sysV.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
  (∀ q ∈ shardPairs pre,
    q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
  Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sysV pre + 1 < 2 ^ 63 ∧
  batchClaimsFp pre = [claimFp idx d]

/-- At `rowCap = 2^39`, `LeafFactsWithCap` is equivalent to `RecursionConsumer.LeafFacts`. -/
theorem leafFactsWithCap_2_39_iff (kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (d : Digest16)
    (pre : BatchPreamble Goldilocks Digest) :
    LeafFactsWithCap (2 ^ 39) kV sysV TV idx d pre ↔ LeafFacts kV sysV TV idx d pre := by
  simp only [LeafFactsWithCap, LeafFacts, batchRowsOkWithCap_2_39]

/-- **Parametric `rowCap ≤ 2^39` IxVM child statement:** generalizes
`RecursionPcdIx.VmChildStatement` to any verifier-enforced `rowCap ≤ 2^39`. -/
def VmChildStatementWithCap (rowCap : Nat) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (c : ByteNode) : Prop :=
  IsVmNode kA kV c → ∀ d : Digest16, ClaimsFor idx d c.2.1 →
    LeafFactsWithCap rowCap kV sysV TV idx d (pinnedBatchOf c.2.2).batch.preamble

/-- At `rowCap = 2^39`, `VmChildStatementWithCap` is equivalent to `VmChildStatement`. -/
theorem vmChildStatementWithCap_2_39_iff (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (c : ByteNode) :
    VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idx c ↔
      VmChildStatement kA kV sysV TV idx c := by
  simp only [VmChildStatementWithCap, VmChildStatement, leafFactsWithCap_2_39_iff]

theorem vmChildStatementWithCap_2_39_eq (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) :
    VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idx = VmChildStatement kA kV sysV TV idx :=
  funext fun c => propext (vmChildStatementWithCap_2_39_iff kA kV sysV TV idx c)

/-- Single-digest compiled-IxVM counterpart to `CompiledVerifierIngress.CheckedBatch` at an
explicit weighted row cap `rowCap ≤ 2^39`. -/
structure CompiledIxVMLeafBatchWithCap (rowCap : Nat) (kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idxV : Nat)
    (d : Digest16) (bytes : ByteArray × ByteArray × ByteArray) : Prop where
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
    (TV : FixedTrace Goldilocks) (idxV : Nat) (d : Digest16)
    (bytes : ByteArray × ByteArray × ByteArray) : Prop :=
  CompiledIxVMLeafBatchWithCap (2 ^ 39) kV sysV TV idxV d bytes

/-- Any `CompiledIxVMLeafBatchWithCap` satisfies `LeafFactsWithCap` on its decoded preamble. -/
theorem leafFactsWithCap_of_leafBatch {rowCap : Nat} {kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idxV : Nat} {d : Digest16}
    {bytes : ByteArray × ByteArray × ByteArray}
    (b : CompiledIxVMLeafBatchWithCap rowCap kV sysV TV idxV d bytes) :
    LeafFactsWithCap rowCap kV sysV TV idxV d (pinnedBatchOf bytes.2.2).batch.preamble := by
  obtain ⟨G, e, hacc⟩ := b.accepted
  have hdecK := VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec b.wire) b.template
  have hfixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound b.admissible).1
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
    {idx : ℕ} {d : Digest16} (hcl : ClaimsFor idx d n.2.1)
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
  rw [Pinned.aiurProfile_keyWith hbs e, ← Cryptix.CertiFRI.Stark.Profile.verifyBytesPinnedOf_keyedDigest] at hv
  exact leafFactsWithCap_of_accepted hsV hrootV hdecK hfixed ⟨e, he⟩ ⟨_, hv⟩ hpol hcl (hH hV)

/-- **Compiled-IxVM leaf validity predicate (`SetTheory V`):**
every kind-0 node (`IsVmNode kA kV n`) carrying `ClaimsFor idxV dd n.2.1` establishes
`IxVMCompiledConclusion V dd`. -/
def CompiledIxVMLeafValid (V : Type w) [Ix.Kernel.SetTheory V]
    (kA kV : Key) (idxV : ℕ) (n : ByteNode) : Prop :=
  IsVmNode kA kV n → ∀ dd : Digest16, ClaimsFor idxV dd n.2.1 → IxVMCompiledConclusion V dd

/-- **Concrete `VSet.{u}` compiled-IxVM leaf validity predicate:**
every kind-0 node (`IsVmNode kA kV n`) carrying `ClaimsFor idxV dd n.2.1` establishes
`IxVMVSetLeafConclusion hΩ dd`. -/
def CompiledIxVMLeafValidVSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxV : ℕ) (n : ByteNode) : Prop :=
  IsVmNode kA kV n → ∀ dd : Digest16, ClaimsFor idxV dd n.2.1 → IxVMVSetLeafConclusion hΩ dd

/-- Upgrade `CompiledIxVMLeafValid VSet.{u}` directly to `CompiledIxVMLeafValidVSet hΩ`. -/
theorem compiledIxVMLeafValidVSet_of_valid (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {n : ByteNode}
    (h : @CompiledIxVMLeafValid.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) kA kV idxV n) :
    CompiledIxVMLeafValidVSet hΩ kA kV idxV n :=
  fun hVm dd hcl => ixvmVSetLeafConclusion_of_compiledConclusion hΩ (h hVm dd hcl)

section LeafSoundDirect
variable (V : Type w) [Ix.Kernel.SetTheory V]
  {rowCap : Nat}
  {sourceV : Generic.Source Fp} {entryV : String}
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf sourceV entryV idV}

section WithCap
variable
  (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV certV)
  {exV : Aiur.Execution.Export Fp} {idxV : Nat}
  {kV : Key} {sysV : System Goldilocks Digest}
  (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
  (hexV : sourceV.exportExecution [entryV] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
include hProg hbV hexV hkV hsV hrootV

/-- **Core parametric `rowCap` compiled-IxVM leaf soundness:**
connects any `LeafFactsWithCap rowCap` for a certified compiled IxVM (`--params-entry` 8-field ABI)
directly into `IxVMCompiledConclusion V d` (ZERO handwritten `IxVMLink`). -/
theorem compiled_ixvm_leaf_sound_withCap
    {pre : BatchPreamble Goldilocks Digest} {d : Digest16}
    (hFacts : LeafFactsWithCap rowCap kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d := by
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hrootV
  obtain ⟨_, L, hLres, hLcert⟩ :=
    programLink_of_cert_exact_e2e hbV hexV hkV hsV (rootFactsFields16_of_checks hrootV)
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields16_of_checks_result hrootV)
  have hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV L.cert :=
    verifiedProgWithCap_cast hLcert hProg
  obtain ⟨hS, hm, hr, hh, ht, hl, hc⟩ := hFacts
  exact compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap V L hProgL hLUnit
    hS hm hr hh ht hl hc
/-- Direct `CompiledIxVMLeafBatchWithCap` → `IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_leaf_sound_of_leafBatch_withCap
    {d : Digest16} {bytes : ByteArray × ByteArray × ByteArray}
    (hBatch : CompiledIxVMLeafBatchWithCap rowCap kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d bytes) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_withCap V hProg hbV hexV hkV hsV hrootV (leafFactsWithCap_of_leafBatch hBatch)
end WithCap

section DefaultCap
variable
  (hProg : VerifiedIxVMProgramFields16Bounded sourceV entryV certV)
  {exV : Aiur.Execution.Export Fp} {idxV : Nat}
  {kV : Key} {sysV : System Goldilocks Digest}
  (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
  (hexV : sourceV.exportExecution [entryV] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
include hProg hbV hexV hkV hsV hrootV

/-- **Default `2^39` compiled-IxVM leaf soundness:**
connects any `RecursionConsumer.LeafFacts` directly into `IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_leaf_sound
    {pre : BatchPreamble Goldilocks Digest} {d : Digest16}
    (hFacts : LeafFacts kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_withCap V hProg hbV hexV hkV hsV hrootV
    ((leafFactsWithCap_2_39_iff _ _ _ _ _ _).mpr hFacts)
/-- Direct `CompiledIxVMLeafBatch` (default `2^39`) → `IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_leaf_sound_of_leafBatch
    {d : Digest16} {bytes : ByteArray × ByteArray × ByteArray}
    (hBatch : CompiledIxVMLeafBatch kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d bytes) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_of_leafBatch_withCap V hProg hbV hexV hkV hsV hrootV hBatch
end DefaultCap
end LeafSoundDirect

section LeafValidOfVmChild
variable (V : Type w) [Ix.Kernel.SetTheory V]
  {rowCap : Nat} {kA kV : Key} {sysV : System Goldilocks Digest}
  {sourceV : Generic.Source Fp} {entryV : String}
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf sourceV entryV idV}

section WithCap
variable (hProg : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV certV)
  {exV : Aiur.Execution.Export Fp} {idxV : Nat}
  (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
  (hexV : sourceV.exportExecution [entryV] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
include hProg hbV hexV hkV hsV hrootV

/-- Bridges `VmChildStatementWithCap rowCap` directly into `CompiledIxVMLeafValid V`. -/
theorem compiledIxVMLeafValid_of_vmChildStatementWithCap
    {c : ByteNode}
    (hStmt : VmChildStatementWithCap rowCap kA kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV c) :
    CompiledIxVMLeafValid V kA kV idxV c :=
  fun hVm dd hcl => compiled_ixvm_leaf_sound_withCap V hProg hbV hexV hkV hsV hrootV (hStmt hVm dd hcl)
end WithCap

section DefaultCap
variable (hProg : VerifiedIxVMProgramFields16Bounded sourceV entryV certV)
  {exV : Aiur.Execution.Export Fp} {idxV : Nat}
  (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
  (hexV : sourceV.exportExecution [entryV] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
include hProg hbV hexV hkV hsV hrootV

/-- Bridges standard `RecursionPcdIx.VmChildStatement` directly into `CompiledIxVMLeafValid V`. -/
theorem compiledIxVMLeafValid_of_vmChildStatement
    {c : ByteNode}
    (hStmt : VmChildStatement kA kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV c) :
    CompiledIxVMLeafValid V kA kV idxV c :=
  compiledIxVMLeafValid_of_vmChildStatementWithCap V hProg hbV hexV hkV hsV hrootV
    ((vmChildStatementWithCap_2_39_iff _ _ _ _ _ _).mpr hStmt)
end DefaultCap
end LeafValidOfVmChild

section LeafCertifiedBelow
variable (V : Type w) [Ix.Kernel.SetTheory V]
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
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
include cV hbud hbV hexV hkV hsV hrootV

/-- Direct `CertifiedIxVMLinkedBelow` leaf soundness (`rowCap ≤ 2^39`). -/
theorem compiled_ixvm_leaf_sound_certifiedBelow_withCap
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
    {pre : BatchPreamble Goldilocks Digest} {d : Digest16}
    (hFacts : LeafFactsWithCap rowCap kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_withCap V
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow cV certV hbud hDepthCap hHfuel)
    hbV hexV hkV hsV hrootV hFacts
/-- Direct `CertifiedIxVMLinkedBelow` leaf soundness (default `2^39`, standard `LeafFacts`). -/
theorem compiled_ixvm_leaf_sound_certifiedBelow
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
    {pre : BatchPreamble Goldilocks Digest} {d : Digest16}
    (hFacts : LeafFacts kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_certifiedBelow_withCap V cV hbud hbV hexV hkV hsV hrootV
    hDepthCap hHfuel ((leafFactsWithCap_2_39_iff _ _ _ _ _ _).mpr hFacts)
end LeafCertifiedBelow

section LeafDriverStrict
variable (V : Type w) [Ix.Kernel.SetTheory V]
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCap : Nat}
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true false profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
    none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
       .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
  {exV : Aiur.Execution.Export Fp} {idxV : Nat}
  {kV : Key} {sysV : System Goldilocks Digest}
  (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
include hFrontDrv hLinkDrv hStrict hBind hRunTrans hBindFids hbV hexV hkV hsV hrootV

/-- Direct driver-certified (`strictOk`) compiled-IxVM leaf soundness (`rowCap ≤ 2^39`) into
`IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_leaf_sound_driver_strict_withCap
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
        0 constFold = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest16}
    (hFacts : LeafFactsWithCap rowCap kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_withCap V
    (driver_strict_to_certified_and_artifact hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      certV hDepthCap hHfuel).2
    hbV hexV hkV hsV hrootV hFacts
/-- Direct driver-certified (`strictOk`) compiled-IxVM leaf soundness (default `2^39`, standard
`LeafFacts`) into `IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_leaf_sound_driver_strict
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
        0 constFold = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest16}
    (hFacts : LeafFacts kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_driver_strict_withCap V hFrontDrv hLinkDrv hStrict hBind hRunTrans c23
    hBindFids hbV hexV hkV hsV hrootV hDepthCap hHfuel
    ((leafFactsWithCap_2_39_iff _ _ _ _ _ _).mpr hFacts)
include hΩ in
/-- Direct driver-certified (`strictOk`) compiled-IxVM leaf soundness into concrete `VSet.{u}`
(`IxVMVSetLeafConclusion hΩ d`: model + consistency for self-contained `Check`/`CheckEnv`/`Binding`
AND pure 3-way run-hashed BLAKE3 collisions for `False`-typed `Check` and `CheckEnv`). -/
theorem compiled_ixvm_leaf_VSet_sound_driver_strict_withCap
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
        0 constFold = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest16}
    (hFacts : LeafFactsWithCap rowCap kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMVSetLeafConclusion hΩ d := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmVSetLeafConclusion_of_compiledConclusion hΩ
    (compiled_ixvm_leaf_sound_driver_strict_withCap.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hrootV hDepthCap hHfuel hFacts)
include hΩ in
/-- Direct driver-certified (`strictOk`) compiled-IxVM leaf soundness (default `2^39`, standard
`LeafFacts`) into concrete `VSet.{u}` (`IxVMVSetLeafConclusion hΩ d`). -/
theorem compiled_ixvm_leaf_VSet_sound_driver_strict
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
        0 constFold = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest16}
    (hFacts : LeafFacts kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMVSetLeafConclusion hΩ d :=
  compiled_ixvm_leaf_VSet_sound_driver_strict_withCap hΩ hFrontDrv hLinkDrv hStrict hBind hRunTrans
    c23 hBindFids hbV hexV hkV hsV hrootV hDepthCap hHfuel
    ((leafFactsWithCap_2_39_iff _ _ _ _ _ _).mpr hFacts)
end LeafDriverStrict

/-! ## Section 2: Compiled-IxVM Two-Key Depth-`d` PCD Core Engine (Zero Handwritten `IxVMLink`) -/

/-- **Compiled-IxVM leaf-statement failure event in a depth-`d` aggregation tree (`SetTheory V`):**
Some kind-0 compiled-IxVM node in the tree at depth `≤ d` carrying `ClaimsFor idxV dd n.2.1`
fails `IxVMCompiledConclusion V dd`, OR some two kind-0 compiled-IxVM nodes at depth `≤ d`
carrying `ClaimsFor idxV dB nB.2.1` and `ClaimsFor idxV dA nA.2.1` fail `IxVMTwoRunConclusion V dA dB`.
Replaces `RecursionConsumer.ConsumerFails` with ZERO dependency on handwritten `IxVMLink`. -/
def CompiledIxVMConsumerFails (V : Type w) [Ix.Kernel.SetTheory V]
    (kA kV : Key) (idxV : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  (∃ (p : List ℕ) (n : ByteNode) (dd : Digest16), p.length ≤ d ∧
      nodeAt children l n₀ p = some n ∧ IsVmNode kA kV n ∧ ClaimsFor idxV dd n.2.1 ∧
      ¬ IxVMCompiledConclusion V dd) ∨
    (∃ (pB pA : List ℕ) (nB nA : ByteNode) (dB dA : Digest16),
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
  (∃ (p : List ℕ) (n : ByteNode) (dd : Digest16), p.length ≤ d ∧
      nodeAt children l n₀ p = some n ∧ IsVmNode kA kV n ∧ ClaimsFor idxV dd n.2.1 ∧
      ¬ IxVMVSetLeafConclusion hΩ dd) ∨
    (∃ (pB pA : List ℕ) (nB nA : ByteNode) (dB dA : Digest16),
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
  have hconc : ∀ (p : List ℕ) (n : ByteNode) (dd : Digest16), p.length ≤ d →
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
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV children calls).Good
        l n → IsVmNode kA kV n → VmChildStatementWithCap rowCap kA kV sysV TV idx n)
    (hclosed : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV children calls).Good
        l n → ∀ c ∈ children l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV) l c ∧
      (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV children calls).Good
        l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idx)
      (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) fun _ _ => 0 := by
  refine childKnowledge_of_forall _ _ _ _ _ _ hstmt
    (fun l n hAcc hG _ => ?_) hclosed
  by_cases hA : IsAggrNode kA kV n
  · obtain ⟨a, b, w, hw, hch⟩ := hAgg.execution l n hA hAcc hG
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
      (∀ l n, Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV) l n →
        (twoKeyRecSystem PA (aiurProfile kV) kA kV Pinned.proofMessagesBytes hvA hvV childrenR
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
    fun l n hA hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hA hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l hr ⟨hacc, hF⟩ => ?_).trans
    (add_le_add (h₀ A adv Q W hQ root hW) (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact not_compiledIxVMConsumerFails_of_valid V hleafValid
      (fun p hp m hm => hall p hp m (nodeAt_pruneLeaves hm)) hF
  · exact Or.inl ⟨hacc, hG⟩

/-- **Shared Core Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` Engine:**
Composes any compiled aggregator `(sourceA, entryA, idxA, vkA, kA, sysA, TA, linkA, unitA, hEntryA)`
with any certified compiled IxVM leaf `(sourceV, entryV, certV, exV, idxV, vkV, kV, sysV, hProgV)`
pinned via `checkCompiledIxVMKeyPin` and `rootChecksFields16B` (ZERO handwritten `IxVMLink`),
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
    (hProgV : VerifiedIxVMProgramFields16BoundedWithCap rowCap sourceV entryV certV)
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf sourceV entryV groupsV = .ok ⟨idV, certV⟩)
    (hexV : sourceV.exportExecution [entryV] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (s₀ : Digest) :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kV)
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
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

/-! ## Section 8a: Track 6 Part A — Full Two-Run (`Binding + Check` & `Binding + CheckEnv`) & Two-Run `no-False` Events -/

/-- **Full concrete `VSet.{u}` compiled-IxVM leaf validity predicate:**
every kind-0 node (`IsVmNode kA kV n`) carrying `ClaimsFor idxV dd n.2.1` establishes
`IxVMVSetFullLeafConclusion hΩ dd`. -/
def CompiledIxVMLeafValidFullVSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxV : ℕ) (n : ByteNode) : Prop :=
  IsVmNode kA kV n → ∀ dd : Digest16, ClaimsFor idxV dd n.2.1 → IxVMVSetFullLeafConclusion hΩ dd

/-- Upgrade `CompiledIxVMLeafValid VSet.{u}` directly to `CompiledIxVMLeafValidFullVSet hΩ`. -/
theorem compiledIxVMLeafValidFullVSet_of_valid (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {n : ByteNode}
    (h : @CompiledIxVMLeafValid.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) kA kV idxV n) :
    CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n :=
  fun hVm dd hcl => ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ (h hVm dd hcl)

/-- **Full concrete `VSet.{u}` compiled-IxVM depth-`d` failure event (`CompiledIxVMVSetFullConsumerFails`):**
extends `CompiledIxVMVSetConsumerFails` (kept untouched for backwards compatibility) so that every
pair `(nB, nA)` of kind-0 leaves at depth `≤ d` also enforces `IxVMVSetFullTwoRunConclusion`
(`IxVMTwoRunConclusion`, `IxVMTwoRunCheckEnvConclusion`, `IxVMNoFalseBindingAndCheckCollision`, AND
`IxVMNoFalseBindingAndCheckEnvCollision`) and every leaf enforces `IxVMVSetFullLeafConclusion`. -/
def CompiledIxVMVSetFullConsumerFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxV : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  (∃ (p : List ℕ) (n : ByteNode) (dd : Digest16), p.length ≤ d ∧
      nodeAt children l n₀ p = some n ∧ IsVmNode kA kV n ∧ ClaimsFor idxV dd n.2.1 ∧
      ¬ IxVMVSetFullLeafConclusion hΩ dd) ∨
    (∃ (pB pA : List ℕ) (nB nA : ByteNode) (dB dA : Digest16),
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

/-- **Full concrete `VSet.{u}` leaf conclusion with IX-19 content fidelity
(`IxVMVSetFullFidelityLeafConclusion`):** extends `IxVMVSetFullLeafConclusion hΩ d8` with
`IxCCAiur.IxVM.CompiledChain.IxVMCompiledSelfContainedFidelityVSet hΩ d8` (`OwnedPublicFidelity`,
`verify_leaf_fidelity_selfContained_VSet`, and all-declaration `no-False`/`no-Empty`/`no-alias-False`
across mutual defs and single/mutual/nested uniform inductive blocks). -/
def IxVMVSetFullFidelityLeafConclusion (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (d16 : Digest16) : Prop :=
  IxVMVSetFullLeafConclusion hΩ d16 ∧
  IxCCAiur.IxVM.CompiledChain.IxVMCompiledSelfContainedFidelityVSet hΩ d16

/-- Upgrade `IxVMCompiledConclusion VSet.{u} d16` directly to
`IxVMVSetFullFidelityLeafConclusion hΩ d16`. -/
theorem ixvmVSetFullFidelityLeafConclusion_of_compiledConclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {d16 : Digest16}
    (hConc : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d16) :
    IxVMVSetFullFidelityLeafConclusion hΩ d16 :=
  ⟨ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ hConc,
   IxCCAiur.IxVM.CompiledChain.ixvmCompiledSelfContainedFidelityVSet_of_compiledConclusion hΩ hConc⟩

/-- **Full concrete `VSet.{u}` + IX-19 fidelity depth-`d` failure event
(`CompiledIxVMVSetFullFidelityConsumerFails`):** extends `CompiledIxVMVSetFullConsumerFails` so
every reached kind-0 leaf enforces `IxVMVSetFullFidelityLeafConclusion hΩ dd` (including
`OwnedPublicFidelity` and all-declaration `no-False` across mutual defs & inductive blocks) and
every pair enforces `IxVMVSetFullTwoRunConclusion hΩ dA dB`. -/
def CompiledIxVMVSetFullFidelityConsumerFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxV : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  (∃ (p : List ℕ) (n : ByteNode) (dd : Digest16), p.length ≤ d ∧
      nodeAt children l n₀ p = some n ∧ IsVmNode kA kV n ∧ ClaimsFor idxV dd n.2.1 ∧
      ¬ IxVMVSetFullFidelityLeafConclusion hΩ dd) ∨
    (∃ (pB pA : List ℕ) (nB nA : ByteNode) (dB dA : Digest16),
      pB.length ≤ d ∧ nodeAt children l n₀ pB = some nB ∧ IsVmNode kA kV nB ∧
      ClaimsFor idxV dB nB.2.1 ∧
      pA.length ≤ d ∧ nodeAt children l n₀ pA = some nA ∧ IsVmNode kA kV nA ∧
      ClaimsFor idxV dA nA.2.1 ∧
      ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)

/-- Any `CompiledIxVMVSetFullFidelityConsumerFails` event reduces deterministically to
`CompiledIxVMConsumerFails VSet.{u}`. -/
theorem compiledIxVMConsumerFails_of_fullFidelityVSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ} {children : Log ByteAns → ByteNode → List ByteNode}
    {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (h : CompiledIxVMVSetFullFidelityConsumerFails hΩ kA kV idxV children n₀ d l) :
    @CompiledIxVMConsumerFails.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) kA kV idxV children n₀ d l := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  rcases h with ⟨p, n, dd, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hpB, hnB, hVB, hclB, hpA, hnA, hVA, hclA, hnot⟩
  · exact Or.inl ⟨p, n, dd, hp, hn, hV, hcl, fun hConc =>
      hnot (ixvmVSetFullFidelityLeafConclusion_of_compiledConclusion hΩ hConc)⟩
  · exact Or.inr ⟨pB, pA, nB, nA, dB, dA, hpB, hnB, hVB, hclB, hpA, hnA, hVA, hclA, fun hTwo =>
      hnot (ixvmVSetFullTwoRunConclusion_of_conclusions hΩ hTwo.1 hTwo.2.1)⟩

/-- Deterministic tree soundness for `CompiledIxVMVSetFullFidelityConsumerFails`. -/
theorem not_compiledIxVMVSetFullFidelityConsumerFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {idxV : ℕ}
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) :
    ¬ CompiledIxVMVSetFullFidelityConsumerFails hΩ kA kV idxV ch n₀ d l := by
  rintro (⟨p, n, dd, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hpB, hnB, hVB, hclB, hpA, hnA, hVA, hclA, hnot⟩)
  · exact hnot (ixvmVSetFullFidelityLeafConclusion_of_compiledConclusion hΩ
      (hleaf l n (hall p n hp hn) hV hV dd hcl).1.1)
  · have hB := hleaf l nB (hall pB nB hpB hnB) hVB hVB dB hclB
    have hA := hleaf l nA (hall pA nA hpA hnA) hVA hVA dA hclA
    exact hnot (ixvmVSetFullTwoRunConclusion_of_conclusions hΩ hB.1.1 hA.1.1)


/-! ## Section 3: Shared Master Proof Combinators -/

section PrivatePcdCombinators
variable {sourceA : Generic.Source Fp} {entryA : String} {progA : Aiur.Modules.Program Fp}
  {kA kV : Key} {sysA sysV : System Goldilocks Digest}
  {TA TV : FixedTrace Goldilocks} {rowCap idxV : ℕ}
  {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
  {hvA : ComputesByteVerifier
    (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA}
  {hvV : ComputesByteVerifier
    (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV}

abbrev CompiledAggrPcdQuant
    (sourceA : Generic.Source Fp) (entryA : String)
    (kA kV : Key) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (rowCap idxV : ℕ)
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (Body :
      (Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop) →
      RecSystem ByteAns ByteNode → (ℕ → ℕ → ℝ) →
      ∀ (A : Type), (Digest × Digest → OracleComp ByteAns A) → ℕ →
        ((Digest × Digest) × A → ByteNode) → ℕ → ℝ → Prop) : Prop :=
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
      Body execChildren R κ A adv Q root d work

abbrev CompiledAggrPcdBody
    (sourceA : Generic.Source Fp) (entryA : String)
    (kA kV : Key) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (rowCap idxV : ℕ)
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (AggrBr : (Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop) →
      (Log ByteAns → ByteNode → Prop) → (Log ByteAns → ByteNode → List ByteNode) → Prop)
    (Leaf : ByteNode → Prop)
    (E : (Log ByteAns → ByteNode → List ByteNode) → ∀ (A : Type),
      ((Digest × Digest) × A → ByteNode) → ℕ → ((Digest × Digest) × A) × Bool → Log ByteAns → Prop) : Prop :=
  CompiledAggrPcdQuant sourceA entryA kA kV sysA sysV TA TV rowCap idxV hvA hvV
    fun execChildren R κ A adv Q root d work =>
      ∃ (Valid : Log ByteAns → ByteNode → Prop)
        (ch : Log ByteAns → ByteNode → List ByteNode),
        (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
          CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
        AggrBr execChildren Valid ch ∧
        (∀ l n, Valid l n → IsVmNode kA kV n → Leaf n) ∧
        (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
        (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
        prob (E ch A root d)
          (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
            (sysV.withFixedCommit default) TV) adv) root) [] ≤
          work / 2 ^ 123 + ∑ k : Fin d, κ k Q

abbrev HandwrittenAggrPcdQuant
    (progA : Aiur.Modules.Program Fp)
    (kA kV : Key) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (rowCap idxV : ℕ)
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (Body :
      Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      RecSystem ByteAns ByteNode → (ℕ → ℕ → ℝ) →
      ∀ (A : Type), (Digest × Digest → OracleComp ByteAns A) → ℕ →
        ((Digest × Digest) × A → ByteNode) → ℕ → ℝ → Prop) : Prop :=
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
      (AggrRel preparedA argsOf execChildren) κ →
    ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
      (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
      Class A adv root →
      ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
      ∀ d : ℕ,
      let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
      let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
      Body preparedA argsOf execChildren R κ A adv Q root d work

abbrev HandwrittenAggrPcdBody
    (progA : Aiur.Modules.Program Fp)
    (kA kV : Key) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (rowCap idxV : ℕ)
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  HandwrittenAggrPcdQuant progA kA kV sysA sysV TA TV rowCap idxV hvA hvV AggrRel
    fun preparedA argsOf execChildren R κ _ adv Q root d work =>
      ∃ (Valid : Log ByteAns → ByteNode → Prop)
        (ch : Log ByteAns → ByteNode → List ByteNode),
        (∀ l n, Valid l n → ¬ IsVmNode kA kV n → AggrRel preparedA argsOf execChildren n (ch l n)) ∧
        (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
        (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
        prob (fun r l => r.2 = true ∧ Fails ch (root r.1) d l)
          (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
            (sysV.withFixedCommit default) TV) adv) root) [] ≤
          work / 2 ^ 123 + ∑ k : Fin d, κ k Q

abbrev DriverLeafFullVSetFacts
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA : Key) (rowCap : Nat) (l : TypedLinked)
    {idV : String → Except String Nat}
    (certV : CompiledCertOf l.prepared.environment.source l.entry idV)
    (exV : Aiur.Execution.Export Fp) (idxV : Nat)
    (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
    (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray) : Prop :=
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
  IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
  (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
  (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
    Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
      (aiurProfile kV).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kV)
        claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
  (∀ n, IsVmNode kA kV n →
    VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
    CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n)

abbrev HandwrittenAggrHeadline
    (progA : Aiur.Modules.Program Fp) (AstPin : Prop)
    (vkA : ByteArray) (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (rowCap : Nat) (l : TypedLinked)
    {idV : String → Except String Nat}
    (certV : CompiledCertOf l.prepared.environment.source l.entry idV)
    (exV : Aiur.Execution.Export Fp) (idxV : Nat)
    (vkV : ByteArray) (kV : Key) (sysV : System Goldilocks Digest)
    (pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
  AstPin ∧
  Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
  (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
  (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
    Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
      (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
        claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
  (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
    Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
      (aiurProfile kV).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kV)
        claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
  ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    HandwrittenAggrPcdBody progA kA kV sysA sysV TA TV rowCap idxV hvA hvV AggrRel Fails

theorem aggrTree_to_canonical
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {a b : Digest8} {w : AggregatePure.AggrStepWitness}
    (hLeaf : ∀ (a : Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl →
      AggregateSpec.AggrTreeLeafProps sem batchClaim (digest32OfDigest8 a) tbl
        (AggregateSpec.canonicalAggrDecodersOn tbl))
    (hbr : ∀ {tbl : List ByteArray}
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
      _root_.Aggr.AggrNodeHolds sem (ctx.stmtOfDigest (digest32OfDigest8 b))) :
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
         ((AggregateSpec.canonicalAggrDecodersOn tbl).stmtOfDigest (digest32OfDigest8 b))) := by
  intro t tbl hroot hsub hcov hadm
  rcases AggregateSpec.blake3BindingOn_or_collision tbl with hB | hCol
  · exact Or.inr (hbr (AggregateSpec.AggrTreeBuildCtx.ofCanonical hB (hLeaf a tbl hB))
      t hroot hsub hcov hadm)
  · exact Or.inl hCol

theorem compiled_aggr_pcd_map_event
    {AggrBr₁ AggrBr₂ : (Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop) →
      (Log ByteAns → ByteNode → Prop) → (Log ByteAns → ByteNode → List ByteNode) → Prop}
    {Leaf₁ Leaf₂ : ByteNode → Prop}
    {E₁ E₂ : (Log ByteAns → ByteNode → List ByteNode) → ∀ (A : Type),
      ((Digest × Digest) × A → ByteNode) → ℕ → ((Digest × Digest) × A) × Bool → Log ByteAns → Prop}
    (hpcd : CompiledAggrPcdBody sourceA entryA kA kV sysA sysV TA TV rowCap idxV hvA hvV
      AggrBr₁ Leaf₁ E₁)
    (hAggrImp : ∀ execChildren Valid ch, AggrBr₁ execChildren Valid ch → AggrBr₂ execChildren Valid ch)
    (hLeafImp : ∀ n, Leaf₁ n → Leaf₂ n)
    (hEImp : ∀ ch A root d r l, E₂ ch A root d r l → E₁ ch A root d r l) :
    CompiledAggrPcdBody sourceA entryA kA kV sysA sysV TA TV rowCap idxV hvA hvV
      AggrBr₂ Leaf₂ E₂ := by
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work
  obtain ⟨Valid, ch, hV, hAggrBr, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  exact ⟨Valid, ch, hV, hAggrImp execChildren Valid ch hAggrBr,
    fun l n hval hVmN => hLeafImp n (hLeafV l n hval hVmN), hG, hVm,
    (prob_mono (hEImp ch A root d) _ _).trans hprob⟩

theorem compiled_aggr_pcd_to_concrete_kappa_drop_aggr
    {AggrBr : (Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop) →
      (Log ByteAns → ByteNode → Prop) → (Log ByteAns → ByteNode → List ByteNode) → Prop}
    {Leaf : ByteNode → Prop}
    {E : (Log ByteAns → ByteNode → List ByteNode) → ∀ (A : Type),
      ((Digest × Digest) × A → ByteNode) → ℕ → ((Digest × Digest) × A) × Bool → Log ByteAns → Prop}
    (hpcd : CompiledAggrPcdBody sourceA entryA kA kV sysA sysV TA TV rowCap idxV hvA hvV
      AggrBr Leaf E) :
    CompiledAggrPcdQuant sourceA entryA kA kV sysA sysV TA TV rowCap idxV hvA hvV
      fun execChildren R κ A adv Q root d work =>
        (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
          (∀ l n, Valid l n → IsVmNode kA kV n → Leaf n) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (E ch A root d)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) []
          p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
          (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
          (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  intro execChildren children calls R Class κ hκ0 hK A adv Q hQ root hcl W hW d NS work hκ
  obtain ⟨Valid, ch, hV, -, hLeafV, hG, hVm, hprob⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK A adv Q hQ root hcl W hW d
  exact ⟨Valid, ch, hV, hLeafV, hG, hVm,
    compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 hprob hκ (Nat.cast_nonneg _)⟩

theorem handwritten_aggr_pcd_to_concrete_kappa
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hpcd : HandwrittenAggrPcdBody progA kA kV sysA sysV TA TV rowCap idxV hvA hvV AggrRel Fails) :
    HandwrittenAggrPcdQuant progA kA kV sysA sysV TA TV rowCap idxV hvA hvV AggrRel
      fun preparedA argsOf execChildren R κ _ adv Q root d work =>
        (∀ k : Fin d, κ k Q ≤ work / 2 ^ 124) →
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n → AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun r l => r.2 = true ∧ Fails ch (root r.1) d l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) []
          p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
          (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
          (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work hκ
  obtain ⟨Valid, ch, hV, hG, hVm, hprob⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK A adv Q hQ root hcl W hW d
  exact ⟨Valid, ch, hV, hG, hVm,
    compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 hprob hκ (Nat.cast_nonneg _)⟩

section DriverLeafAndParametricAggr
variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {l : TypedLinked}
  {groupsV : List (String × List String)}
  {idV : String → Except String Nat}
  {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
  {exV : Aiur.Execution.Export Fp}
  {vkA vkV : ByteArray}
  {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}

theorem leaf_fullVSet_setup_of_prog
    (hDrv : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source l.entry certV)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true) :
    DriverLeafFullVSetFacts hΩ kA rowCap l certV exV idxV vkV kV sysV
      pkgBytesV srcBytesV pinnedPkgV pinnedVkV := by
  obtain ⟨hMod, hProgV⟩ := hDrv
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hpinF, hclV, hchkV⟩ := compiledIxVMKeyPin_facts_e2e hsV hdecV hfixedV hpinV
  obtain ⟨_, _, hpinV1, -, -, -, hcongV, -, -⟩ := deployed_family hdecV hchkV
  have hLeaf : ∀ n, IsVmNode kA kV n →
      VmChildStatementWithCap rowCap kA kV sysV TV idxV n →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n := by
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    exact fun _ _ hStmt =>
      compiledIxVMLeafValidFullVSet_of_valid hΩ
        (compiledIxVMLeafValid_of_vmChildStatementWithCap.{u + 1} Ix.Kernel.VSet.{u}
          hProgV hbV hexV hkV hsV hrootV hStmt)
  exact ⟨hMod, hpinF, hclV, hchkV,
    fun c p m h => (hcongV _ _ c _ p).symm.trans (Pinned.verifyBatchBytes_pinnedOf hdecV hpinV1 h),
    hLeaf⟩

theorem handwritten_aggr_fullVSet_of_fails
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (hSetup : DriverLeafFullVSetFacts hΩ kA rowCap l certV exV idxV vkV kV sysV
      pkgBytesV srcBytesV pinnedPkgV pinnedVkV)
    {Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hNotFails : ∀ (Valid : Log ByteAns → ByteNode → Prop)
      (ch : Log ByteAns → ByteNode → List ByteNode) (l' : Log ByteAns) (n₀ : ByteNode) (d : ℕ),
      (∀ p n, p.length ≤ d → nodeAt ch l' n₀ p = some n → Valid l' n) →
      (∀ l'' n, Valid l'' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) →
      ¬ Fails ch n₀ d l') :
    HandwrittenAggrHeadline _root_.MultiStark.aggregateProgram
      (Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true)
      vkA kA TA sysA rowCap l certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      Fails := by
  obtain ⟨hMod, hpinF, hclV, hchkV, hverV, hLeaf⟩ := hSetup
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA, hverV, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf Fails d
    (fun Valid ch l' n₀ hall hleaf _ _ => hNotFails Valid ch l' n₀ d hall hleaf)
    A adv Q hQ root hcl W hW

theorem fixed_ixvm_aggr_fullVSet_of_fails
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hdecV : decodeKey vkV = some kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (hSetup : DriverLeafFullVSetFacts hΩ kA rowCap l certV exV idxV vkV kV sysV
      pkgBytesV srcBytesV pinnedPkgV pinnedVkV)
    {Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hNotFails : ∀ (Valid : Log ByteAns → ByteNode → Prop)
      (ch : Log ByteAns → ByteNode → List ByteNode) (l' : Log ByteAns) (n₀ : ByteNode) (d : ℕ),
      (∀ p n, p.length ≤ d → nodeAt ch l' n₀ p = some n → Valid l' n) →
      (∀ l'' n, Valid l'' n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) →
      ¬ Fails ch n₀ d l') :
    HandwrittenAggrHeadline progA
      (Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true)
      vkA kA TA sysA rowCap l certV exV idxV vkV kV sysV pkgBytesV srcBytesV pinnedPkgV pinnedVkV
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      Fails := by
  obtain ⟨hMod, hpinF, hclV, hchkV, hverV, hLeaf⟩ := hSetup
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  obtain ⟨hAstA, hAstRec, hvbA, vA, hvA, vV, hvV, hmain⟩ :=
    Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123
      hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, hvbA, hverV, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS work
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
    (CompiledIxVMLeafValidFullVSet hΩ kA kV idxV) κ hK hLeaf Fails d
    (fun Valid ch l' n₀ hall hleaf _ _ => hNotFails Valid ch l' n₀ d hall hleaf)
    A adv Q hQ root hcl W hW

end DriverLeafAndParametricAggr
end PrivatePcdCombinators

/-! ## Section 4: `CertifiedIxVMLinkedBelow` & Driver-Certified (`strictOk`) Generic `SetTheory V` 123-Bit PCD Headlines -/

section CertifiedBelowAggr
variable (V : Type w) [Ix.Kernel.SetTheory V]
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
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)

section WithCap
variable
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
  (s₀ : Digest)
include hdecA hchkA hsA linkA unitA hEntryA cV hbud hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` PCD Headline
(Parametric `rowCap ≤ 2^39`, `CertifiedIxVMLinkedBelow`, ZERO handwritten `IxVMLink`, ZERO `hDepth`):**
Instantiates directly on any shipped certified row cap (e.g. `rowCap = 2^30` with `fuelEraseMin = 2^55`). -/
theorem compiled_ixvm_aggr_pcd_depth_bits_123_withCap :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kV)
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q :=
  compiled_ixvm_aggr_pcd_core_bits_123 V (sem := sem) (batchClaim := batchClaim)
    hdecA hchkA hsA linkA unitA hEntryA
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow cV certV hbud hDepthCap hHfuel)
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV s₀
include hLeaf in
/-- **Canonical-Decoder Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d`
Headline (`CertifiedIxVMLinkedBelow`, parametric `rowCap ≤ 2^39`, ZERO global BLAKE3 injectivity,
ZERO handwritten `IxVMLink`):**
Instantiates the 19-shape tree with `AggregateSpec.canonicalAggrDecodersOn tbl` so any finite
preimage table `tbl` covering `t` yields either a concrete `Blake3CollisionWitness tbl` or the full
`AggregateRootAccepted`, `PinnedAcceptedAggrTree`, `AggrDerivation19`, and `AggrNodeHolds`. -/
theorem compiled_ixvm_aggr_canonical_bits_123_withCap :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kV)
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  obtain ⟨hpinF, hclV, hchkV, hverA, hverV, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_aggr_pcd_depth_bits_123_withCap V (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA cV hbud hbV hexV hkV hsV hdecV hfixedV hrootV hpinV
      hDepthCap hHfuel s₀
  refine ⟨hpinF, hclV, hchkV, hverA, hverV, fun hbatch => ?_, vA, hvA, vV, hvV, ?_⟩
  · obtain ⟨w, hw, hbr⟩ := htree hbatch
    exact ⟨w, hw, aggrTree_to_canonical hLeaf hbr⟩
  · exact compiled_aggr_pcd_map_event hpcd
      (fun _ _ _ hAggrBr l n hval hAggr =>
        let ⟨a, b, w, hw, hexec, hbr⟩ := hAggrBr l n hval hAggr
        ⟨a, b, w, hw, hexec, aggrTree_to_canonical hLeaf hbr⟩)
      (fun _ h => h) (fun _ _ _ _ _ _ h => h)
end WithCap

section DefaultCap
variable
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
  (s₀ : Digest)
include hdecA hchkA hsA linkA unitA hEntryA cV hbud hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` PCD Headline
(Default `rowCap = 2^39`, `CertifiedIxVMLinkedBelow`, directly over standard `VmChildStatement`):**
Drops all handwritten `IxVMLink` hypotheses and plugs directly into the standard two-key
`ChildKnowledgeAfter ... (VmChildStatement kA kV sysV TV idxV) ...` recursion interface. -/
theorem compiled_ixvm_aggr_pcd_depth_bits_123 :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kV)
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_aggr_pcd_depth_bits_123_withCap V (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA cV hbud hbV hexV hkV hsV hdecV hfixedV hrootV hpinV
      hDepthCap hHfuel s₀
include hLeaf in
/-- **Canonical-Decoder Grand Unified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d`
Headline (Default `2^39`, directly over standard `VmChildStatement`).** -/
theorem compiled_ixvm_aggr_canonical_bits_123 :
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkV claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kV).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kV)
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMConsumerFails V kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_aggr_canonical_bits_123_withCap V (sem := sem) (batchClaim := batchClaim) hLeaf
      hdecA hchkA hsA linkA unitA hEntryA cV hbud hbV hexV hkV hsV hdecV hfixedV hrootV hpinV
      hDepthCap hHfuel s₀
end DefaultCap
end CertifiedBelowAggr


/-! ## Mechanical Axiom Audit Fences -/

section CoreAxiomFences

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_of_leafBatch_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_of_leafBatch_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_of_leafBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_of_leafBatch

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_certifiedBelow_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_certifiedBelow_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_certifiedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_certifiedBelow

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_driver_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_driver_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_driver_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_driver_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_VSet_sound_driver_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_VSet_sound_driver_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_VSet_sound_driver_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_VSet_sound_driver_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.vmChildStatementWithCap_of_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vmChildStatementWithCap_of_pinned

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_aggr_pcd_core_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_pcd_core_bits_123

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_aggr_pcd_depth_bits_123_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_pcd_depth_bits_123_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_aggr_pcd_depth_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_pcd_depth_bits_123

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_aggr_pcd_depth_concrete_kappa_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_pcd_depth_concrete_kappa_123

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_aggr_canonical_bits_123_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_canonical_bits_123_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_aggr_canonical_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_canonical_bits_123

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiledIxVMLeafValidFullVSet_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVMLeafValidFullVSet_of_valid

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiledIxVMConsumerFails_of_fullVSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVMConsumerFails_of_fullVSet

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiledIxVMVSetConsumerFails_imp_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVMVSetConsumerFails_imp_full

end CoreAxiomFences

end Refine.EndToEnd.CompiledIxVMAggrE2E
