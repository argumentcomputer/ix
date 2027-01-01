import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E.Core
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E.WireGlue
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E.DriverWithCap

/-!
# Driver-Certified Default `2^39` Cap & Certified Fused Compiled-IxVM-in-Aggregation 123-Bit Headlines

Submodule 4 of `Refine.EndToEnd.CompiledIxVMAggrE2E`:
- Default `2^39` cap driver-certified (`strictOk`) 123-bit PCD headlines over standard
  `VmChildStatement` (`Section 5 DefaultCap`),
- Certified fused (`InlineFuse` + `DeadJpErase` + `--const-fold`) leaf and aggregation 123-bit
  PCD headlines (`Section 7b`).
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

/-! ## Section 5 (Default `2^39` Cap): Unified Driver-Certified 123-Bit Depth-`d` PCD Headlines -/

section DriverHeadlines
variable (V : Type w) [Ix.Kernel.SetTheory V]
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {accepts : Ix.DynamicLink.TraceRelation}
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  (hLeaf : ∀ (a : Digest8) (tbl : List ByteArray), AggregateSpec.Blake3BindingOn tbl →
    AggregateSpec.AggrTreeLeafProps sem batchClaim (digest32OfDigest8 a) tbl
      (AggregateSpec.canonicalAggrDecodersOn tbl))
  (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
    sem.DynamicLinkValid s →
    accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
  {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
  (hWf : WellFounded (fun y x => sem.Dep x y))
  (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
    (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
  (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
  (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
  (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
  (Dep : _root_.Address → _root_.Address → Prop)
  {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
  {progA : Aiur.Modules.Program Fp}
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
  {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
  {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
  (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkV = some kV)
  (hfixedV : Pinned.noFixedOk kV = false)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)

section DefaultCap
variable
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
  (s₀ : Digest)
include hdecA hchkA hsA
  hFrontDrv hLinkDrv hStrict hBind hRunTrans hBindFids
  hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

section DriverAggrE2EDefault
include sem batchClaim linkA unitA hEntryA

/-- **Direct Driver-Certified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` PCD Headline
(Default `2^39`, `strictOk = true`, directly over standard `VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_e2e_bits_123_strict :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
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
    compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap V (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
end DriverAggrE2EDefault

section VSetDefault
include hΩ

section CompiledAggrSemDefault
include sem batchClaim linkA unitA hEntryA

/-- **Concrete `VSet.{u}` Grand Unified Consistency & `no-False` (`Check` + `CheckEnv`)
123-Bit Depth-`d` PCD Headline (Default `2^39`, `strictOk = true`, over standard `VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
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
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
/-- **End-to-End Concrete-`κ` + Fixed-Budget Driver-Certified `VSet.{u}` Corollary (`2^39`):**
Default `rowCap = 2^39` specialization over standard `VmChildStatement`. -/
theorem compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict :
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
include hLeaf in
/-- **Ultimate Driver-Certified Canonical-Decoder Concrete-`VSet.{u}` 123-Bit Depth-`d` PCD
Headline (Default `2^39`, `strictOk = true`, over standard `VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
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
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) hLeaf
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
/-- **Track 6 Part A Headline (Default `2^39`, `strictOk = true`, over standard `VmChildStatement`):**
Full `VSet.{u}` two-run (`Binding + Check` & `Binding + CheckEnv`) consistency and single/two-run
`no-False` in 123-bit depth-`d` PCD. -/
theorem compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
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
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for Track 6 Part A (`2^39`):** -/
theorem compiled_ixvm_driver_aggr_full_VSet_concrete_kappa_123_strict :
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_full_VSet_concrete_kappa_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
/-- **Track 6 Part B Sharded-Glue Headline (Default `2^39`, `strictOk = true`, over `VmChildStatement`):** -/
theorem compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict :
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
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
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for Track 6 Part B Sharded-Glue (`2^39`):** -/
theorem compiled_ixvm_driver_aggr_sharded_glue_concrete_kappa_123_strict :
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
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
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_sharded_glue_concrete_kappa_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
/-- **`hCoh`-Free Sharded-Glue 123-Bit PCD Headline (Default `2^39`, `strictOk = true`,
over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict :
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                ∃ (bindRef : ByteArray) (b : _root_.Address)
                  (shardSpecs : List (ByteArray × Ix.Claim)),
                  PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                  (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                    shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                    IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                    @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
                  ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for `hCoh`-Free Sharded-Glue
(Default `2^39`).** -/
theorem compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_concrete_kappa_123_strict :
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                ∃ (bindRef : ByteArray) (b : _root_.Address)
                  (shardSpecs : List (ByteArray × Ix.Claim)),
                  PcdShardedPartitionWitness kA kV idxV ch (root r.1) d l bindRef b shardSpecs ∧
                  (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                      (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                    shards.map (fun s => (s.claimBytes, s.claim)) = shardSpecs →
                    IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                    @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
                  ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_concrete_kappa_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
end CompiledAggrSemDefault

section ShardedDefault
include cfg view hashedBlobs refs b₀ entries Dep

section CompiledLeafDefault
include linkA unitA hEntryA

/-- **Track 6 Part B Concrete `CompiledLeaf` + `PartitionGlue.compiledPartitionCoherence_of_partitionGlue`
Sharded-Tree Headline (Default `2^39`, `strictOk = true`, over `VmChildStatement`):** -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict :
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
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
                    ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for Track 6 Part B
`CompiledLeaf` + `PartitionGlue` Sharded-Tree (`2^39`):** -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_concrete_kappa_123_strict :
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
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
                    ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b shardSpecs)))
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_concrete_kappa_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
/-- **`hCoh`-Free Concrete `CompiledLeaf` + `PartitionCoherence.TopoShardOrdered` Sharded-Tree
123-Bit PCD Headline (Default `2^39`, `strictOk = true`, over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict :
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Corollary for `hCoh`-Free `CompiledLeaf`
Sharded-Tree (Default `2^39`).** -/
theorem compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_concrete_kappa_123_strict :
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) []
            p ≤ (1 + (d : ℝ)) * (work / 2 ^ 123) ∧
            (work ≤ 2 ^ 60 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 63) ∧
            (work ≤ 2 ^ 80 → p ≤ (1 + (d : ℝ)) / (2 : ℝ) ^ 43) := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_concrete_kappa_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
end CompiledLeafDefault

/-- **Production Handwritten Aggregator (`MultiStark.aggregateProgram`) × Driver-Certified
Compiled IxVM + `VSet.{u}` + `TopoShardOrdered` 123-Bit PCD Headline (Default `2^39`,
`strictOk = true`, over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
include hprog in
/-- **Production Fixed-Leaf-VK Handwritten Aggregator (`FixedIxvmKey`) × Driver-Certified Compiled
IxVM + `VSet.{u}` + `TopoShardOrdered` 123-Bit PCD Headline (Default `2^39`, `strictOk = true`,
over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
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
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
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
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                  kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
end ShardedDefault

section CatalogDefault
include sem batchClaim ValidElem hWf hStep

include linkA unitA hEntryA in
/-- **Compiled Aggregator × Driver-Certified Compiled IxVM Multi-Member Shape-16 `Catalog` (`.ixc`)
+ `VSet.{u}` + `TopoShardOrdered` 123-Bit PCD Headline (Default `2^39`, `strictOk = true`, over
`VmChildStatement`).** -/
theorem compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict :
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
/-- **Production Handwritten Aggregator (`MultiStark.aggregateProgram`) × Driver-Certified Compiled
IxVM Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered` 123-Bit PCD
Headline (Default `2^39`, `strictOk = true`, over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
include hprog in
/-- **Production Fixed-Leaf-VK Handwritten Aggregator (`FixedIxvmKey`) × Driver-Certified Compiled
IxVM Multi-Member Shape-16 `Catalog` (`.ixc`) + `VSet.{u}` + `TopoShardOrdered` 123-Bit PCD
Headline (Default `2^39`, `strictOk = true`, over `VmChildStatement`).** -/
theorem compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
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
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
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
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  simpa only [vmChildStatementWithCap_2_39_eq] using
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
end CatalogDefault
end VSetDefault
end DefaultCap
end DriverHeadlines


/-! ## Section 7b: Certified Fused (`InlineFuse` + `DeadJpErase` + `--const-fold`) Aggregation E2E Headlines -/

/-- Direct fused driver-certified (`strictOk`, `inlineFuse := true`, `deadJpErase := true`,
arbitrary `constFold : Bool`) compiled-IxVM leaf soundness (`rowCap ≤ 2^39`) into
`IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_leaf_sound_driver_strict_withCap_fused
    (V : Type w) [Ix.Kernel.SetTheory V]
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
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    {pre : BatchPreamble Goldilocks Digest} {d : Digest16}
    (hFacts : LeafFactsWithCap rowCap kV sysV
      (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables)
      idxV d pre) :
    IxVMCompiledConclusion V d :=
  compiled_ixvm_leaf_sound_withCap V
    (driver_strict_fused_to_certified_and_artifact hFrontDrv hLinkDrv hStrict hBind hRunTrans c23
      hBindFids hStubs certV hDepthCap hHfuel).2
    hbV hexV hkV hsV hrootV hFacts

/-- **Certified Fused Driver-Certified Compiled-IxVM-in-Compiled-Aggregation 123-Bit Depth-`d` PCD
Headline (Parametric `rowCap ≤ 2^39`, `inlineFuse := true`, `deadJpErase := true`, arbitrary
`constFold : Bool`, `strictOk = true`).** -/
theorem compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap_fused
    (V : Type w) [Ix.Kernel.SetTheory V]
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
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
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
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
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
  obtain ⟨hMod, hProgV⟩ :=
    driver_strict_fused_to_certified_and_artifact hFrontDrv hLinkDrv hStrict hBind hRunTrans c23
      hBindFids hStubs certV hDepthCap hHfuel
  exact ⟨hMod,
    compiled_ixvm_aggr_pcd_core_bits_123 V (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hProgV
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV s₀⟩

/-- **Certified Fused Concrete `VSet.{u}` Consistency & `no-False` (`Check` + `CheckEnv`) 123-Bit
Depth-`d` PCD Headline (Parametric `rowCap ≤ 2^39`, `inlineFuse := true`, `deadJpErase := true`,
arbitrary `constFold : Bool`, `strictOk = true`).** -/
theorem compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap_fused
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
    (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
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
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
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
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidVSet hΩ kA kV idxV n) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ CompiledIxVMVSetConsumerFails hΩ kA kV idxV ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              work / 2 ^ 123 + ∑ k : Fin d, κ k Q := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, htree, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap_fused.{u + 1} Ix.Kernel.VSet.{u}
      (sem := sem) (batchClaim := batchClaim)
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hStubs hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hpinF, hclV, hchkV, hverA, hverV, htree, vA, hvA, vV, hvV,
    compiled_aggr_pcd_map_event hpcd (fun _ _ _ h => h)
      (fun _ h => compiledIxVMLeafValidVSet_of_valid hΩ h)
      (fun _ _ _ _ _ _ ⟨hacc, hF⟩ => ⟨hacc, compiledIxVMConsumerFails_of_VSet hΩ hF⟩)⟩


/-! ## Mechanical Axiom Audit Fences -/

section DriverDefaultAndFusedAxiomFences

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_e2e_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_VSet_concrete_kappa_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_canonical_VSet_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_full_VSet_and_no_False_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_full_VSet_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_full_VSet_concrete_kappa_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_VSet_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_concrete_kappa_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_VSet_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_concrete_kappa_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_VSet_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_sharded_glue_topoOrdered_concrete_kappa_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_concrete_kappa_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_concrete_kappa_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_catalog_VSet_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_driver_strict_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_leaf_sound_driver_strict_withCap_fused

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_e2e_bits_123_strict_withCap_fused

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_aggr_VSet_consistency_and_no_False_bits_123_strict_withCap_fused

end DriverDefaultAndFusedAxiomFences

end Refine.EndToEnd.CompiledIxVMAggrE2E
