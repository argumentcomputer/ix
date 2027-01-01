import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom.MultiCircuitEngine
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom.FourCircuit

/-!
# Explicit `no-False` Corollaries Across All Multi-Circuit Standard-QRO Families

Submodule 4 of `Refine.EndToEnd.CompiledIxVMFullQrom`:
- 11 crisp explicit `no-False` (`IxVMNoFalse*Collision`) standard-QRO headlines covering
  `IxVM + EP1` (single-run & two-run), `Aggr + IxVM` (`Catalog`/`DynamicLink`/`LinkedCheckEnv`),
  `IxVM + Aggr + EP1`, and 4-circuit `Frontend + IxVM + Aggr + EP1`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMFullQrom

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System BatchBounds Profile ShardHeader BatchPreamble secondMessage)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Security
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_opt_implies_hyps
   certifiedCutoverChecks_fusedStream_implies_hyps
   checkActivePtrEqCtorBounded activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledEndToEnd
open IxCCAiur.IxVM.CompiledDriverBridge
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   VerifiedFrontendProgramBoundedArgsWithCap verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow
   frontendIxVMComposedConclusion_of_conclusions)
open Refine.Outer (OuterMirrorLenientHolds)
open Refine.EndToEnd.CompiledPcd (CompiledAggrEntrySound CompiledAggrStepWitness)
open IxCCAiur.IxVM.AxiomsTreeSemantics (ClaimBytesCollision)
open Refine.EndToEnd.CompiledIxVMAggrE2E (ShardedPartitionGluedOutcome)
open Refine.EndToEnd.CompiledIxVMOuterE2E (OuterTiling2NarrowMirrorLenientHolds)
open Refine.EndToEnd.CompiledIxVMQrom
open Refine.EndToEnd.CompiledIxVMOuterQrom

universe u


/-! ## Section 4: Explicit `no-False` Corollaries (`IxVMNoFalse*Collision`) Across All
    Multi-Circuit Standard-QRO Families -/

section ExplicitNoFalseQrom

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCapV : Nat}
  {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
  {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
  {frontOptsV : FrontOptions} {frV : Front}
  (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
  {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
  {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true false profileRows = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)} {idV : String → Except String Nat}
  {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
  {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
  {keyV : Key} {sysV : System Goldilocks Digest}
  {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
  (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
  (hsysV : keyV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkBytesV = some keyV)
  (hkeyV : Pinned.keyOk keyV = true)
  (hplainV : Pinned.keyedPlainOk keyV = true)
  (hfixedV : Pinned.noFixedOk keyV = false)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV = true)
  (hDepthCapV : groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
  (hHfuelV : checkStaticHfuelParametric false rowCapV fuelEraseMinV
    certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth
    bindSlopeV bindSlackV
    (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      rowCapV) 0 constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)

include hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-! ### 4A. `IxVM + Constructive EP1` Explicit `no-False` Headlines -/

/-- **2-Circuit Single-Shared-QRO Full-Cap (`~61.0b`) `Check` `no-False` + Constructive Bridge-Free
`LeanTiling2V1` Option C (`SingleCircuit`) Headline:**
Explicit consumer `IxVMNoFalseRunCollision` + `OuterTiling2NarrowMirrorLenientHolds`! -/
theorem compiled_ixvm_ep1_balanced_tiling2_single_check_no_False_VSet_qrom61_strict_withCap
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMNoFalseRunCollision dV refClaim refRoleBytes refConstBytes))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMNoFalseRunCollision dV refClaim refRoleBytes refConstBytes))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_ep1_balanced_tiling2_single_narrow_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hfriO hadmO hpinOkO hmainOkO hplainCO hTO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptV)
  obtain ⟨hQO_acc, hQV_acc, dV, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hclV, hFalse, hNot⟩ := hE
  exact ⟨hQO_acc, hQV_acc, dV, hclV, fun ⟨hMir, hConc⟩ =>
    hNot ⟨hMir, ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse⟩⟩

/-- **2-Circuit Single-Shared-QRO Concrete `~63.5b` (`Ep1V6Tiling2SingleShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) `CheckEnv` `no-False` + Constructive Bridge-Free `LeanTiling2V1` Option C:**
Explicit consumer `IxVMNoFalseCheckEnvRunCollision` + `OuterTiling2NarrowMirrorLenientHolds`! -/
theorem compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO hshapeV
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptV)
  obtain ⟨hQO_acc, hDegO, hQV_acc, hDegV, dV, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hclV, hFalse, hNot⟩ := hE
  exact ⟨hQO_acc, hDegO, hQV_acc, hDegV, dV, hclV, fun ⟨hMir, hConc⟩ =>
    hNot ⟨hMir, ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse⟩⟩

/-- **2-Circuit Three-Attempt Single-Shared-QRO Full-Cap (`~61.0b`) Two-Run `Binding + Check`
`no-False` + Constructive Bridge-Free `LeanTiling2V1` Option C (zero factor-of-2 loss on `sysV`!).** -/
theorem compiled_ixvm_two_run_ep1_balanced_tiling2_single_binding_check_no_False_VSet_qrom61_strict_withCap
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTO : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_ep1_balanced_tiling2_single_narrow_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hfriO hadmO hpinOkO hmainOkO hplainCO hTO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptB attemptA _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptB attemptA)
  obtain ⟨hQO_acc, hQB_acc, hQA_acc, dB, dA, refClaimB, refClaimT, refRoleBytes, refConstBytes,
    rt, falseAddr, hclB, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQO_acc, hQB_acc, hQA_acc, dB, dA, hclB, hclA, fun ⟨hMir, hTwo⟩ =>
    hNot ⟨hMir, hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **2-Circuit Three-Attempt Single-Shared-QRO Concrete `~63.5b` (`Ep1V6Tiling2SingleShape +
IxVm2p23_4096ShShape`, `BatchLogDegLE 23`) Two-Run `Binding + CheckEnv` `no-False` + Constructive
Bridge-Free `LeanTiling2V1` Option C (zero factor-of-2 loss on `sysV`!).** -/
theorem compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO hshapeV
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptB attemptA _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptB attemptA)
  obtain ⟨hQO_acc, hDegO, hQB_acc, hDegB, hQA_acc, hDegA, dB, dA, refClaimB, refClaimT,
    refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ := hE
  refine ⟨hQO_acc, hDegO, hQB_acc, hDegB, hQA_acc, hDegA, dB, dA, hclB, hclA,
    fun ⟨hMir, hTwo⟩ => ?_⟩
  have hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
  exact hNot ⟨hMir, hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse⟩

/-! ### 4B. `Aggr + IxVM` & `IxVM + Aggr + EP1` Explicit `no-False` Headlines -/

section AggrNoFalse

variable
  {sourceA : Source Fp} {entryA : String} {kA : Key} {sysA : System Goldilocks Digest}
  {TA : FixedTrace Goldilocks} {idxA : Nat}
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
  (hsysA : kA.toPinnedSystem = some sysA)
  (hkeyA : Pinned.keyOk kA = true)
  (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true)
  (hTA : fixedTraceOk sysA TA = true)

include linkA unitA hEntryA hsysA hkeyA hplainCA hTA

/-- **2-Key Single-Shared-QRO Full-Cap (`~61.0b`) Shape-16 `Catalog` + Two-Run `Binding + CheckEnv`
`no-False` Headline (ZERO `ChildKnowledgeAfter`, zero factor-of-2 loss on `sysV`!).** -/
theorem compiled_ixvm_aggr_catalog_binding_checkEnv_no_False_VSet_qrom61_strict_withCap
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ}
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA) ^ 2 ≤ 2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptB attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dV
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16)
              (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dV
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_aggr_catalog_vset_qrom61_strict_withCap (batchClaim := batchClaim) hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA hWf hStep
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV hQA hQV hNvA hNvV attemptA attemptB attemptV _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hNvA hNvV attemptA attemptB attemptV)
  obtain ⟨hQA_acc, hQB_acc, hQV_acc, aDig, bDig, dB, dV, refClaimB, refClaimT, refRoleBytes,
    refConstBytes, rt, falseAddr, hclA, hclB, hclV, hFalse, hNot⟩ := hE
  refine ⟨hQA_acc, hQB_acc, hQV_acc, aDig, bDig, dB, dV, hclA, hclB, hclV, fun ⟨hCat, hTwo⟩ => ?_⟩
  have hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
  exact hNot ⟨hCat, hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse⟩

/-- **2-Key Single-Shared-QRO Concrete `~63.5b` (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Shape-17 `DynamicLink` (DLC) + Two-Run `Binding + Check` `no-False` Headline
(ZERO `ChildKnowledgeAfter`!).** -/
theorem compiled_ixvm_aggr_dynamicLink_binding_check_no_False_VSet_qrom63_5_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptB attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseBindingAndCheckClaimFor dB dV
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
               @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16)
              (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseBindingAndCheckClaimFor dB dV
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
                 @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
                 @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_aggr_dynamicLink_vset_qrom63_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV hDLTrace
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV hQA hQV hNvA hNvV attemptA attemptB attemptV _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hNvA hNvV attemptA attemptB attemptV)
  obtain ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQV_acc, hDegV, aDig, bDig, dB, dV, refClaimB, refClaimT,
    refRoleBytes, refConstBytes, rt, falseAddr, hclA, hclB, hclV, hFalse, hNot⟩ := hE
  exact ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQV_acc, hDegV, aDig, bDig, dB, dV, hclA, hclB, hclV,
    fun ⟨hDL, hTwo⟩ =>
      hNot ⟨hDL, hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse⟩⟩

/-- **2-Key Single-Shared-QRO Concrete `~63.5b` (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Shape-18 Mode 1/3a `LinkedCheckEnv` + Two-Run `Binding + CheckEnv` `no-False`
Headline (ZERO `ChildKnowledgeAfter`!).** -/
theorem compiled_ixvm_aggr_linkedCheckEnv_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) →
      _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax EA x, sem.Checked bM Ax (fun _ => False) EA x →
      (∀ y, sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptB attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ (aDig bDig : Digest8) (dB dV : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dV
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA aDig bDig ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ (aDig bDig : Digest8) (dB dV : Digest16)
              (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dV
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA
                   aDig bDig ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dV refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTA : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_aggr_linkedCheckEnv_vset_qrom63_5_strict_withCap (batchClaim := batchClaim) hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV hWf hStep
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV hQA hQV hNvA hNvV attemptA attemptB attemptV _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hNvA hNvV attemptA attemptB attemptV)
  obtain ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQV_acc, hDegV, aDig, bDig, dB, dV, refClaimB, refClaimT,
    refRoleBytes, refConstBytes, rt, falseAddr, hclA, hclB, hclV, hFalse, hNot⟩ := hE
  refine ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQV_acc, hDegV, aDig, bDig, dB, dV, hclA, hclB, hclV,
    fun ⟨hLk, hTwo⟩ => ?_⟩
  have hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
  exact hNot ⟨hLk, hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse⟩

/-- **3-Key Single-Shared-QRO Full-Cap (`~61.5b`-per-term) `IxVM + Aggr (Catalog) + Constructive EP1`
Explicit `CheckEnv` `no-False` Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤
          2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO)) ^ 2 ≤
          2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV)) ^ 2 ≤
          2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨hMod, hPin, hBound⟩ :=
    compiled_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA
      LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO hfriO hadmO hpinOkO hmainOkO hWf hStep
  refine ⟨hMod, hPin, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hQO hNvA hNvV hNvO
      attemptA attemptV attemptO)
  obtain ⟨hQA_acc, hQV_acc, hQO_acc, aDig, bDig, dV, refClaim, refRoleBytes, refConstBytes, rt,
    falseAddr, hclA, hclV, hFalse, hNot⟩ := hE
  exact ⟨hQA_acc, hQV_acc, hQO_acc, aDig, bDig, dV, hclA, hclV, fun ⟨hCat, hConc, hMir⟩ =>
    hNot ⟨hCat, ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩

/-- **3-Key Single-Shared-QRO Concrete `64.0b`-per-term (`Aggr2p22 + IxVm2p23 + Ep1V6Tiling2SingleShape`,
`BatchLogDegLE 23`) `IxVM + Aggr (DynamicLink DLC) + Constructive EP1` Explicit `CheckEnv`
`no-False` Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hBound⟩ :=
    compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA
      LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO hshapeA hshapeV hshapeO hDLTrace
  refine ⟨hMod, hPin, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hQO hNvA hNvV hNvO
      attemptA attemptV attemptO)
  obtain ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, hDegO, aDig, bDig, dV, refClaim, refRoleBytes,
    refConstBytes, rt, falseAddr, hclA, hclV, hFalse, hNot⟩ := hE
  exact ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, hDegO, aDig, bDig, dV, hclA, hclV,
    fun ⟨hDL, hConc, hMir⟩ =>
      hNot ⟨hDL, ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩

/-! ### 4C. 4-Circuit `Frontend + IxVM + Aggr + EP1` Explicit `no-False` Headlines -/

/-- **4-Circuit Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Explicit `CheckEnv`
`no-False` Headline (`Frontend + IxVM + Aggr (Catalog) + Constructive EP1`):**
Explicitly extracts `IxVMNoFalseCheckEnvRunCollision` alongside `FrontendIxVMComposedConclusion`,
`QromAggrCatalogConclusion`, and `OuterTiling2NarrowMirrorLenientHolds` over ONE shared QRO! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)} {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hDepthCapF : groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF : checkStaticHfuelParametric false rowCapF cF.minFuel
      certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth
      cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
      (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums
        ptrSlopeF rowCapF) 0 = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let BA := (Pinned.aiurProfile kA).bounds
    let stepMax := fourCircuitStepMax BF BV BA BO
    let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
    let rowMax := fourCircuitRowMax sysF sysV sysA sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest × Digest → ℕ →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptV attemptA attemptO : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ (dF dV : Digest16) (aDig bDig : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                 QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  obtain ⟨hMod, hPinF, hClF, hImpF, hPinV, hClV, hImpV, hBound⟩ :=
    compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA
      LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO hfriO hadmO hpinOkO hmainOkO hWf hStep
  refine ⟨hMod, hPinF, hClF, hImpF, hPinV, hClV, hImpV,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO)
  obtain ⟨hQF_acc, hQV_acc, hQA_acc, hQO_acc, dF, dV, aDig, bDig, refClaim, refRoleBytes,
    refConstBytes, rt, falseAddr, hclF, hclV, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQF_acc, hQV_acc, hQA_acc, hQO_acc, dF, dV, aDig, bDig, hclF, hclV, hclA,
    fun ⟨hFE, hCat, hMir⟩ =>
      hNot ⟨hFE, hFE.2.2.2.1 refClaim refRoleBytes refConstBytes rt falseAddr hFalse, hCat, hMir⟩⟩

/-- **4-Circuit Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23 + IxVm2p23 +
Aggr2p22 + Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Explicit `CheckEnv` `no-False` Headline:**
Explicitly extracts `IxVMNoFalseCheckEnvRunCollision` alongside `FrontendIxVMComposedConclusion`,
`QromAggrCatalogConclusion`, and `OuterTiling2NarrowMirrorLenientHolds` over ONE shared QRO! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)} {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hDepthCapF : groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length
      certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF : checkStaticHfuelParametric false rowCapF cF.minFuel
      certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth
      cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
      (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums
        ptrSlopeF rowCapF) 0 = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := fourCircuitStepMax BF BV BA BO
    let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
    let rowMax := fourCircuitRowMax sysF sysV sysA sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest × Digest → ℕ →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA NvO : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysA TA) ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptV attemptA attemptO : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            BatchLogDegLE 23 (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (dF dV : Digest16) (aDig bDig : Digest8) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                 QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA aDig bDig ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  obtain ⟨hMod, hPinF, hClF, hImpF, hPinV, hClV, hImpV, hBound⟩ :=
    compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA
      LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO hshapeF hshapeV hshapeA hshapeO hWf hStep
  refine ⟨hMod, hPinF, hClF, hImpF, hPinV, hClV, hImpV,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO)
  obtain ⟨hQF_acc, hDegF, hQV_acc, hDegV, hQA_acc, hDegA, hQO_acc, hDegO,
    dF, dV, aDig, bDig, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hclF, hclV, hclA, hFalse, hNot⟩ := hE
  exact ⟨hQF_acc, hDegF, hQV_acc, hDegV, hQA_acc, hDegA, hQO_acc, hDegO,
    dF, dV, aDig, bDig, hclF, hclV, hclA, fun ⟨hFE, hCat, hMir⟩ =>
      hNot ⟨hFE, hFE.2.2.2.1 refClaim refRoleBytes refConstBytes rt falseAddr hFalse, hCat, hMir⟩⟩

end AggrNoFalse

end ExplicitNoFalseQrom

/-! ### Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_ep1_balanced_tiling2_single_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_tiling2_single_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_balanced_tiling2_single_binding_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_ep1_balanced_tiling2_single_binding_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_catalog_binding_checkEnv_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_catalog_binding_checkEnv_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_dynamicLink_binding_check_no_False_VSet_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_dynamicLink_binding_check_no_False_VSet_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_linkedCheckEnv_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_linkedCheckEnv_binding_checkEnv_no_False_VSet_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_checkEnv_no_False_VSet_qrom64_strict_withCap

end Refine.EndToEnd.CompiledIxVMFullQrom
