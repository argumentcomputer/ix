import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.CompositionInfra
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMShippedOuterQrom.ZkEngine

/-!
# Single-Hop Standard-QRO Composition of `CompiledIxVM` & `Frontend` with Hiding `OuterZkCompact`
(`Refine.EndToEnd.CompiledIxVMShippedOuterQrom.SingleHopZk`)

Submodule 5 of `Refine.EndToEnd.CompiledIxVMShippedOuterQrom` (independent of `TransEngine` and
`SingleHopTrans`):
- Section 4A: Single-run `CompiledIxVM` + shipped 1-shard hiding `--stark-zk` `OuterZkCompact`
  (`61.5b` full-cap and `63.5b` / `64.0b` tightened `IxVm2p23`);
- Section 4B: Explicit `no-False` (`Check`, `CheckEnv`, `Binding + {Check,CheckEnv}`) headlines
  in `VSet.{u}`;
- Section 4C: 3-circuit single-shared-QRO `Frontend → IxonLite → Compiled IxVM` + shipped hiding
  `OuterZkCompact` capstones.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMShippedOuterQrom

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Oracle.MerkleRO Cryptix.CertiFRI.Sponge Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.PcsRbr
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.P3.KeyChecked
open Cryptix.CertiFRI.Exec.Transcript (answer)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Security
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_opt_implies_hyps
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
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   VerifiedFrontendProgramBoundedArgsWithCap verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow
   frontendIxVMComposedConclusion_of_conclusions)
open Refine.EndToEnd.CompiledIxVMQrom
open Refine.EndToEnd.CompiledIxVMOuterQrom
open Refine.EndToEnd.CompiledIxVMFullQrom
open Refine.EndToEnd.CompressWrapMultiHopE2E hiding ShippedOuterProgram
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E

universe u

/-! ## Section 4: Single-Hop Standard-QRO Composition of `CompiledIxVM` & `Frontend`
with Shipped 1-Shard Hiding `--stark-zk` `OuterZkCompact` -/

section ShippedZkOuterQrom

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

/-- **Single-Hop Hiding (`--stark-zk`) `OuterZkCompact` Option C (`SingleCircuit`, `~61.5b`
per-term / `~61.0b` max) + `CompiledIxVM` (`VSet.{u}`):** composes `CompiledIxVM` with ANY shipped
1-shard hiding `--stark-zk` `OuterZkCompact` verifier (`CompressWrap::verify_root` OR
`FixedHop::verify_root`, `ultra` / `balanced` / `fast`) over ONE shared QRO with joint classical
pre-adversary keygen (`sharedFixedRootH` + `sharedFixedRootZkH`). -/
theorem compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest16,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
        (sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQV_acc.2.1) hclV hFBV,
        shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom61_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Single-Hop Hiding (`--stark-zk`) `OuterZkCompact` Option B (`MixedStrict`,
`PO.rejectInactivePreprocessed = true`, `~61.5b` per-term / `~61.0b` max) + `CompiledIxVM`.** -/
theorem compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom61_strict_withCap
    {PO : Profile} (hrejO : PO.rejectInactivePreprocessed = true)
    (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2MixedLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest16,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
        (sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQV_acc.2.1) hclV hFBV,
        shippedOuterZkCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom hrejO outerProg
          prepO hmO LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom61_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Single-Hop Tightened `64.0b`/`63.5b` (`IxVm2p23` + `OuterZkCompact64Shape`) Hiding
(`--stark-zk`) `OuterZkCompact` Option C (`SingleCircuit`) + `CompiledIxVM` (`VSet.{u}`).** -/
theorem compiled_ixvm_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              BatchLogDegLE 23 (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest16,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hrwO hmlO hckO
    hksO hrootO hTO hshapeO (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_parts hwO hrwO hmlO hckO hksO hrootO
        (sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQV_acc.2.1) hclV hFBV,
        shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom63_5_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Single-Hop Tightened `64.0b`/`63.5b` (`IxVm2p23` + `OuterZkCompact64Shape`) Hiding
(`--stark-zk`) `OuterZkCompact` Option B (`MixedStrict`, `PO.rejectInactivePreprocessed = true`)
+ `CompiledIxVM` (`VSet.{u}`).** -/
theorem compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) (hrejO : PO.rejectInactivePreprocessed = true)
    {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2MixedLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              BatchLogDegLE 23 (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dV : Digest16,
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hrwO hmlO hckO
    hksO hrootO hTO hshapeO (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_parts hwO hrwO hmlO hckO hksO hrootO
        (sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
          SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
          (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQV_acc.2.1) hclV hFBV,
        shippedOuterZkCompact_mixedStrict_to_compressWrapMirrorLenient_of_qrom hrejO outerProg
          prepO hmO LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom63_5_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Two-Run (`Binding + {Check,CheckEnv}`, zero factor-of-2 loss on `sysV`) Full-Cap
(`~61.5b`/`~61.0b`) + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C (`SingleCircuit`).** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dB dA : Digest16,
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dB dA : Digest16,
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBB := Classical.byContradiction fun hnb =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inl hnb⟩
      have hFBA := Classical.byContradiction fun hna =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inr hna⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
        (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQB_acc.2.1) hclB hFBB
      have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
        (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQA_acc.2.1) hclA hFBA
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
        (sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA,
        shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom61_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-- **Two-Run (`Binding + {Check,CheckEnv}`, zero factor-of-2 loss on `sysV`) Tightened
`64.0b`/`63.5b` (`IxVm2p23` + `OuterZkCompact64Shape`) + Shipped Hiding (`--stark-zk`)
`OuterZkCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dB dA : Digest16,
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ dB dA : Digest16,
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuterZk2StepMax BV PO.bounds
  let cM := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk2RowMax sysV sysO kO
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two s₀ sysV TV BV hshapeV hTV
    (le_shippedOuterZk2StepMax_1 BV PO.bounds) (le_shippedOuterZk2ChunkMax_1 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_1 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.fst _
    (queryBound_twoPlainZkKeygenComp_1 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.fst (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hrwO hmlO hckO
    hksO hrootO hTO hshapeO (le_shippedOuterZk2StepMax_2 BV PO.bounds)
    (le_shippedOuterZk2ChunkMax_2 sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk2RowMax_2 sysV sysO kO)
    (twoPlainZkKeygenComp sM cM rM sysV sysO TV TO) (default, default) Prod.snd _
    (queryBound_twoPlainZkKeygenComp_2 sM cM rM sysV sysO TV TO)
    (fun H => congrArg Prod.snd (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H))
    ((le_max_right _ _).trans hfslots) ((le_max_right _ _).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  intro NTV NTO p
  have hsum : p ≤
      (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) := by
    exact avg_measProb_le_add_keygen (run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO)
      (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
      hV hO (fun H a hBad => by
      obtain ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, hNot⟩ := hBad
      have hrun := run_twoPlainZkKeygenComp s₀ sM cM rM sysV sysO TV TO H
      by_contra hcon; rw [not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
      have hFBB := Classical.byContradiction fun hnb =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inl hnb⟩
      have hFBA := Classical.byContradiction fun hna =>
        hcon.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inr hna⟩
      have hFBO := Classical.byContradiction fun hno => hcon.2 ⟨hQO_acc, hno⟩
      have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
        (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQB_acc.2.1) hclB hFBB
      have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
        (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQA_acc.2.1) hclA hFBA
      have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_parts hwO hrwO hmlO hckO hksO hrootO
        (sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
      exact hNot ⟨ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA,
        shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
          LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)
  exact ⟨hsum, hsum.trans (qrom63_5_two_term_le_max_shipped (by positivity) (by positivity))⟩

/-! ### 4B. Explicit `no-False` (`Check`, `CheckEnv`, `Binding + {Check,CheckEnv}`) Headlines
with Shipped Hiding `--stark-zk` `OuterZkCompact` -/

/-- **Single-Hop Hiding (`--stark-zk`) `OuterZkCompact` Option C + `Check` `no-False` (`VSet.{u}`,
full-cap `~61.5b`/`~61.0b`).** -/
theorem compiled_ixvm_shippedOuterZkCompact_single_check_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                IsFalseCheckClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (IxVMNoFalseRunCollision dV refClaim refRoleBytes refConstBytes ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.2⟩

/-- **Single-Hop Hiding (`--stark-zk`) `OuterZkCompact` Option C + `CheckEnv` `no-False`
(`VSet.{u}`, full-cap `~61.5b`/`~61.0b`).** -/
theorem compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.2⟩

/-- **Single-Hop Tightened `64.0b`/`63.5b` (`IxVm2p23` + `OuterZkCompact64Shape`) Hiding
(`--stark-zk`) `OuterZkCompact` Option C + `CheckEnv` `no-False` (`VSet.{u}`).** -/
theorem compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptV : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptV ds a) ∧
              BatchLogDegLE 23 (attemptV ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
                IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV PO hwO hrwO hmlO hckO hksO hrootO hTO hshapeO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptV outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptV outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hDegV, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQV_acc, hDegV, hQO_acc, dV, refClaim, refRoleBytes,
      refConstBytes, rt, falseAddr, hclV, hFalse, hNot⟩ =>
    ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, fun ⟨hConc, hMir⟩ =>
      hNot ⟨ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + Check` `no-False` (`VSet.{u}`, full-cap `~61.5b`/`~61.0b`) + Shipped
Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + CheckEnv` `no-False` (`VSet.{u}`, full-cap `~61.5b`/`~61.0b`) + Shipped
Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ) / (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom61_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      preO hdecO hksO hchkO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, refClaimB, refClaimT,
      refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hQA_acc, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + Check` `no-False` (`VSet.{u}`, tightened `64.0b`/`63.5b` `IxVm2p23` +
`OuterZkCompact64Shape`) + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV PO hwO hrwO hmlO hckO hksO hrootO hTO hshapeO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      hNot ⟨hTwo, ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse, hMir⟩⟩) hB.2⟩

/-- **Two-Run `Binding + CheckEnv` `no-False` (`VSet.{u}`, tightened `64.0b`/`63.5b` `IxVm2p23` +
`OuterZkCompact64Shape`) + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk2StepMax BV PO.bounds
    let chunkMax := shippedOuterZk2ChunkMax sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk2RowMax sysV sysO kO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV NvO : ℕ}
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueriesZk starkModel sysO TO ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptB attemptA : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest →
        ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      let p :=
        (1 / (Fintype.card
            (ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width) : ℝ)) *
          ∑ H : ShippedOuterZk2SpongeQuery sysV BV sysO kO PO.bounds →
              PinnedSpongeAns fslots slots width,
            measProb (fun a =>
              let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
              let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                stepMax chunkMax rowMax H
              let ds := (dV_H, dO_H)
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptB ds a) ∧
              BatchLogDegLE 23 (attemptB ds a) ∧
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptA ds a) ∧
              BatchLogDegLE 23 (attemptA ds a) ∧
              QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
                (outputO ds a).1 (outputO ds a).2 ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
                batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                     (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                     dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                   OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                     (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
              (runWithOracle H
                (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                       sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                         stepMax chunkMax rowMax H))
                (permOracleV pinnedOpY) ψ0 Q)
      p ≤ (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
          (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTV : ℝ) / 2 ^ 64) ^ 2) ∧
      p ≤ (7 / 8 : ℝ) *
          ((max (Q + 2 * NvV + 2 * NTV + NTO : ℝ) (Q + NvO + 2 * NTO + NTV : ℝ)) ^ 2 / (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
      hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      hshapeV PO hwO hrwO hmlO hckO hksO hrootO hTO hshapeO outerProg prepO hmO LO hsrcO hfindO hresO hretO
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvV NvO hQV hQO hNvV hNvO attemptB attemptA outputO _ => ?_⟩
  have hB := hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQV hQO hNvV hNvO attemptB attemptA outputO
  refine ⟨avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.1,
    avg_measProb_mono_shipped (fun H a ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ =>
    ⟨hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dB, dA, hclB, hclA, fun ⟨hTwo, hMir⟩ =>
      let hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
      hNot ⟨hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse, hMir⟩⟩) hB.2⟩

/-! ### 4C. 3-Circuit Single-Shared-QRO: `Frontend → IxonLite → Compiled IxVM` + Shipped
Hiding `--stark-zk` `OuterZkCompact` -/

section FrontendZkOuterQrom

variable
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
    (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
    0 = true)
  (hTF : fixedTraceOk sysF
    (FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF
  hDepthCapF hHfuelF hTF

/-- **3-Circuit Full-Cap (`~61.5b`-per-term) `Frontend (verifyElabIxonLitePure) → IxonLite →
Compiled IxVM` + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_qrom61_5_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk3StepMax BF BV PO.bounds
    let chunkMax := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk3RowMax sysF sysV sysO kO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptV : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ dF dV : Digest16,
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      (1 / (Fintype.card (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
              stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ dF dV : Digest16,
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                       stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTF + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptV outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk3StepMax BF BV PO.bounds
  let cM := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk3RowMax sysF sysV sysO kO
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_shippedOuterZk3StepMax_1 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_1 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_1 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainZkKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk3StepMax_2 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_2 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_2 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainZkKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk3StepMax_3 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_3 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_3 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainZkKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hQV_acc, hQO_acc, dF, dV, hclF, hclV, hNot⟩ := hBad
    have hrun := run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
    have hFBV := Classical.byContradiction fun hnv => hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_aiurProfile_shipped SF.hbs hQF_acc.2.1) hclF hFBF
    have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQV_acc.2.1) hclV hFBV
    have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
      (sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl,
      shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)).trans_eq (by push_cast; ring)

/-- **3-Circuit Full-Cap (`~61.5b`-per-term) `Frontend → IxonLite → Compiled IxVM` Two-Run
`Binding + Check` `no-False` + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_5_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk3StepMax BF BV PO.bounds
    let chunkMax := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk3RowMax sysF sysV sysO kO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptB attemptA : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      (1 / (Fintype.card (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
              stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                 @IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                       stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + (NTF + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptB attemptA outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk3StepMax BF BV PO.bounds
  let cM := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk3RowMax sysF sysV sysO kO
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_shippedOuterZk3StepMax_1 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_1 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_1 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainZkKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk3StepMax_2 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_2 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_2 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainZkKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk3StepMax_3 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_3 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_3 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainZkKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hQB_acc, hQA_acc, hQO_acc, dF, dB, dA, refClaimB, refClaimT, refRoleBytes,
      refConstBytes, rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ := hBad
    have hrun := run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
    have hFBB := Classical.byContradiction fun hnb =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inl hnb⟩
    have hFBA := Classical.byContradiction fun hna =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inr hna⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_aiurProfile_shipped SF.hbs hQF_acc.2.1) hclF hFBF
    have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQB_acc.2.1) hclB hFBB
    have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQA_acc.2.1) hclA hFBA
    have hTwo := ixvmTwoRunConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA
    have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
      (sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cA, hTwo,
      ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hFalse,
      shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)).trans_eq (by push_cast; ring)

/-- **3-Circuit Full-Cap (`~61.5b`-per-term) `Frontend → IxonLite → Compiled IxVM` Two-Run
`Binding + CheckEnv` `no-False` + Shipped Hiding (`--stark-zk`) `OuterZkCompact` Option C.** -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap
    {PO : Profile} (preO : HidingPreset)
    {vkBytesO : ByteArray} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdecO : decodeZkKey vkBytesO = some kO) (hksO : kO.toSystem = some sysO)
    (hchkO : PO.zkKeyChecksSingleImported preO vkBytesO TO false true = true)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := shippedOuterZk3StepMax BF BV PO.bounds
    let chunkMax := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk3RowMax sysF sysV sysO kO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueriesZk starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptB attemptA : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      (1 / (Fintype.card (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
              stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            QromAcceptedOuterZkCompactShared stepMax chunkMax rowMax s₀ PO kO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                       stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + (NTF + NTO) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptB attemptA outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let sM := shippedOuterZk3StepMax BF BV PO.bounds
  let cM := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk3RowMax sysF sysV sysO kO
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (le_shippedOuterZk3StepMax_1 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_1 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_1 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainZkKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_two s₀ keyV sysV TV hkeyV hsysV hTV
    (le_shippedOuterZk3StepMax_2 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_2 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_2 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainZkKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompactZk_imported_fixedKeygenFieldBase_stdQro61_5_shared preO hdecO hksO hchkO
    s₀ (le_shippedOuterZk3StepMax_3 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_3 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_3 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainZkKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hQB_acc, hQA_acc, hQO_acc, dF, dB, dA, refClaimB, refClaimT, refRoleBytes,
      refConstBytes, rt, falseAddr, hclF, hclB, hclA, hFalse, hNot⟩ := hBad
    have hrun := run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
    have hFBB := Classical.byContradiction fun hnb =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inl hnb⟩
    have hFBA := Classical.byContradiction fun hna =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hQA_acc.1, hQA_acc.2.1, Or.inr hna⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_aiurProfile_shipped SF.hbs hQF_acc.2.1) hclF hFBF
    have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQB_acc.2.1) hclB hFBB
    have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
      (lookupRows_lt_of_aiurProfile_shipped SV.hbs hQA_acc.2.1) hclA hFBA
    have hTwo := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA
    have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_imported hdecO hksO hchkO
      (sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cA, hTwo,
      ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse,
      shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d hQO_acc hFBO⟩)).trans_eq (by push_cast; ring)

/-- **3-Circuit Tightened `64.0b` (`IxVm2p23` + `OuterZkCompact64Shape`) `Frontend → IxonLite →
Compiled IxVM` Two-Run `Binding + CheckEnv` `no-False` + Shipped Hiding (`--stark-zk`)
`OuterZkCompact` Option C.** -/
theorem compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap
    {BF : BatchBounds} (hshapeF : IxVm2p23_4096ShShape sysF BF)
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (PO : Profile) {kO : ZkKey} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks} {d₀O : Digest}
    (hwO : kO.key.wireOk = true) (hrwO : kO.randomizerWidth < 65536) (hmlO : kO.minLogDegree < 65536)
    (hckO : kO.check = true) (hksO : kO.toSystem = some sysO)
    (hrootO : kO.key.preprocessedCommit = some #[d₀O]) (hTO : fixedTraceOkZk sysO TO = true)
    (hshapeO : OuterZkCompact64Shape sysO PO)
    (outerProg : ShippedOuterProgram) (prepO : Aiur.Modules.Prepared outerProg.prog)
    (hmO : outerProg.Matches prepO)
    (LO : OuterTiling2SingleLink sysO TO) (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection outerProg.prog prepO.environment.assembly.instances}
    (hfindO : prepO.find? outerProg.entry = some selO)
    (hresO : selO.resolved.name = outerProg.entry)
    (hretO : tiling2RetainedOkB outerProg.retained LO.base = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := shippedOuterZk3StepMax BF BV PO.bounds
    let chunkMax := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
    let rowMax := shippedOuterZk3RowMax sysF sysV sysO kO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : max 32 defaultTensorChallengeCap ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (sysO.fri.numQueries + 1)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds j, IsUnitary (advU ds j))
      {ψ0 : QState (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvO : ℕ}
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueriesZk starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueriesZk starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueriesZk starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : shardQueriesPrunedSponge sysO PO.bounds.toBounds 32 ≤ NvO)
      (attemptF attemptB attemptA : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (outputO : Digest × Digest × Digest →
        ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        ByteArray × ByteArray)
      [∀ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
            stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
            (outputO ds a).1 (outputO ds a).2 ∧
          ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
               OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                 (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueriesZk starkModel sysO TO
      (1 / (Fintype.card (ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
          PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ShippedOuterZk3SpongeQuery sysF BF sysV BV sysO kO PO.bounds →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
              stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            BatchLogDegLE 23 (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedOuterZkCompactShared64 stepMax chunkMax rowMax s₀ PO kO sysO H dO_H
              (outputO ds a).1 (outputO ds a).2 ∧
            ∃ (dF dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (FrontendIxVMComposedConclusion hΩ dF dA ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt ∧
                 OuterTiling2CompressWrapMirrorLenientHolds outerProg.entry LO.base
                   (outerZkCompactPreamble kO (outputO ds a).1 (outputO ds a).2)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk
                       stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + 2 * NvV + 2 * NTV + (NTF + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTF + NTV) : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := exists_frontendSetupShipped cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := exists_driverIxVMSetupShipped hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SF.hPinFacts, SV.hPinFacts,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvO hQF hQV hQO hNvF hNvV hNvO attemptF attemptB attemptA outputO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let sM := shippedOuterZk3StepMax BF BV PO.bounds
  let cM := shippedOuterZk3ChunkMax sysF BF sysV BV sysO kO PO.bounds
  let rM := shippedOuterZk3RowMax sysF sysV sysO kO
  have hF := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
    (le_shippedOuterZk3StepMax_1 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_1 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_1 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) Prod.fst _
    (queryBound_threePlainZkKeygenComp_1 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg Prod.fst (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) ((le_max_left _ _).trans hslots)
    (SF.hcpow.trans hwidth) (by rw [hshapeF.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQF hNvF attemptF
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_two s₀ sysV TV BV hshapeV hTV
    (le_shippedOuterZk3StepMax_2 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_2 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_2 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.1) _
    (queryBound_threePlainZkKeygenComp_2 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.1) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_left _ _).trans hfslots) (((le_max_left _ _).trans (le_max_right _ _)).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 hQV hNvV attemptB attemptA
  have hO := outerCompactZk_shape64_fixedKeygenFieldBase_stdQro64_shared PO s₀ hwO hrwO hmlO hckO
    hksO hrootO hTO hshapeO (le_shippedOuterZk3StepMax_3 BF BV PO.bounds)
    (le_shippedOuterZk3ChunkMax_3 sysF BF sysV BV sysO kO PO.bounds)
    (le_shippedOuterZk3RowMax_3 sysF sysV sysO kO)
    (threePlainZkKeygenComp sM cM rM sysF sysV sysO TF TV TO) (default, default, default) (fun p => p.2.2) _
    (queryBound_threePlainZkKeygenComp_3 sM cM rM sysF sysV sysO TF TV TO)
    (fun H => congrArg (fun p => p.2.2) (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H))
    ((le_max_right _ _).trans hfslots) (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO outputO
  refine (avg_measProb_le_add3_keygen (run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO)
    (ψ := fun ds H => runWithOracle H (advU ds) (permOracleV pinnedOpY) ψ0 Q)
    hF hV hO (fun H a hBad => by
    obtain ⟨hQF_acc, hDegF, hQB_acc, hDegB, hQA_acc, hDegA, hQO_acc, dF, dB, dA,
      refClaimB, refClaimT, refRoleBytes, refConstBytes, rt, falseAddr,
      hclF, hclB, hclA, hFalse, hNot⟩ := hBad
    have hrun := run_threePlainZkKeygenComp s₀ sM cM rM sysF sysV sysO TF TV TO H
    by_contra hcon; rw [not_or, not_or] at hcon; dsimp only at hcon; rw [hrun] at hcon; dsimp only at hcon
    have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hDegF, hnf⟩
    have hFBB := Classical.byContradiction fun hnb =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inl hnb⟩
    have hFBA := Classical.byContradiction fun hna =>
      hcon.2.1 ⟨hQB_acc.1, hQB_acc.2.1, hDegB, hQA_acc.1, hQA_acc.2.1, hDegA, Or.inr hna⟩
    have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc, hno⟩
    have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
      SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
      (lookupRows_lt_of_ixVm2p23_shipped hshapeF hQF_acc.2.1) hclF hFBF
    have cB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
      (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQB_acc.2.1) hclB hFBB
    have cA := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQA_acc
      (lookupRows_lt_of_ixVm2p23_shipped hshapeV hQA_acc.2.1) hclA hFBA
    have hTwo := ixvmTwoRunCheckEnvConclusion_of_conclusions.{u + 1} Ix.Kernel.VSet.{u} cB cA
    have ⟨hdec_d, hks_d⟩ := zkKeyWith_decode_toSystem_of_parts hwO hrwO hmlO hckO hksO hrootO
      (sharedFixedRootZkH sysO TO Cryptix.CertiFRI.P3.VerifyBytesZkKeyed.fixedSaltsZk sM cM rM H)
    exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cA, hTwo,
      ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwo hFalse,
      shippedOuterZkCompact_single_to_compressWrapMirrorLenient_of_qrom outerProg prepO hmO
        LO hsrcO hfindO hresO hretO hdec_d hks_d (hQO_acc.to_uncapped hdec_d) hFBO⟩)).trans_eq (by push_cast; ring)

end FrontendZkOuterQrom

end ShippedZkOuterQrom


/-! ### Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_single_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_mixedStrict_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_single_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_shippedOuterZkCompact_single_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom63_5_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_check_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMShippedOuterQrom.compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_shippedOuterZkCompact_single_binding_checkEnv_no_False_VSet_qrom64_ixvm2p23_strict_withCap

end Refine.EndToEnd.CompiledIxVMShippedOuterQrom
