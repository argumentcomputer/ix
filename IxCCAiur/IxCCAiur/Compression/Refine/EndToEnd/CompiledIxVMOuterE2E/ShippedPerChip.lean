import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E.Core

/-!
# Shipped Per-Chip Fused + Stream-Eliminated 3-Stage Outer E2E Capstones (`IX-1` + `IX-6`)
(`Refine.EndToEnd.CompiledIxVMOuterE2E.ShippedPerChip`)

Parallel sibling depending only on `Core`:
- **Section 5E (`ShippedPerChipOuterE2E`):** Lifts the shipped per-chip `IxVM-C`
  (`buildFromExportPerChip` + `formalKeyOfCertPerChip` + `checkCompiledIxVMKeyPinPerChip` +
  `rootChecksFields16B` + `CertifiedIxVMLinkedBelowStream`) × production aggregators
  (`MultiStark.aggregateProgram` & `FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) across all
  production headline shapes (`Full`, `FullFidelity`, `ShardedTopoOrdered`, `Catalog`,
  `DynamicLink`, `LinkedCheckEnv`) for transparent (`CompactPerChipOuter`), hiding/ZK
  (`ZkPerChipOuter`), and pinned-VK `--stark-zk` (`ZkPinnedVkPerChipOuter`).
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMOuterE2E

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch
   compactSingleOf decodeKey_encodeKey)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedImported (keyWith_eq_self)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement (packDigest8V05 addressV05_blake3Pure_size packDigest8V05_inj)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor claimFp batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.CompiledVerifierIngress (CheckedBatch DigestLink)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (CertifiedIxVMLinkedBelow effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (IxVMCompiledConclusion rootChecksFields16B)
open Refine.Lenient (verifyMultiStarkProofPureF verifyMultiStarkProofPureF_64)
open Refine.Outer
  (RecursionEntryMirrorLenient OuterMirrorLenientHolds outerMirrorLenientHolds_of_source
   knownClaims_of_lenient outerVerify_source_sound_closed outerVerify_zk_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed outerVerify_zk_source_sound_bits_123_closed
   verifyMultiStarkProofWithFloorF_eq_one_iff)
open Refine.EndToEnd.CompiledPcd
  (CompiledAggrEntrySound CompiledAggrStepWitness CompiledAggrWitnessedRel)
open Refine.EndToEnd.CompiledE2E128
  (aiurProfile_shards_le depth_budget_of_bits_123 compiled_aggr_pcd_depth_concrete_kappa_123)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Internal

universe u

/-! ## Section 5E: Shipped Per-Chip Fused + Stream-Eliminated 3-Stage Outer E2E Capstones (`IX-1` + `IX-6`)

Lifts the shipped per-chip `IxVM-C` (`buildFromExportPerChip` + `formalKeyOfCertPerChip` +
`checkCompiledIxVMKeyPinPerChip` + `rootChecksFields16B` + `CertifiedIxVMLinkedBelowStream`) ×
(`MultiStark.aggregateProgram` & `FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) inner PCD
capstones from `CompiledIxVMAggrE2E` (`Section 7d`) across all 5 production headline shapes
(`full_VSet`, `sharded_topoOrdered_VSet`, `catalog_VSet`, `dynamicLink`, `linkedCheckEnv`) through:
1. Transparent `OuterCompact` (`outerVerify_source_sound_closed`, 122–123 bits);
2. Hiding / ZK `OuterZkCompact` (`outerVerify_zk_source_sound_bits_123_7_closed`, 122–123 bits);
3. Pinned-VK Hiding / ZK `OuterZkCompact` (`outerAccepts true` + `outerZkKeyCheckPinnedVk` →
   `outerZkPinnedVk_facts`, 122–123 bits). -/

section ShippedPerChipOuterE2E

open Ix.Cert.Aggr
open Ix.DynamicLink
open _root_.Aggr


section CompactPerChipOuter

variable
  {profile : String} {Pf : Profile} {pre : Preset}
  (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
  {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
  (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
    (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
  (hret : retainedOkB retainedNamesRec LO.cert = true)
  (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
  (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
  (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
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
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    true false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true true profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
    none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
  (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
  {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
  {pCfg : PerChipConfig} {idV : String → Except String Nat}
  {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
  {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
  {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
  (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
  (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkV = some kV)
  (hfixedV : Pinned.noFixedOk kV = false)
  (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
  (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
  (hDepthCap :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length
      pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
  (s₀ : Digest)

include hP hpre LO hret hsysO hckO hwO hrootO hkcO
  hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
  hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Shipped Per-Chip 3-Stage Transparent `OuterCompact` → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Full Single + Two-Run `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_handwritten_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 := outerCompact_outer124Bound hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_transparent124_of_handwrittenPcd hOuter124 hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Transparent `OuterCompact` → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Full Single + Two-Run `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_fixed_ixvm_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 := outerCompact_outer124Bound hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_transparent124_of_handwrittenPcd hOuter124 hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Transparent `OuterCompact` → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Full Single + Two-Run + IX-19 Content-Fidelity `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_fixed_ixvm_aggr_full_fidelity_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMAggrE2E.CompiledIxVMVSetFullFidelityConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 := outerCompact_outer124Bound hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_full_fidelity_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_transparent124_of_handwrittenPcd hOuter124 hvA hvV hpcd⟩

/-- **Shipped Per-Chip 3-Stage Transparent `OuterCompact` → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (`CheckEnv` `TopoShardOrdered` Sharded Gluing `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 := outerCompact_outer124Bound hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ cfg view hashedBlobs refs b₀ entries Dep
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_transparent124_of_handwrittenPcd hOuter124 hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Transparent `OuterCompact` → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (`CheckEnv` `TopoShardOrdered` Sharded Gluing `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 := outerCompact_outer124Bound hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ cfg view hashedBlobs refs b₀ entries Dep
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_transparent124_of_handwrittenPcd hOuter124 hvA hvV hpcd⟩

/-- **Shipped Per-Chip 3-Stage Transparent `OuterCompact` → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Shape-16 `Catalog` (`.ixc`) + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 := outerCompact_outer124Bound hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_transparent124_of_handwrittenPcd hOuter124 hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Transparent `OuterCompact` → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Shape-16 `Catalog` (`.ixc`) + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 := outerCompact_outer124Bound hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_transparent124_of_handwrittenPcd hOuter124 hvA hvV hpcd⟩

/-- **Shipped Per-Chip 3-Stage Transparent `OuterCompact` → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Shape-17 `DynamicLink` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_handwritten_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {accepts : TraceRelation}
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 := outerCompact_outer124Bound hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (accepts := accepts) (sem := sem) (batchClaim := batchClaim)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_transparent124_of_handwrittenPcd hOuter124 hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Transparent `OuterCompact` → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Shape-17 `DynamicLink` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_fixed_ixvm_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {accepts : TraceRelation}
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 := outerCompact_outer124Bound hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (accepts := accepts) (sem := sem) (batchClaim := batchClaim)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_transparent124_of_handwrittenPcd hOuter124 hvA hvV hpcd⟩

/-- **Shipped Per-Chip 3-Stage Transparent `OuterCompact` → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Shape-18 Mode 3a Linked `CheckEnv` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_handwritten_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (LinkedCircuitEntry → Prop) → _root_.Address → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 := outerCompact_outer124Bound hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_transparent124_of_handwrittenPcd hOuter124 hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Transparent `OuterCompact` → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Shape-18 Mode 3a Linked `CheckEnv` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (LinkedCircuitEntry → Prop) → _root_.Address → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter124 := outerCompact_outer124Bound hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_transparent124_of_handwrittenPcd hOuter124 hvA hvV hpcd⟩

end CompactPerChipOuter

section ZkPerChipOuter

variable
  {profile : String} {Pf : Profile} {pre : HidingPreset}
  (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
  {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
  (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
    (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
  (hret : retainedOkB retainedNamesRec LO.cert = true)
  (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
  (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
  (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
  (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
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
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    true false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true true profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
    none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
  (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
  {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
  {pCfg : PerChipConfig} {idV : String → Except String Nat}
  {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
  {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
  {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
  (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
  (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkV = some kV)
  (hfixedV : Pinned.noFixedOk kV = false)
  (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
  (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
  (hDepthCap :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length
      pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
  (s₀ : Digest)

include hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
  hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Shipped Per-Chip 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Full Single + Two-Run `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_handwritten_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_zk1237_of_handwrittenPcd hOuter hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Full Single + Two-Run `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_fixed_ixvm_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_zk1237_of_handwrittenPcd hOuter hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Full Single + Two-Run + IX-19 Content-Fidelity `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_fixed_ixvm_aggr_full_fidelity_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  CompiledIxVMAggrE2E.CompiledIxVMVSetFullFidelityConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_full_fidelity_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_zk1237_of_handwrittenPcd hOuter hvA hvV hpcd⟩

/-- **Shipped Per-Chip 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (`CheckEnv` `TopoShardOrdered` Sharded Gluing `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ cfg view hashedBlobs refs b₀ entries Dep
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_zk1237_of_handwrittenPcd hOuter hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (`CheckEnv` `TopoShardOrdered` Sharded Gluing `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ cfg view hashedBlobs refs b₀ entries Dep
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_zk1237_of_handwrittenPcd hOuter hvA hvV hpcd⟩

/-- **Shipped Per-Chip 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Shape-16 `Catalog` (`.ixc`) + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_zk1237_of_handwrittenPcd hOuter hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Shape-16 `Catalog` (`.ixc`) + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_zk1237_of_handwrittenPcd hOuter hvA hvV hpcd⟩

/-- **Shipped Per-Chip 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Shape-17 `DynamicLink` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_handwritten_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {accepts : TraceRelation}
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (accepts := accepts) (sem := sem) (batchClaim := batchClaim)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_zk1237_of_handwrittenPcd hOuter hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Shape-17 `DynamicLink` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_fixed_ixvm_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {accepts : TraceRelation}
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (accepts := accepts) (sem := sem) (batchClaim := batchClaim)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_zk1237_of_handwrittenPcd hOuter hvA hvV hpcd⟩

/-- **Shipped Per-Chip 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Shape-18 Mode 3a Linked `CheckEnv` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_handwritten_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (LinkedCircuitEntry → Prop) → _root_.Address → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_zk1237_of_handwrittenPcd hOuter hvA hvV hpcd⟩

include hprog in
/-- **Shipped Per-Chip 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Shape-18 Mode 3a Linked `CheckEnv` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_fixed_ixvm_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (LinkedCircuitEntry → Prop) → _root_.Address → Prop} :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
          (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
          Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTO + Q + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
          let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch (rootI out.1) d l))
              (threeStageJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                specO adv outerOut R.verifier rootI) []
            p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have hOuter :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip hΩ
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked)
  exact ⟨hMod, hAstA, hAstRec, hpinF,
    threeStage_zk1237_of_handwrittenPcd hOuter hvA hvV hpcd⟩

end ZkPerChipOuter

section ZkPinnedVkPerChipOuter

variable
  {profile : String} {vkBytesO claims proof : ByteArray}
  {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
  (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
    (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
  (hret : retainedOkB retainedNamesRec LO.cert = true)
  (hacc : outerAccepts true profile vkBytesO claims proof = true)
  (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
  (hdecO : decodeZkKey vkBytesO = some keyO)
  (hsysO : keyO.toSystem = some sysO)
  (hTO : fixedTraceOkZk sysO TO = true)
  (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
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
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    true false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true true profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
    none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
  (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
  {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
  {pCfg : PerChipConfig} {idV : String → Except String Nat}
  {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
  {idxV : Nat} {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
  {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
  (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
  (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
  (hsV : kV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkV = some kV)
  (hfixedV : Pinned.noFixedOk kV = false)
  (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
  (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
  (hDepthCap :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCap
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
  (hHfuel :
    checkStaticHfuelParametric true rowCap fuelEraseMin
      pcV.cert.compiled.inlined.program.functions.length
      pcV.cert.compiled.inlined.maxExpandDepth
      bindSlope bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        rowCap)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
  (s₀ : Digest)

include LO hret hacc hkO hdecO hsysO hTO hRootO
  hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
  hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀

/-- **Shipped Per-Chip Pinned-VK 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3 with `fixed.isEmpty`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Full Single + Two-Run `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_handwritten_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀⟩

include hprog in
/-- **Shipped Per-Chip Pinned-VK 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3 with `fixed.isEmpty`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Full Single + Two-Run `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_fixed_ixvm_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀⟩

include hprog in
/-- **Shipped Per-Chip Pinned-VK 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3 with `fixed.isEmpty`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Full Single + Two-Run + IX-19 Content-Fidelity `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_full_fidelity_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    CompiledIxVMAggrE2E.CompiledIxVMVSetFullFidelityConsumerFails hΩ kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_fixed_ixvm_aggr_full_fidelity_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀⟩

/-- **Shipped Per-Chip Pinned-VK 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3 with `fixed.isEmpty`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (`CheckEnv` `TopoShardOrdered` Sharded Gluing `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ cfg view hashedBlobs refs b₀ entries Dep⟩

include hprog in
/-- **Shipped Per-Chip Pinned-VK 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3 with `fixed.isEmpty`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (`CheckEnv` `TopoShardOrdered` Sharded Gluing `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    (cfg : CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    OuterCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ cfg view hashedBlobs refs b₀ entries Dep⟩

/-- **Shipped Per-Chip Pinned-VK 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3 with `fixed.isEmpty`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Shape-16 `Catalog` (`.ixc`) + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop} :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem)⟩

include hprog in
/-- **Shipped Per-Chip Pinned-VK 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3 with `fixed.isEmpty`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Shape-16 `Catalog` (`.ixc`) + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop} :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    OuterCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem)⟩

/-- **Shipped Per-Chip Pinned-VK 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3 with `fixed.isEmpty`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Shape-17 `DynamicLink` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {accepts : TraceRelation}
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop} :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_handwritten_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (accepts := accepts) (sem := sem) (batchClaim := batchClaim)⟩

include hprog in
/-- **Shipped Per-Chip Pinned-VK 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3 with `fixed.isEmpty`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Shape-17 `DynamicLink` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {accepts : TraceRelation}
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop} :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_fixed_ixvm_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (accepts := accepts) (sem := sem) (batchClaim := batchClaim)⟩

/-- **Shipped Per-Chip Pinned-VK 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3 with `fixed.isEmpty`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Fused + Stream-Eliminated `IxVM-C` (Shape-18 Mode 3a Linked `CheckEnv` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (LinkedCircuitEntry → Prop) → _root_.Address → Prop} :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_handwritten_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked)⟩

include hprog in
/-- **Shipped Per-Chip Pinned-VK 3-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`, `IXSTARK6` v3 with `fixed.isEmpty`) → Shipped Fixed-Leaf-VK Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Fused + Stream-Eliminated `IxVM-C` (Shape-18 Mode 3a Linked `CheckEnv` + `TopoShardOrdered` `VSet.{u}`, 122–123 bits).** -/
theorem compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip
    {sem : AggrSemantics _root_.Address _root_.Address EvalAssumption _root_.Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) → (EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (LinkedCircuitEntry → Prop) → _root_.Address → Prop} :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
      IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
        (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
          (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
            ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
        (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
          let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
            (fun _ cp => OuterMirrorLenientHolds
              (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
          ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
          ChildKnowledgeAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
            Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
            (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
          ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
            (∀ p, (adv p).QueryBound Q) →
            ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
              (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
            Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
            ∀ WI : Bool → ℕ,
            (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
            ∀ d : ℕ,
            let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
            let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
            let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
            let Q_in := NTO + Q + (NTO + NO)
            let W_in : Bool → ℕ := fun b =>
              NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
              WI b +
              (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
            let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
            let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
            ∃ (Valid : Log ByteAns → ByteNode → Prop)
              (ch : Log ByteAns → ByteNode → List ByteNode),
              (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
                Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
              (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
              (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
              let p := prob (fun out l =>
                  specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                  out.2 = true ∧
                  (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                    PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch (rootI out.1) d l))
                (threeStageJointExp
                  (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                  specO adv outerOut R.verifier rootI) []
              p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
              p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    compiled_ixvm_outer_zk_fixed_ixvm_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hRootO hkcEnc
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock hprog
      hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀ (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked)⟩

end ZkPinnedVkPerChipOuter

end ShippedPerChipOuterE2E


/-! ## Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_handwritten_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_fixed_ixvm_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_handwritten_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_fixed_ixvm_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_handwritten_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_handwritten_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_fixed_ixvm_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_handwritten_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_fixed_ixvm_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_handwritten_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_handwritten_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_fixed_ixvm_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_full_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_full_fidelity_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_fixed_ixvm_aggr_full_fidelity_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_fixed_ixvm_aggr_full_fidelity_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_fixed_ixvm_aggr_full_fidelity_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_full_fidelity_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_full_fidelity_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip

end AxiomFences

end Refine.EndToEnd.CompiledIxVMOuterE2E
