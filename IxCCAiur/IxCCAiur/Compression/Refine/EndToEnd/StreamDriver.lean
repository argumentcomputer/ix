import IxCCAiur.Compression.Refine.EndToEnd.StreamGuarded

/-! # Per-chip driver soundness with the fused stream simulation derived

These are conditional on linked implementation evidence for the artifact.
They use the clock and row cap recorded in `tools/ixvm-c.pin.json`. The depth
and fuel inequalities are proved from the linked dimensions. Translator,
export, key and trace obligations remain explicit. The scalar guard establishes
the encoder's input precondition at the FIR call sites. Existing unconditional
implementations can be supplied via `Linked.guarded`.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.CompiledDriverBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCC.Fir (Program Fun FunId)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Lower (qualified funName entryName)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedGadgets (fieldCompatible64_goldilocks)
open IxCC.AiurBackend.BigNatLower (lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof (BigLoweredWorld BigPtrEqClockBudgetRelative bigCoreProgram_checked)
open IxCC.AiurBackend.CertifiedBindings23
  (CertifiedBindings23Cert certifiedBindings23_bigBoundHookBelow
   certifiedBindings23_bigBoundHookBelow_of_subset
   certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept_of_check_subset)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverHyps CertifiedCutoverOptHyps CertifiedCutoverFusedHyps
   CertifiedCutoverFusedStreamHyps CertifiedCutoverReport
   evaluateCertifiedCutoverChecks certifiedCutoverChecks_implies_hyps
   certifiedCutoverChecks_opt_implies_hyps certifiedCutoverChecks_fused_implies_hyps
   certifiedCutoverChecks_fusedStream_implies_hyps
   bigLoweredWorld_of_checkUnfused
   checkActivePtrEqCtorBounded activePtrEqSlope activePtrEqSlack
   bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
   checkStaticHfuelParametric checkStaticHfuel55)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.ParamsEntry (ParamsDesc paramsEntryParamNames)
open IxCC.AiurBackend.Driver
open IxCC.AiurBackend.Translate
  (PureVerifyCIds checkTranslatorBinding checkTranslatorBinding_sound
   encVerifyParams cd3RootAgreement_of_certifiedCutoverHyps_translator
   cd3RootAgreement_of_certifiedCutoverOptHyps_translator)
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.CompiledVerifyBridge
  (Fields16 FrontRootAgreement CertifiedIxVMLinkedBelow effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledEndToEnd

universe w

open IxCC.AiurBackend.StreamBindings

theorem compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_implementations (V : Type w)
    [Ix.Kernel.SetTheory V]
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (impl : GuardedLinked l)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  have hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth (2 ^ 39)
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ IxCC.AiurBackend.Lower.natLimit := by
    rw [hCount, hExpand]
    decide
  have hHfuel :
      checkStaticHfuelParametric true (2 ^ 39) fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        63 256
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true := by
    rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]
    decide
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have cut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream_guarded
    hFrontDrv hLinkDrv hGate hBind hRunTrans
    (impl.sound cut (le_refl 63) (show 139 ≤ 256 by decide) (le_refl IxCC.AiurBackend.Lower.natLimit))
  exact CompiledChain.compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip V
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel)
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

theorem compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_implementations (V : Type w)
    [Ix.Kernel.SetTheory V]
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (impl : GuardedLinked l)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth (2 ^ 39)
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ IxCC.AiurBackend.Lower.natLimit := by
    rw [hCount, hExpand]
    decide
  have hHfuel :
      checkStaticHfuelParametric true (2 ^ 39) fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        63 256
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true := by
    rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]
    decide
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have cut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := cut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_stream_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream_guarded
    hFrontDrv hLinkDrv hGate hBind hRunTrans
    (impl.sound cut (le_refl 63) (show 139 ≤ 256 by decide) (le_refl IxCC.AiurBackend.Lower.natLimit))
  exact CompiledChain.compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap_fromExport_perChip V
    c.linked.prepared hentries
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel)
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

universe u

theorem compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_perChip_of_implementations
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (impl : GuardedLinked l)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  have hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth (2 ^ 39)
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ IxCC.AiurBackend.Lower.natLimit := by
    rw [hCount, hExpand]
    decide
  have hHfuel :
      checkStaticHfuelParametric true (2 ^ 39) fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        63 256
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true := by
    rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]
    decide
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have cut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream_guarded
    hFrontDrv hLinkDrv hGate hBind hRunTrans
    (impl.sound cut (le_refl 63) (show 139 ≤ 256 by decide) (le_refl IxCC.AiurBackend.Lower.natLimit))
  exact CompiledChain.compiled_ixvm_fields16_single_run_no_False_prob_withCap_fromExport_perChip hΩ
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel)
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

theorem compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (impl : GuardedLinked l)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseCheckEnvRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  have hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth (2 ^ 39)
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ IxCC.AiurBackend.Lower.natLimit := by
    rw [hCount, hExpand]
    decide
  have hHfuel :
      checkStaticHfuelParametric true (2 ^ 39) fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        63 256
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true := by
    rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]
    decide
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have cut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream_guarded
    hFrontDrv hLinkDrv hGate hBind hRunTrans
    (impl.sound cut (le_refl 63) (show 139 ≤ 256 by decide) (le_refl IxCC.AiurBackend.Lower.natLimit))
  exact CompiledChain.compiled_ixvm_fields16_single_run_checkEnv_no_False_prob_withCap_fromExport_perChip hΩ
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel)
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

theorem compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_perChip_of_implementations
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (impl : GuardedLinked l)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth (2 ^ 39)
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ IxCC.AiurBackend.Lower.natLimit := by
    rw [hCount, hExpand]
    decide
  have hHfuel :
      checkStaticHfuelParametric true (2 ^ 39) fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        63 256
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true := by
    rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]
    decide
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have cut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := cut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_stream_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream_guarded
    hFrontDrv hLinkDrv hGate hBind hRunTrans
    (impl.sound cut (le_refl 63) (show 139 ≤ 256 by decide) (le_refl IxCC.AiurBackend.Lower.natLimit))
  exact ⟨⟨pc.cert.toModulesArtifact l.prepared hentries⟩,
    CompiledChain.compiled_ixvm_fields16_two_run_binding_check_no_False_prob_withCap_fromExport_perChip hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
        (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
        hDepthCap hHfuel)
      (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_perChip_of_implementations
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (impl : GuardedLinked l)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth (2 ^ 39)
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ IxCC.AiurBackend.Lower.natLimit := by
    rw [hCount, hExpand]
    decide
  have hHfuel :
      checkStaticHfuelParametric true (2 ^ 39) fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        63 256
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true := by
    rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]
    decide
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have cut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := cut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_stream_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream_guarded
    hFrontDrv hLinkDrv hGate hBind hRunTrans
    (impl.sound cut (le_refl 63) (show 139 ≤ 256 by decide) (le_refl IxCC.AiurBackend.Lower.natLimit))
  exact ⟨⟨pc.cert.toModulesArtifact l.prepared hentries⟩,
    CompiledChain.compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fromExport_perChip hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
        (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
        hDepthCap hHfuel)
      (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

end IxCCAiur.IxVM.CompiledDriverBridge
