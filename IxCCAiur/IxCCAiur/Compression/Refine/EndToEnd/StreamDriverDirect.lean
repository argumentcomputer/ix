import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMLeaf
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMGuarded
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverChecked

/-! # Direct VM checks for the certified stream driver

The pinned verifier and its one- and two-run theorems are independent of
the historical 19-shape aggregation wire. The fixed driver imports this
module for the common proofs.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Refine.EndToEnd.StreamDriverFixedE2E

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Security
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCC.AiurBackend.StreamBindings (checkLinked)
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open Refine.EndToEnd.CompiledIxVM128
  (verifiedFields16_of_checkLinked
   verifiedFields16_of_checkLinked_runFir
   compiled_ixvm_driver_certified_single_run_bits_124_withCap_fused_stream_fromExport_perChip
   compiled_ixvm_driver_certified_single_run_bits_124_withCap_fused_stream_fromExport_perChip_runFir
   compiled_ixvm_driver_certified_two_run_bits_123_withCap_fused_stream_fromExport_perChip
   compiled_ixvm_driver_certified_two_run_bits_123_withCap_fused_stream_fromExport_perChip_runFir)
open Refine.EndToEnd.CompiledIxVMAggrE2E
  (IxVMVSetFullLeafConclusion IxVMVSetFullTwoRunConclusion
   ixvmVSetFullLeafConclusion_of_compiledConclusion
   ixvmVSetFullTwoRunConclusion_of_conclusions)
open Refine.EndToEnd.CompiledIxVMGuarded (compiledIxVM_guarded_withCap_133)

universe u

/-! ## Section 1: Pinned `IxVM-C` Clock / Depth / Fuel Discharge via `checkLinked` -/

/-- Discharges `hClock`, `hDepthCap`, and `hHfuel` by `decide` at the shipped `IxVM-C` pin
dimensions (`rowCap = 2^39`, `1706` functions, `maxExpandDepth = 5`,
`fuelEraseMin = 4611686018427387903`, `constFold = true`, `activePtrEqSlope = 1`,
`activePtrEqSlack = 54`, `effectiveRomDepthBound = 29279994647674880`), producing both
`Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)` and
`VerifiedIxVMProgramFields16BoundedWithCap (2^39)` given the front end, link, translator and depth premises below. -/
theorem verifiedFields16_of_checkLinked_pinned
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
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : checkLinked l = true)
    {idV : String → Except String Nat}
    (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1706)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    VerifiedIxVMProgramFields16BoundedWithCap (2 ^ 39) l.prepared.environment.source l.entry pcV.cert := by
  have hClock : 63 ≤ 63 ∧ 139 ≤ 256 ∧ IxCC.AiurBackend.Lower.natLimit ≤ IxCC.AiurBackend.Lower.natLimit := by
    decide
  have hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth (2 ^ 39)
          pcV.cert.compiled.inlined.program.functions.length
          pcV.cert.compiled.inlined.maxExpandDepth) ≤ IxCC.AiurBackend.Lower.natLimit := by
    rw [hCount, hExpand]
    decide
  have hHfuel :
      checkStaticHfuelParametric true (2 ^ 39) fuelEraseMin
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        63 256
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true := by
    rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]
    decide
  obtain ⟨hentries, hprog⟩ := verifiedFields16_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩, hprog⟩

/-! ## Section 3: Direct Single-Run / Two-Run `VSet.{u}` Consistency + `no-False` & Guarded 133-Bit via `checkLinked` -/

/-- **Direct `checkLinked`-driven single-run 124-bit full `VSet.{u}` consistency & `no-False` headline:**
simultaneously delivers `IxVMCompiledConclusion VSet.{u} d`, non-empty `Model VSet.{u} env` &
`Consistent env` for self-contained `Check` / `CheckEnv` / `Binding` claims, AND pure 3-way
run-hashed B2M16 collision resistance for `False`-typed `Check` and `CheckEnv` claims
(`IxVMVSetFullLeafConclusion hΩ d`), plus `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`
and `2^60` / `2^80` fixed-budget corollaries. -/
theorem compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked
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
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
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
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMVSetFullLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hentries, _⟩ := verifiedFields16_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pc hDepthCap hHfuel
  obtain ⟨hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_ixvm_driver_certified_single_run_bits_124_withCap_fused_stream_fromExport_perChip
      Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀
  refine ⟨⟨pc.cert.toModulesArtifact l.prepared hentries⟩, hpinF, hcl, himp, verifyM, hv,
    fun A adv Q W hQ hW out => ?_⟩
  obtain ⟨h124, h60, h80⟩ := hbound A adv Q W hQ hW out
  have hmono :
      prob (fun r l =>
          AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
          ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
            ¬ IxVMVSetFullLeafConclusion hΩ d)
        (byteExperiment verifyM (keyedAdversary key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) adv)
          fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
      prob (fun r l =>
          AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
          ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
            ¬ IxVMCompiledConclusion Ix.Kernel.VSet.{u} d)
        (byteExperiment verifyM (keyedAdversary key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) adv)
          fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] :=
    prob_mono (fun _ _ ⟨hacc, d, hcl', hnot⟩ =>
      ⟨hacc, d, hcl', fun hc => hnot (ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ hc)⟩) _ _
  exact ⟨hmono.trans h124, fun hw => hmono.trans (h60 hw), fun hw => hmono.trans (h80 hw)⟩

/-- **Front-agnostic `Recheck.runFir` single-run 124-bit full `VSet.{u}` consistency & `no-False` headline.** -/
theorem compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked_runFir
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {fr : Front}
    (hFrontRun : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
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
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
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
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMVSetFullLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hentries, _⟩ := verifiedFields16_of_checkLinked_runFir
    hFrontRun hLinkDrv hStrict hBind hRunTrans hLinked hClock pc hDepthCap hHfuel
  obtain ⟨hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_ixvm_driver_certified_single_run_bits_124_withCap_fused_stream_fromExport_perChip_runFir
      Ix.Kernel.VSet.{u} hFrontRun hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀
  refine ⟨⟨pc.cert.toModulesArtifact l.prepared hentries⟩, hpinF, hcl, himp, verifyM, hv,
    fun A adv Q W hQ hW out => ?_⟩
  obtain ⟨h124, h60, h80⟩ := hbound A adv Q W hQ hW out
  have hmono :
      prob (fun r l =>
          AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
          ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
            ¬ IxVMVSetFullLeafConclusion hΩ d)
        (byteExperiment verifyM (keyedAdversary key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) adv)
          fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
      prob (fun r l =>
          AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
          ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
            ¬ IxVMCompiledConclusion Ix.Kernel.VSet.{u} d)
        (byteExperiment verifyM (keyedAdversary key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) adv)
          fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] :=
    prob_mono (fun _ _ ⟨hacc, d, hcl', hnot⟩ =>
      ⟨hacc, d, hcl', fun hc => hnot (ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ hc)⟩) _ _
  exact ⟨hmono.trans h124, fun hw => hmono.trans (h60 hw), fun hw => hmono.trans (h80 hw)⟩

/-- **Pinned `IxVM-C` dimensions single-run 124-bit full `VSet.{u}` consistency & `no-False`
headline via `Driver.frontAutoCertified` (auto-discovered hints, zero sidecar JSON).** -/
theorem compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List IxCC.Ixon.Address}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : IxCC.AiurBackend.Driver.frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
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
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : checkLinked l = true)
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
    (hRom : effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMVSetFullLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) :=
  compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked_runFir hΩ
    (bindSlope := 63) (bindSlack := 256) (maxDepth := IxCC.AiurBackend.Lower.natLimit)
    (IxCC.AiurBackend.Driver.frontAutoCertified_runFir hFrontDrv)
    hLinkDrv hStrict hBind hRunTrans hLinked (by decide)
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    (by rw [hCount, hExpand]; decide)
    (by rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]; decide)
    hbl hqn hqpow s₀

/-- **Pinned `IxVM-C` dimensions single-run 124-bit full `VSet.{u}` consistency & `no-False` headline.**
The link hypothesis `hLinkDrv` is stated for an arbitrary row profile `profileRows`, so it is the
link the shipped artifact is built from (`ixcc-aiur --profile-rows tools/ixvm-c-pgo.json`); every
other hypothesis is evaluated on the linked value `l` that this link returns. -/
theorem compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : checkLinked l = true)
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
    (hRom : effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMVSetFullLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) :=
  compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked hΩ
    (bindSlope := 63) (bindSlack := 256) (maxDepth := IxCC.AiurBackend.Lower.natLimit)
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked (by decide)
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    (by rw [hCount, hExpand]; decide)
    (by rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]; decide)
    hbl hqn hqpow s₀

/-- **Direct `checkLinked`-driven two-run 123-bit full `VSet.{u}` consistency & `no-False` headline:**
simultaneously establishes `IxVMVSetFullTwoRunConclusion hΩ dA dB` (both `Binding + Check` AND
`Binding + CheckEnv` composed models and pure 3-way run-hashed `no-False` collisions) at
`work2 / 2^123` (`≤ 1 / 2^63` at `2^60`, `≤ 1 / 2^43` at `2^80`), with `ModulesArtifact` and
zero `CertifiedBindings23Cert` / `BigBoundSoundRelative` / `hBound`. -/
theorem compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked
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
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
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
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +
            (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) []
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_ixvm_driver_certified_two_run_bits_123_withCap_fused_stream_fromExport_perChip
      Ix.Kernel.VSet.{u} hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀
  refine ⟨hMod, hpinF, hcl, himp, verifyM, hv, fun A adv Q W hQ hW outB outA => ?_⟩
  obtain ⟨h123, h60, h80⟩ := hbound A adv Q W hQ hW outB outA
  have hmono :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
          AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
          ∃ dB dA : Digest16,
            ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
            ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
            ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)
        (twoBatchExperiment verifyM key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
          adv outB outA) [] ≤
      prob (fun out l =>
          AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
          AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
          ∃ dB dA : Digest16,
            ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
            ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
            ¬ IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB)
        (twoBatchExperiment verifyM key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
          adv outB outA) [] :=
    prob_mono (fun _ _ ⟨haccB, haccA, dB, dA, hcB, hcA, hnot⟩ =>
      ⟨haccB, haccA, dB, dA, hcB, hcA, fun htwo =>
        hnot (ixvmVSetFullTwoRunConclusion_of_conclusions hΩ htwo.1 htwo.2.1)⟩) _ _
  exact ⟨hmono.trans h123, fun hw => hmono.trans (h60 hw), fun hw => hmono.trans (h80 hw)⟩

/-- **Front-agnostic `Recheck.runFir` two-run 123-bit full `VSet.{u}` consistency & `no-False` headline.** -/
theorem compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked_runFir
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {fr : Front}
    (hFrontRun : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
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
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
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
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +
            (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) []
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_ixvm_driver_certified_two_run_bits_123_withCap_fused_stream_fromExport_perChip_runFir
      Ix.Kernel.VSet.{u} hFrontRun hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀
  refine ⟨hMod, hpinF, hcl, himp, verifyM, hv, fun A adv Q W hQ hW outB outA => ?_⟩
  obtain ⟨h123, h60, h80⟩ := hbound A adv Q W hQ hW outB outA
  have hmono :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
          AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
          ∃ dB dA : Digest16,
            ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
            ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
            ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)
        (twoBatchExperiment verifyM key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
          adv outB outA) [] ≤
      prob (fun out l =>
          AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
          AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
          ∃ dB dA : Digest16,
            ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
            ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
            ¬ IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB)
        (twoBatchExperiment verifyM key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
          adv outB outA) [] :=
    prob_mono (fun _ _ ⟨haccB, haccA, dB, dA, hcB, hcA, hnot⟩ =>
      ⟨haccB, haccA, dB, dA, hcB, hcA, fun htwo =>
        hnot (ixvmVSetFullTwoRunConclusion_of_conclusions hΩ htwo.1 htwo.2.1)⟩) _ _
  exact ⟨hmono.trans h123, fun hw => hmono.trans (h60 hw), fun hw => hmono.trans (h80 hw)⟩

/-- **Pinned `IxVM-C` dimensions two-run 123-bit full `VSet.{u}` consistency & `no-False`
headline via `Driver.frontAutoCertified` (auto-discovered hints, zero sidecar JSON).** -/
theorem compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked_auto
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List IxCC.Ixon.Address}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : IxCC.AiurBackend.Driver.frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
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
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : checkLinked l = true)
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
    (hRom : effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +
            (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) []
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) :=
  compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked_runFir hΩ
    (bindSlope := 63) (bindSlack := 256) (maxDepth := IxCC.AiurBackend.Lower.natLimit)
    (IxCC.AiurBackend.Driver.frontAutoCertified_runFir hFrontDrv)
    hLinkDrv hStrict hBind hRunTrans hLinked (by decide)
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    (by rw [hCount, hExpand]; decide)
    (by rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]; decide)
    hbl hqn hqpow s₀

/-- **Pinned `IxVM-C` dimensions two-run 123-bit full `VSet.{u}` consistency & `no-False` headline.**
As in the single-run headline, `hLinkDrv` is the link at an arbitrary row profile `profileRows`,
which covers the profile-guided link the shipped artifact is built from. -/
theorem compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : checkLinked l = true)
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
    (hRom : effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          let work2 : ℝ := (((NT + (Q + (NT + N))) + (NT + N) +
            (W + (NT + N) * (prof.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap (2 ^ 39) key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) []
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) :=
  compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked hΩ
    (bindSlope := 63) (bindSlack := 256) (maxDepth := IxCC.AiurBackend.Lower.natLimit)
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked (by decide)
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    (by rw [hCount, hExpand]; decide)
    (by rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]; decide)
    hbl hqn hqpow s₀

/-- **Guarded 133-bit `VSet.{u}` consistency & `no-False` capstone via `checkLinked`:**
upgrades `CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` (which already takes
`checkLinked l = true` with zero `CertifiedBindings23Cert` / `hBound`) to concrete
`IxVMVSetFullLeafConclusion hΩ d` and `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`. -/
theorem compiledIxVM_guarded_vset_withCap_133_of_checkLinked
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
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hshape : keyIxVmC2p23ShapeOkB key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let P := { aiurProfile key with bounds := ixVmC2p23Bounds key }
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                guardedFieldAccepts key G (Wire.encodeKey (keyWith key r.1.1))
                  (out r.1.2).1 (out r.1.2).2.1 (out r.1.2).2.2) ∧
              Pinned.batchPolicyOkWithCap rowCap key (out r.1.2).2.1 (out r.1.2).2.2 = true ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMVSetFullLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hentries, _⟩ := verifiedFields16_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pc hDepthCap hHfuel
  obtain ⟨hfacts, hcl, himp, verifyM, hv, hbound⟩ :=
    compiledIxVM_guarded_withCap_133 Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hb hk hsys hdec hkey hshape hfixed hroot hpin hT hDepthCap hHfuel s₀
  refine ⟨⟨pc.cert.toModulesArtifact l.prepared hentries⟩, hfacts, hcl, himp, verifyM, hv,
    fun A adv Q hQ out => ?_⟩
  refine (prob_mono (fun _ _ ⟨hacc, hpol, d, hcl', hnot⟩ =>
    ⟨hacc, hpol, d, hcl', fun hc =>
      hnot (ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ hc)⟩) _ _).trans
    (hbound A adv Q hQ out)

/-- **Pinned `IxVM-C` dimensions guarded 133-bit `VSet.{u}` consistency & `no-False` capstone.** -/
theorem compiledIxVM_guarded_vset_pinned_133_of_checkLinked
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hLinked : checkLinked l = true)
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
    (hshape : keyIxVmC2p23ShapeOkB key = true)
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
    (hRom : effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29279994647674880)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let P := { aiurProfile key with bounds := ixVmC2p23Bounds key }
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    let c := P.bounds.shards + 11
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                guardedFieldAccepts key G (Wire.encodeKey (keyWith key r.1.1))
                  (out r.1.2).1 (out r.1.2).2.1 (out r.1.2).2.2) ∧
              Pinned.batchPolicyOkWithCap (2 ^ 39) key (out r.1.2).2.1 (out r.1.2).2.2 = true ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMVSetFullLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 133 +
              3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
                  ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
                1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
                  (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2 :=
  compiledIxVM_guarded_vset_withCap_133_of_checkLinked hΩ
    (bindSlope := 63) (bindSlack := 256) (maxDepth := IxCC.AiurBackend.Lower.natLimit)
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked (by decide)
    (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hshape hfixed hroot hpin hT
    (by rw [hCount, hExpand]; decide)
    (by rw [hFuel, hCount, hExpand, hPtrSlope, hPtrSlack, hRom, hFold]; decide)
    s₀

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields16_of_checkLinked_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedFields16_of_checkLinked_pinned

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_withCap_133_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVM_guarded_vset_withCap_133_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiledIxVM_guarded_vset_pinned_133_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiledIxVM_guarded_vset_pinned_133_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked_auto

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked_auto

end Refine.EndToEnd.StreamDriverFixedE2E
