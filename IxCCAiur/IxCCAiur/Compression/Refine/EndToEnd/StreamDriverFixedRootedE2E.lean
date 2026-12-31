import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedLegacy
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverFixedE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E

/-! # Rooted twins of the `checkLinked`-driven fixed 19-shape aggregation capstones

`StreamDriverFixedE2E` has five capstones that conclude `∃ sum : TreeSummary s, …` in the shape of
`FixedTraversal.extract_tree`, which the empty summary satisfies with no hypothesis:
`fixed_aggr_vset_of_treeClosed_of_checkLinked`, its pinned form,
`fixed_aggr_vset_of_deployed_of_checkLinked`, `fixed_outer_aggr_of_known_target_of_checkLinked` and
its pinned form.

Each theorem here has the hypotheses of its original, word for word, and concludes in addition that
the root's trace is recorded in `sum.traces` and that, short of a BLAKE3 collision among
`sum.hashed`, the summary covers the tree under the root (`FixedTraversalRooted.TreeCovered`).
No existing declaration is changed.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Refine.EndToEnd.StreamDriverFixedRootedE2E

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.OuterCompiled
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.BatchLogDeg23
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Security
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCC.AiurBackend.StreamBindings (checkLinked)
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire
open Refine.Lenient
open Refine.Range (Collision64)
open Refine.Aggr.FixedChildBridge Refine.Aggr.FixedTraversal
open Refine.EndToEnd.CompiledIxVM128
  (verifiedFields16_of_checkLinked
   compiled_ixvm_driver_certified_single_run_bits_124_withCap_fused_stream_fromExport_perChip
   compiled_ixvm_driver_certified_two_run_bits_123_withCap_fused_stream_fromExport_perChip)
open Refine.EndToEnd.CompiledIxVMAggrE2E
  (IxVMVSetFullLeafConclusion IxVMVSetFullTwoRunConclusion
   ixvmVSetFullLeafConclusion_of_compiledConclusion
   ixvmVSetFullTwoRunConclusion_of_conclusions
   CompiledIxVMVSetFullConsumerFails VmChildStatementWithCap
   compiled_ixvm_driver_fixed_ixvm_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip)
open Refine.EndToEnd.CompiledIxVMAggrExecution (VerifiedNode)
open Refine.EndToEnd.CompiledIxVMFixedAggrE2E
  (observations_of_deployed_fixed leaf_vset_of_fixed_leaf
   fixed_aggr_vset_of_treeClosed fixed_outer_aggr_of_known_target)
open Refine.EndToEnd.CompiledIxVMGuarded (compiledIxVM_guarded_withCap_133)
open Refine.EndToEnd.CompiledIxVMOuterE2E
  (ThreeStageOuterSpec outerTransparentImportedSpec outerTransparentNoFixedSpec
   jointOuterAdv jointOuterAdv_queryBound jointOuterAdv_queryCost_v6Single
   jointInnerAdv jointInnerAdv_queryBound jointInnerAdv_loadBounded
   threeStageJointExp prob_threeStageJoint_union_le prob_outerNoFixed_setup_eq
   outer124_add_aggr123_le
   OuterTiling2NarrowMirrorLenientHolds
   outerTiling2SingleSourceObsHolds_to_narrow_lenient
   outerTiling2MixedSourceObsHolds_to_narrow_lenient)
open Refine.Aggr.FixedTraversalRooted
open Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E
  (fixed_aggr_vset_of_treeClosed_rooted fixed_outer_aggr_of_known_target_rooted)
open Refine.EndToEnd.StreamDriverFixedE2E (verifiedFields16_of_checkLinked_pinned)

universe u

/-- Rooted twin of `StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked`. -/
theorem fixed_aggr_vset_of_treeClosed_of_checkLinked_rooted
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source MultiStark.F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysV : System Goldilocks Digest}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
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
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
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
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d n od) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (∃ step, read n = some step ∧ step.cs ∈ sum.traces) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         TreeCovered (kb := kb) read vkA blob sum d n od ∧
         ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
           VmChildStatementWithCap rowCap kA kV sysV
             (FixedTables.fixedTrace sysV
               (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
             idxV lf.2 →
           ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd)) := by
  obtain ⟨hentries, hProg⟩ := verifiedFields16_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    fixed_aggr_vset_of_treeClosed_rooted hΩ P hProg hbV hkV hsV hfixedV hrootV hpinV hclosed⟩

/-- Rooted twin of `StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked`. -/
theorem fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source MultiStark.F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysV : System Goldilocks Digest}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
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
    {groupsV : List (String × List String)} {pCfg : PerChipConfig}
    {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = .ok ⟨idV, pcV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d n od) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (∃ step, read n = some step ∧ step.cs ∈ sum.traces) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         TreeCovered (kb := kb) read vkA blob sum d n od ∧
         ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
           VmChildStatementWithCap (2 ^ 39) kA kV sysV
             (FixedTables.fixedTrace sysV
               (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
             idxV lf.2 →
           ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd)) := by
  obtain ⟨hMod, hProg⟩ := verifiedFields16_of_checkLinked_pinned
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked pcV
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact ⟨hMod,
    fixed_aggr_vset_of_treeClosed_rooted hΩ P hProg
      (buildFromExportPerChip_of_buildExportedOfPerChip hbV hexV)
      hkV hsV hfixedV hrootV hpinV hclosed⟩

/-- Rooted twin of `StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked`. -/
theorem fixed_aggr_vset_of_deployed_of_checkLinked_rooted
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source MultiStark.F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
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
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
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
    (log : Log ByteAns) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ∃ (read : StepMap s kb tbl idxA) (traceOf : ByteNode → Option (List (Call MultiStark.F))),
      (∀ m, (read m).isSome = true → VerifiedNode idxA log m hvA hvV) ∧
      (∀ m, VerifiedNode idxA log m hvA hvV →
        ∃ cs, traceOf m = some cs ∧
          ((∃ step, read m = some step ∧ step.cs = cs) ∨
            retainedOkB (Refine.Aggr.FixedVerifiedNode.frequent cs) linkA.cert = false ∨
            ¬ SampleBound 64 cs)) ∧
      (∀ {d : Nat} {n : ByteNode} {od : Digest32Words},
        TreeClosed (kb := kb) read vkA blob d n od →
        ∃ sum : TreeSummary s,
          (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
          (∃ step, read n = some step ∧ step.cs ∈ sum.traces) ∧
          (Collision64 sum.hashed ∨
            (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
             TreeCovered (kb := kb) read vkA blob sum d n od ∧
             ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
               VmChildStatementWithCap rowCap kA kV sysV
                 (FixedTables.fixedTrace sysV
                   (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
                 idxV lf.2 →
               ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) := by
  obtain ⟨hentries, hProg⟩ := verifiedFields16_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  obtain ⟨read, traceOf, hSome, hVer, -⟩ :=
    observations_of_deployed_fixed hvA hvV P hchkA hsA linkA log
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    read, traceOf, hSome, hVer, fun hcl =>
      fixed_aggr_vset_of_treeClosed_rooted hΩ P hProg hbV hkV hsV hfixedV hrootV hpinV hcl⟩

/-- Rooted twin of `StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked`. -/
theorem fixed_outer_aggr_of_known_target_of_checkLinked_rooted
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source MultiStark.F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysV : System Goldilocks Digest}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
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
    {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig} {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildFromExportPerChip l.prepared.environment.source l.entry groupsV exV pCfg = .ok ⟨idV, pcV⟩)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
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
    {pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {cp : ByteArray × ByteArray} {m : ByteNode} {cb : ByteArray}
    (hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m)
    (hlen : cb.size < 2 ^ 35)
    (hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) =
      [(1 : Fp) :: (recursionEntryIndex : Fp) ::
        (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (_root_.Address.blake3Pure vkA)) ++
         List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (_root_.Address.blake3Pure cb)))])
    {read : StepMap s kb tbl idxA} {d : Nat} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d m od) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ((m.1 = vkA ∧ m.2.1 = cb ∧
      ∃ sum : TreeSummary s,
        (∀ cs ∈ sum.traces, ∃ m' step, read m' = some step ∧ step.cs = cs) ∧
        (∃ step, read m = some step ∧ step.cs ∈ sum.traces) ∧
        (Collision64 sum.hashed ∨
          (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
           TreeCovered (kb := kb) read vkA blob sum d m od ∧
           ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
             VmChildStatementWithCap rowCap kA kV sysV
               (FixedTables.fixedTrace sysV
                 (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
               idxV lf.2 →
             ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) ∨
     (∃ x, x ≠ vkA ∧ _root_.Address.blake3Pure x = _root_.Address.blake3Pure vkA) ∨
     (∃ x, x ≠ cb ∧ _root_.Address.blake3Pure x = _root_.Address.blake3Pure cb)) := by
  obtain ⟨hentries, hProg⟩ := verifiedFields16_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    fixed_outer_aggr_of_known_target_rooted hΩ P hProg hbV hkV hsV hfixedV hrootV hpinV
      hstep hlen hcl hclosed⟩

/-- Rooted twin of `StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked`. -/
theorem fixed_outer_aggr_of_known_target_pinned_of_checkLinked_rooted
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source MultiStark.F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysV : System Goldilocks Digest}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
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
    {groupsV : List (String × List String)} {pCfg : PerChipConfig}
    {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = .ok ⟨idV, pcV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744)
    {pre : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {cp : ByteArray × ByteArray} {m : ByteNode} {cb : ByteArray}
    (hstep : Refine.EndToEnd.CompiledIxVMOuterExtract.OuterCompactStepWitnessed pre cp m)
    (hlen : cb.size < 2 ^ 35)
    (hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pre cp) =
      [(1 : Fp) :: (recursionEntryIndex : Fp) ::
        (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (_root_.Address.blake3Pure vkA)) ++
         List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8 (_root_.Address.blake3Pure cb)))])
    {read : StepMap s kb tbl idxA} {d : Nat} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d m od) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ((m.1 = vkA ∧ m.2.1 = cb ∧
      ∃ sum : TreeSummary s,
        (∀ cs ∈ sum.traces, ∃ m' step, read m' = some step ∧ step.cs = cs) ∧
        (∃ step, read m = some step ∧ step.cs ∈ sum.traces) ∧
        (Collision64 sum.hashed ∨
          (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
           TreeCovered (kb := kb) read vkA blob sum d m od ∧
           ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
             VmChildStatementWithCap (2 ^ 39) kA kV sysV
               (FixedTables.fixedTrace sysV
                 (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
               idxV lf.2 →
             ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) ∨
     (∃ x, x ≠ vkA ∧ _root_.Address.blake3Pure x = _root_.Address.blake3Pure vkA) ∨
     (∃ x, x ≠ cb ∧ _root_.Address.blake3Pure x = _root_.Address.blake3Pure cb)) := by
  obtain ⟨hMod, hProg⟩ := verifiedFields16_of_checkLinked_pinned
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked pcV
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact ⟨hMod,
    fixed_outer_aggr_of_known_target_rooted hΩ P hProg
      (buildFromExportPerChip_of_buildExportedOfPerChip hbV hexV)
      hkV hsV hfixedV hrootV hpinV hstep hlen hcl hclosed⟩

/-- **IX-19 Content-Fidelity Rooted Twin of `fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted`:**
upgrades every reached leaf of the rooted 19-shape fixed aggregation summary directly into
`IxVMVSetFullFidelityLeafConclusion hΩ dd` (`OwnedPublicFidelity` + all-declaration `no-False`
across mutual defs and uniform inductive blocks). -/
theorem fixed_aggr_vset_full_fidelity_of_treeClosed_pinned_of_checkLinked_rooted
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source MultiStark.F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysV : System Goldilocks Digest}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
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
    {groupsV : List (String × List String)} {pCfg : PerChipConfig}
    {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOfPerChip l.prepared.environment.source l.entry groupsV pCfg = .ok ⟨idV, pcV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertPerChip pcV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV pkgBytesV kb srcBytesV pinnedPkgV pinnedVkV = true)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744)
    {read : StepMap s kb tbl idxA} {d : Nat} {n : ByteNode} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d n od) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ∃ sum : TreeSummary s,
      (∀ cs ∈ sum.traces, ∃ m step, read m = some step ∧ step.cs = cs) ∧
      (∃ step, read n = some step ∧ step.cs ∈ sum.traces) ∧
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         TreeCovered (kb := kb) read vkA blob sum d n od ∧
         ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
           VmChildStatementWithCap (2 ^ 39) kA kV sysV
             (FixedTables.fixedTrace sysV
               (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
             idxV lf.2 →
           ∃ dd : Digest16, lf.1 = digest32OfDigest8 dd ∧
             Refine.EndToEnd.CompiledIxVMAggrE2E.IxVMVSetFullFidelityLeafConclusion hΩ dd)) := by
  obtain ⟨hMod, sum, hTr, hRoot, hOr⟩ :=
    fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted hΩ P
      hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hbV hexV hkV hsV hfixedV hrootV hpinV
      hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom hclosed
  refine ⟨hMod, sum, hTr, hRoot, hOr.imp_right fun ⟨hVal, hCov, hLeaves⟩ => ⟨hVal, hCov, ?_⟩⟩
  intro lf hlf hsz hstmt
  obtain ⟨dd, hEq, hLeaf⟩ := hLeaves lf hlf hsz hstmt
  exact ⟨dd, hEq,
    Refine.EndToEnd.CompiledIxVMAggrE2E.ixvmVSetFullFidelityLeafConclusion_of_compiledConclusion
      hΩ hLeaf.1.1⟩

/-- info: 'Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_treeClosed_of_checkLinked_rooted

/-- info: 'Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_full_fidelity_of_treeClosed_pinned_of_checkLinked_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_full_fidelity_of_treeClosed_pinned_of_checkLinked_rooted

/-- info: 'Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted

/-- info: 'Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_deployed_of_checkLinked_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_deployed_of_checkLinked_rooted

/-- info: 'Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_outer_aggr_of_known_target_of_checkLinked_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_outer_aggr_of_known_target_of_checkLinked_rooted

/-- info: 'Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_outer_aggr_of_known_target_pinned_of_checkLinked_rooted

end Refine.EndToEnd.StreamDriverFixedRootedE2E
