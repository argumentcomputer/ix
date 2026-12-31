import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFixedAggrE2E
import IxCCAiur.Compression.Refine.EndToEnd.StreamDriverChecked
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMGuarded
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E
import IxCCAiur.Compression.Refine.EndToEnd.ShippedLinkGate
import Aiur.MultiStarkBridgeV7
import Ix.Cert.MultiStark.V7PureVerifier
import Ix.Cert.V7.Params

/-! # Executable `checkLinked`-driven E2E capstones (zero `CertifiedBindings23Cert` / `hBound`)

Eliminates open `CertifiedBindings23Cert`, `BigBoundSoundRelative`, and `hBound` assumptions on the
intended fused + stream-eliminated per-chip `IxVM-C` end-to-end routes by driving every capstone
from the single executable linked-program check `IxCC.AiurBackend.StreamBindings.checkLinked l = true`
(via `Refine.EndToEnd.CompiledIxVM128.verifiedFields8_of_checkLinked` and
`IxCC.AiurBackend.StreamBindings.guardedLinked_of_check`):

1. **Pinned `IxVM-C` clock/depth/fuel discharge (`verifiedFields8_of_checkLinked_pinned`):**
   discharges `hClock`, `hDepthCap`, and `hHfuel` by `decide` at the shipped `IxVM-C` dimensions
   (`1710` functions, `maxExpandDepth = 5`, `fuelEraseMin = 4611686018427387903`, `constFold = true`,
   `activePtrEqSlope = 1`, `activePtrEqSlack = 54`, `effectiveRomDepthBound = 29295387810463744`,
   `rowCap = 2^39`), yielding `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)` and
   `VerifiedIxVMProgramFields8BoundedWithCap (2^39)`.

2. **Fixed 19-shape aggregation E2E (`CompiledIxVMFixedAggrE2E`):**
   - `fixed_leaf_vset_of_checkLinked` (single reached leaf -> `IxVMVSetFullLeafConclusion hΩ d`),
   - `fixed_aggr_vset_of_treeClosed_of_checkLinked` and `_pinned_of_checkLinked`
     (19-shape `TreeClosed` -> `TreeSummaryValid` + `IxVMVSetFullLeafConclusion hΩ dd` on every leaf),
   - `fixed_aggr_vset_of_deployed_of_checkLinked`
     (composing `observations_of_deployed_fixed` + `fixed_aggr_vset_of_treeClosed_of_checkLinked`),
   - `fixed_outer_aggr_of_known_target_of_checkLinked` and `_pinned_of_checkLinked`
     (`OuterCompactStepWitnessed` -> fixed 19-shape tree -> compiled IxVM `VSet.{u}` leaves).

3. **Direct compiled-IxVM single-run & two-run `VSet.{u}` consistency/`no-False` & guarded 133-bit:**
   - `compiled_ixvm_driver_single_run_vset_full_bits_124_of_checkLinked` and `_pinned_of_checkLinked`
     (124-bit byte-ROM bound + `2^60`/`2^80` budgets for full `IxVMVSetFullLeafConclusion hΩ d`:
     `Model`/`Consistent` + `Check`/`CheckEnv` `no-False`),
   - `compiled_ixvm_driver_two_run_vset_full_bits_123_of_checkLinked` and `_pinned_of_checkLinked`
     (123-bit byte-ROM bound + `2^60`/`2^80` budgets for full `IxVMVSetFullTwoRunConclusion hΩ dA dB`:
     both `Binding + Check` and `Binding + CheckEnv` models and `no-False` collisions),
   - `compiledIxVM_guarded_vset_withCap_133_of_checkLinked` and `_pinned_133_of_checkLinked`
     (upgrading `CompiledIxVMGuarded.compiledIxVM_guarded_withCap_133` — which already uses
     `checkLinked l = true` — to concrete `IxVMVSetFullLeafConclusion hΩ d` + `ModulesArtifact`).

4. **Remaining 3-stage outer `CompiledIxVMOuterE2E` `checkLinked` gaps (with fixed-leaf-VK
   aggregator `FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`):**
   - `compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked`
     (Option C `SingleCircuit`, constructive bridge-free `StarkShrinkNarrow.recursionProgram`),
   - `compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked`
     (Option B `MixedCompact`, strict unguarded, constructive bridge-free `StarkShrinkNarrow`),
   - `compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked`
     (Route D `verifyEp1BalancedCompiled`, covering both imported-fixed and no-fixed branches).

Zero `sorry`, zero custom axioms; every public theorem is guarded by
`#guard_msgs (whitespace := lax) in #print axioms`.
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
open IxCCAiur.IxVM.Wire (DigestWords)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire
open Refine.Lenient
open Refine.Range (Collision64)
open Refine.Aggr.FixedChildBridge Refine.Aggr.FixedTraversal
open Refine.EndToEnd.CompiledIxVM128
  (verifiedFields8_of_checkLinked
   verifiedFields8_of_checkLinked_runFir
   compiled_ixvm_driver_certified_single_run_bits_124_withCap_fused_stream_fromExport_perChip
   compiled_ixvm_driver_certified_single_run_bits_124_withCap_fused_stream_fromExport_perChip_runFir
   compiled_ixvm_driver_certified_two_run_bits_123_withCap_fused_stream_fromExport_perChip
   compiled_ixvm_driver_certified_two_run_bits_123_withCap_fused_stream_fromExport_perChip_runFir)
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

universe u

/-! ## Section 1: Pinned `IxVM-C` Clock / Depth / Fuel Discharge via `checkLinked` -/

/-- Discharges `hClock`, `hDepthCap`, and `hHfuel` by `decide` at the shipped `IxVM-C` pin
dimensions (`rowCap = 2^39`, `1710` functions, `maxExpandDepth = 5`,
`fuelEraseMin = 4611686018427387903`, `constFold = true`, `activePtrEqSlope = 1`,
`activePtrEqSlack = 54`, `effectiveRomDepthBound = 29295387810463744`), producing both
`Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)` and
`VerifiedIxVMProgramFields8BoundedWithCap (2^39)` from `checkLinked l = true` alone. -/
theorem verifiedFields8_of_checkLinked_pinned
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    (hLinked : checkLinked l = true)
    {idV : String → Except String Nat}
    (pcV : CompiledCertOfPerChip l.prepared.environment.source l.entry idV)
    (hCount : pcV.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pcV.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pcV.cert.compiled.system
      pcV.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    VerifiedIxVMProgramFields8BoundedWithCap (2 ^ 39) l.prepared.environment.source l.entry pcV.cert := by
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
  obtain ⟨hentries, hprog⟩ := verifiedFields8_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩, hprog⟩

/-! ## Section 2: Fixed 19-Shape Aggregation E2E Capstones via `checkLinked` -/

/-- **`checkLinked`-driven fixed aggregation leaf soundness (`CompiledIxVMFixedAggrE2E.leaf_vset_of_fixed_leaf`):**
zero `CertifiedBindings23Cert`, zero `BigBoundSoundRelative`, zero `hBound`. -/
theorem fixed_leaf_vset_of_checkLinked
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kb : ByteArray} {kA kV : Key} {sysV : System Goldilocks Digest} {idxV rowCap : Nat}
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hdecV : decodeKey kb = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
    {leafOd : Digest32Words} {leafNode : ByteNode}
    (hgates : LeafChildGates kA kV idxV kb leafOd leafNode)
    (hfit : leafNode.2.2.size < 2 ^ 40)
    (hknow : VmChildStatementWithCap rowCap kA kV sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
      idxV leafNode) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ∃ d : Digest8, leafOd = digest32OfDigest8 d ∧ IxVMVSetFullLeafConclusion hΩ d := by
  obtain ⟨hentries, hProg⟩ := verifiedFields8_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    leaf_vset_of_fixed_leaf hΩ hProg hbV hkV hsV hdecV hfixedV hrootV hpinV hgates hfit hknow⟩

/-- **`checkLinked`-driven full 19-shape fixed aggregation E2E capstone (`fixed_aggr_vset_of_treeClosed`):**
connects the fused + stream-eliminated driver (`checkLinked l = true`), per-chip IxVM-C key pin,
and 19-shape `TreeClosed` witness directly to `TreeSummaryValid` and `IxVMVSetFullLeafConclusion hΩ dd`
on every reached leaf (including Shape-12 assembled range roots and Shape-17 dynamic links), with
zero `CertifiedBindings23Cert` / `BigBoundSoundRelative` / `hBound`. -/
theorem fixed_aggr_vset_of_treeClosed_of_checkLinked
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
           VmChildStatementWithCap rowCap kA kV sysV
             (FixedTables.fixedTrace sysV
               (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
             idxV lf.2 →
           ∃ dd : Digest8, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd)) := by
  obtain ⟨hentries, hProg⟩ := verifiedFields8_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    fixed_aggr_vset_of_treeClosed hΩ P hProg hbV hkV hsV hfixedV hrootV hpinV hclosed⟩

/-- **Pinned `IxVM-C` dimensions specialization of `fixed_aggr_vset_of_treeClosed_of_checkLinked`:**
discharges `hClock`, `hDepthCap`, and `hHfuel` internally at `rowCap = 2^39`. -/
theorem fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
      (Collision64 sum.hashed ∨
        (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
         ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
           VmChildStatementWithCap (2 ^ 39) kA kV sysV
             (FixedTables.fixedTrace sysV
               (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
             idxV lf.2 →
           ∃ dd : Digest8, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd)) := by
  obtain ⟨hMod, hProg⟩ := verifiedFields8_of_checkLinked_pinned
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked pcV
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact ⟨hMod,
    fixed_aggr_vset_of_treeClosed hΩ P hProg
      (buildFromExportPerChip_of_buildExportedOfPerChip hbV hexV)
      hkV hsV hfixedV hrootV hpinV hclosed⟩

/-- **Deployed fixed observations + `checkLinked`-driven 19-shape `VSet.{u}` capstone:**
composes `observations_of_deployed_fixed` with `fixed_aggr_vset_of_treeClosed_of_checkLinked`
so any `TreeClosed` witness on the deployed fixed selector yields either a concrete BLAKE3
collision on `sum.hashed` or full `TreeSummaryValid` + `IxVMVSetFullLeafConclusion hΩ dd`
on every reached IxVM leaf. -/
theorem fixed_aggr_vset_of_deployed_of_checkLinked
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
          (Collision64 sum.hashed ∨
            (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
             ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
               VmChildStatementWithCap rowCap kA kV sysV
                 (FixedTables.fixedTrace sysV
                   (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
                 idxV lf.2 →
               ∃ dd : Digest8, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) := by
  obtain ⟨hentries, hProg⟩ := verifiedFields8_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  obtain ⟨read, traceOf, hSome, hVer, -⟩ :=
    observations_of_deployed_fixed hvA hvV P hchkA hsA linkA log
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    read, traceOf, hSome, hVer, fun hcl =>
      fixed_aggr_vset_of_treeClosed hΩ P hProg hbV hkV hsV hfixedV hrootV hpinV hcl⟩

/-- **`checkLinked`-driven outer-compact to fixed 19-shape aggregation E2E capstone
(`fixed_outer_aggr_of_known_target`):**
zero `CertifiedBindings23Cert`, zero `BigBoundSoundRelative`, zero `hBound`. -/
theorem fixed_outer_aggr_of_known_target_of_checkLinked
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
        (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (_root_.AddressV05.blake3Pure vkA)) ++
         List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (_root_.AddressV05.blake3Pure cb)))])
    {read : StepMap s kb tbl idxA} {d : Nat} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d m od) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ((m.1 = vkA ∧ m.2.1 = cb ∧
      ∃ sum : TreeSummary s,
        (∀ cs ∈ sum.traces, ∃ m' step, read m' = some step ∧ step.cs = cs) ∧
        (Collision64 sum.hashed ∨
          (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
           ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
             VmChildStatementWithCap rowCap kA kV sysV
               (FixedTables.fixedTrace sysV
                 (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
               idxV lf.2 →
             ∃ dd : Digest8, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) ∨
     (∃ x, x ≠ vkA ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure vkA) ∨
     (∃ x, x ≠ cb ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure cb)) := by
  obtain ⟨hentries, hProg⟩ := verifiedFields8_of_checkLinked
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock pcV hDepthCap hHfuel
  exact ⟨⟨pcV.cert.toModulesArtifact l.prepared hentries⟩,
    fixed_outer_aggr_of_known_target hΩ P hProg hbV hkV hsV hfixedV hrootV hpinV
      hstep hlen hcl hclosed⟩

/-- **Pinned `IxVM-C` dimensions specialization of `fixed_outer_aggr_of_known_target_of_checkLinked`.** -/
theorem fixed_outer_aggr_of_known_target_pinned_of_checkLinked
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
        (List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (_root_.AddressV05.blake3Pure vkA)) ++
         List.ofFn (Ix.Cert.MultiStarkRefinement.packDigest8V05 (_root_.AddressV05.blake3Pure cb)))])
    {read : StepMap s kb tbl idxA} {d : Nat} {od : Digest32Words}
    (hclosed : TreeClosed (kb := kb) read vkA blob d m od) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    ((m.1 = vkA ∧ m.2.1 = cb ∧
      ∃ sum : TreeSummary s,
        (∀ cs ∈ sum.traces, ∃ m' step, read m' = some step ∧ step.cs = cs) ∧
        (Collision64 sum.hashed ∨
          (TreeSummaryValid s kb vkA kA kV idxA idxV blob sum ∧
           ∀ lf ∈ sum.leaves, lf.2.2.2.size < 2 ^ 40 →
             VmChildStatementWithCap (2 ^ 39) kA kV sysV
               (FixedTables.fixedTrace sysV
                 (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables)
               idxV lf.2 →
             ∃ dd : Digest8, lf.1 = digest32OfDigest8 dd ∧ IxVMVSetFullLeafConclusion hΩ dd))) ∨
     (∃ x, x ≠ vkA ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure vkA) ∨
     (∃ x, x ≠ cb ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure cb)) := by
  obtain ⟨hMod, hProg⟩ := verifiedFields8_of_checkLinked_pinned
    hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked pcV
    hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom
  exact ⟨hMod,
    fixed_outer_aggr_of_known_target hΩ P hProg
      (buildFromExportPerChip_of_buildExportedOfPerChip hbV hexV)
      hkV hsV hfixedV hrootV hpinV hstep hlen hcl hclosed⟩

/-! ## Section 3: Direct Single-Run / Two-Run `VSet.{u}` Consistency + `no-False` & Guarded 133-Bit via `checkLinked` -/

/-- **Direct `checkLinked`-driven single-run 124-bit full `VSet.{u}` consistency & `no-False` headline:**
simultaneously delivers `IxVMCompiledConclusion VSet.{u} d`, non-empty `Model VSet.{u} env` &
`Consistent env` for self-contained `Check` / `CheckEnv` / `Binding` claims, AND pure 3-way
run-hashed BLAKE3 collision resistance for `False`-typed `Check` and `CheckEnv` claims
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B pc.cert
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
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMVSetFullLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hentries, _⟩ := verifiedFields8_of_checkLinked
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
          ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
            ¬ IxVMVSetFullLeafConclusion hΩ d)
        (byteExperiment verifyM (keyedAdversary key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) adv)
          fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
      prob (fun r l =>
          AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
          ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B pc.cert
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
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMVSetFullLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hentries, _⟩ := verifiedFields8_of_checkLinked_runFir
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
          ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
            ¬ IxVMVSetFullLeafConclusion hΩ d)
        (byteExperiment verifyM (keyedAdversary key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) adv)
          fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
      prob (fun r l =>
          AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
          ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B pc.cert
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
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ dB dA : Digest8,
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
          ∃ dB dA : Digest8,
            ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
            ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
            ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)
        (twoBatchExperiment verifyM key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
          adv outB outA) [] ≤
      prob (fun out l =>
          AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
          AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
          ∃ dB dA : Digest8,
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B pc.cert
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
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ dB dA : Digest8,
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
          ∃ dB dA : Digest8,
            ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
            ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
            ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB)
        (twoBatchExperiment verifyM key sys
          (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
          adv outB outA) [] ≤
      prob (fun out l =>
          AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
          AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
          ∃ dB dA : Digest8,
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ dB dA : Digest8,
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ dB dA : Digest8,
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B pc.cert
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
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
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
  obtain ⟨hentries, _⟩ := verifiedFields8_of_checkLinked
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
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

/-! ## Section 4: `checkLinked`-Driven 3-Stage Outer E2E Gaps (`LeanTiling2V1` Narrow & EP1) -/

private theorem twoKeySetup_qb
    (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) :
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound
      (fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV) :=
  queryBound_pairSetup
    (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
    (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)

private theorem threeStage_triple_of_124_123
    {p workO workI : ℝ} {d : ℕ} {κ : ℕ → ℕ → ℝ} {Q_in : ℕ}
    (hwO : 0 ≤ workO) (hwI : 0 ≤ workI)
    (hp : p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :
    p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
    p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
    p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  have h12 := outer124_add_aggr123_le hwO hwI
  exact ⟨hp,
    hp.trans (add_le_add h12.1 le_rfl),
    hp.trans (add_le_add (h12.1.trans h12.2) le_rfl)⟩

/-- **Constructive bridge-free Option C (`SingleCircuit`, `LeanTiling2V1` narrow shrinker) ×
Shipped Fixed-Leaf-VK Aggregator (`aggregation-c`) × `checkLinked` Fused-Stream `IxVM-C`
3-Stage Full Single + Two-Run `VSet.{u}` E2E (122–123 bits):**
eliminates `CertifiedBindings23Cert` / `hBound` on the constructive narrow `LeanTiling2V1`
SingleCircuit outer route. -/
theorem compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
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
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
    (s₀ : Digest) :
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
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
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
  obtain ⟨vO, hvO, hOuterObs⟩ :=
    outerVerify_tiling2Single_obs_sound_bits_124 hP hpre LO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hprog hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WO hQ hWO
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let setupAV := twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK ((Digest × A) × Bool)
      (jointInnerAdv specO adv outerOut) Q_in (jointInnerAdv_queryBound specO hQ outerOut)
      rootI hCl W_in (jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI) d
  have hNS_QB := twoKeySetup_qb sysA TA sysV TV
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv setupAV adv (specO.vkBytesO ko)).bind fun ka =>
            .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / 2 ^ 124 := by
    refine le_trans (prob_mono (fun out l ⟨hAcc, hNot⟩ =>
      ⟨hAcc, fun hsrc => hNot
        (outerTiling2SingleSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO hretO hsrc)⟩) _ _)
      (hOuterObs ((Digest × Digest) × A) (jointOuterAdv setupAV adv)
        (NS + Q) (NS * 2 + WO)
        (jointOuterAdv_queryBound hNS_QB hQ)
        (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
        outerOut)
  have hUnion := (prob_threeStageJoint_union_le setupAV specO adv outerOut R.verifier rootI
    (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch · d ·)).trans
    (add_le_add hOuterProb hInnerProb)
  rw [← add_assoc] at hUnion
  exact ⟨Valid, ch, hV, hG, hVm,
    threeStage_triple_of_124_123 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hUnion⟩

/-- **Constructive bridge-free Option B (`MixedCompact`, strict unguarded `outerProfileStrict false`) ×
Shipped Fixed-Leaf-VK Aggregator (`aggregation-c`) × `checkLinked` Fused-Stream `IxVM-C`
3-Stage Full Single + Two-Run `VSet.{u}` E2E (122–123 bits):**
eliminates `CertifiedBindings23Cert` / `hBound` on the constructive narrow `LeanTiling2V1`
MixedCompact strict outer route. -/
theorem compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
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
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
    (s₀ : Digest) :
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
          (fun _ cp => OuterTiling2NarrowMirrorLenientHolds LO.base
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
  obtain ⟨vO, hvO, hOuterObs⟩ :=
    outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124 hP hpre LO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hprog hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WO hQ hWO
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let setupAV := twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK ((Digest × A) × Bool)
      (jointInnerAdv specO adv outerOut) Q_in (jointInnerAdv_queryBound specO hQ outerOut)
      rootI hCl W_in (jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI) d
  have hNS_QB := twoKeySetup_qb sysA TA sysV TV
  have hOuterProb :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
        (byteExperiment specO.verifyO
          (specO.setupO.bind fun ko => (jointOuterAdv setupAV adv (specO.vkBytesO ko)).bind fun ka =>
            .pure (ko, ka))
          (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
      workO / 2 ^ 124 := by
    refine le_trans (prob_mono (fun out l ⟨hAcc, hNot⟩ =>
      ⟨hAcc, fun hsrc => hNot
        (outerTiling2MixedSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO hretO hsrc)⟩) _ _)
      (hOuterObs ((Digest × Digest) × A) (jointOuterAdv setupAV adv)
        (NS + Q) (NS * 2 + WO)
        (jointOuterAdv_queryBound hNS_QB hQ)
        (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
        outerOut)
  have hUnion := (prob_threeStageJoint_union_le setupAV specO adv outerOut R.verifier rootI
    (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch · d ·)).trans
    (add_le_add hOuterProb hInnerProb)
  rw [← add_assoc] at hUnion
  exact ⟨Valid, ch, hV, hG, hVm,
    threeStage_triple_of_124_123 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hUnion⟩

/-- **Route D Compiled EP1 `"balanced"` (`verifyEp1BalancedCompiled`) × Shipped Fixed-Leaf-VK
Aggregator (`aggregation-c`) × `checkLinked` Fused-Stream `IxVM-C` 3-Stage Full Single + Two-Run
`VSet.{u}` E2E (122–123 bits):**
eliminates `CertifiedBindings23Cert` / `hBound` on the Route D EP1 outer composition across both
imported-fixed and no-fixed outer key branches. -/
theorem compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : checkLinked l = true)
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
    (hrootV : rootChecksFields8B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) idxV = true)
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
    (bs : ByteArray) (hbs : verifyEp1BalancedCompiled bs = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ∃ vkBytes claimsBytes compactBytes,
      decodeEp1Frame bs = some (vkBytes, claimsBytes, compactBytes) ∧
      outerAccepts false "balanced" vkBytes claimsBytes compactBytes = true ∧
      ∀ fixed : ByteArray, outerKeyCheck false "balanced" vkBytes fixed = true →
        ∃ P, outerProfile false "balanced" = some P ∧
          P.verifyCompactSingleBytes vkBytes claimsBytes compactBytes = true ∧
          ((∃ T k sys, fixedTraceOfBytes fixed = some T ∧ decodeKey vkBytes = some k ∧
              k.toSystem = some sys ∧ OuterSoundImportedBits124 P vkBytes k sys T ∧
              ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
                    OracleComp ByteAns Bool)
                (hvO : ComputesByteVerifier (fixedSingleCheckOf P k sys T)
                  (fixedRootQueries GoldilocksExt3.starkModel sys T +
                    ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) vO)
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
                  let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV
                    Pinned.proofMessagesBytes hvA hvV children calls
                  let specO := outerTransparentImportedSpec P k sys T hvO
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
                    let NTO := fixedRootQueries GoldilocksExt3.starkModel sys T
                    let NO := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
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
                      p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in) ∨
           (∃ k sys, decodeKey vkBytes = some k ∧ k.toSystem = some sys ∧
              OuterSoundNoFixedBits124 P vkBytes k sys ∧
              ∃ (vO : Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
                    OracleComp ByteAns Bool)
                (hvO : ComputesByteVerifier (fun G a => P.singleCheckOf G k sys a.claims a.proof)
                  (ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards) vO)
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
                  let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV
                    Pinned.proofMessagesBytes hvA hvV children calls
                  let specO := outerTransparentNoFixedSpec P k sys hvO
                  ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
                  ChildKnowledgeAfter
                    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
                    Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
                    (Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
                  ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
                    (∀ p, (adv p).QueryBound Q) →
                    (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
                    ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
                      (rootI : (Digest × Digest) × ((Unit × A) × Bool) → ByteNode),
                    Class ((Unit × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
                    ∀ WI : Bool → ℕ,
                    (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
                    ∀ d : ℕ,
                    let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
                      fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
                    let NO := ByteQueries.byteBatchQueries sys.fri.numQueries P.bounds.shards
                    let Q_in := Q + NO
                    let W_in : Bool → ℕ := fun b =>
                      WI b + NO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
                    let workO : ℝ := (((NS + Q) + NO + (NS * 2 + WO) : ℕ) : ℝ)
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
                      p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in)) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_full_VSet_bits_123_withCap_fused_stream_fromExport_perChip
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hClock
      hprog hbV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  obtain ⟨vkBytes, claimsBytes, compactBytes, hdec, hacc, hrest⟩ :=
    verifyEp1BalancedCompiled_sound_bits_124_ep1 bs hbs
  refine ⟨hMod, hAstA, hAstRec, hpinF, vkBytes, claimsBytes, compactBytes, hdec, hacc, fun fixed hk => ?_⟩
  obtain ⟨P, hP, hv, hbranch⟩ := hrest fixed hk
  refine ⟨P, hP, hv, ?_⟩
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let setupAV := twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV
  have hNS_QB := twoKeySetup_qb sysA TA sysV TV
  rcases hbranch with ⟨T, k, sys, hT, hd, hks, hs124⟩ | ⟨k, sys, hd, hks, hs124⟩
  · refine Or.inl ⟨T, k, sys, hT, hd, hks, hs124, ?_⟩
    obtain ⟨_, _, _, _, vO, hvO, hO124⟩ := hs124
    refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
    intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WO hQ hWO
      outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
    obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
      hpcd preparedA argsOf execChildren children calls Class κ hK ((Digest × A) × Bool)
        (jointInnerAdv specO adv outerOut) Q_in (jointInnerAdv_queryBound specO hQ outerOut)
        rootI hCl W_in (jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI) d
    have hOuterProb := hO124 ((Digest × Digest) × A) (jointOuterAdv setupAV adv)
      (NS + Q) (NS * 2 + WO)
      (jointOuterAdv_queryBound hNS_QB hQ)
      (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
      outerOut
    have hUnion := (prob_threeStageJoint_union_le setupAV specO adv outerOut R.verifier rootI
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch · d ·)).trans
      (add_le_add hOuterProb hInnerProb)
    rw [← add_assoc] at hUnion
    exact ⟨Valid, ch, hV, hG, hVm,
      threeStage_triple_of_124_123 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hUnion⟩
  · refine Or.inr ⟨k, sys, hd, hks, hs124, ?_⟩
    obtain ⟨_, vO, hvO, hOuterBound⟩ := hs124
    refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
    intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WO hQ hWO
      outerOut rootI hCl WI hWI d NS NO Q_in W_in workO workI
    have hInnerLB :
        LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
          ((Unit × A) × Bool) (jointInnerAdv specO adv outerOut) rootI := by
      have hRaw := jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
      have hEq :
          (fun b =>
            specO.queryBoundSetupO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
            WI b +
            specO.queryBoundVerifyO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) =
          W_in := by
        funext b
        simp [specO, outerTransparentNoFixedSpec, W_in, NO]
      rwa [hEq] at hRaw
    have hInnerQB : ∀ kv, (jointInnerAdv specO adv outerOut kv).QueryBound Q_in := fun kv => by
      simpa [specO, outerTransparentNoFixedSpec, Q_in, NO] using
        jointInnerAdv_queryBound specO hQ outerOut kv
    obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
      hpcd preparedA argsOf execChildren children calls Class κ hK ((Unit × A) × Bool)
        (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
    have hOuterProb :
        prob (fun out l =>
            specO.OuterAccepts out.1.1 (outerOut out.1.2) l ∧
            ¬ specO.OuterStmt out.1.1 (outerOut out.1.2))
          (byteExperiment specO.verifyO
            (specO.setupO.bind fun ko => (jointOuterAdv setupAV adv (specO.vkBytesO ko)).bind fun ka =>
              .pure (ko, ka))
            (fun p => specO.attemptO p.1 (outerOut p.2))) [] ≤
        workO / 2 ^ 124 := by
      dsimp only [specO, outerTransparentNoFixedSpec]
      rw [prob_outerNoFixed_setup_eq vO (jointOuterAdv setupAV adv) (encodeKey k)
        (fun a => compactSingleOf k.compactShape (outerOut a).1 (outerOut a).2)
        (fun p l =>
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            P.verifyCompactSingleBytesOf G (encodeKey k) (outerOut p.2).1
              (outerOut p.2).2 = true) ∧
          ¬ OneShardStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys
            (VerifyBytesPinnedNoFixed.emptyTrace sys) Goldilocks.toZMod P.bounds
            (compactSingleOf k.compactShape (outerOut p.2).1 (outerOut p.2).2).preamble)]
      exact hOuterBound ((Digest × Digest) × A) (jointOuterAdv setupAV adv)
        (NS + Q) (NS * 2 + WO)
        (jointOuterAdv_queryBound hNS_QB hQ)
        (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
        outerOut
    have hUnion := (prob_threeStageJoint_union_le setupAV specO adv outerOut R.verifier rootI
      (CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch · d ·)).trans
      (add_le_add hOuterProb hInnerProb)
    rw [← add_assoc] at hUnion
    exact ⟨Valid, ch, hV, hG, hVm,
      threeStage_triple_of_124_123 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hUnion⟩

/-! ## Section 4b: IX-19 Content-Fidelity & Live Ix 0.6 Pure `v7` + 29-Binding `B2M16` + 40-Chip Vectorized E2E -/

/-- **IX-19 Content-Fidelity Upgrade of `compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked_auto`:**
upgrades `IxVMVSetFullLeafConclusion hΩ d` to `IxVMVSetFullFidelityLeafConclusion hΩ d`
(`OwnedPublicFidelity` + all-declaration `no-False` across mutual defs & uniform inductive blocks). -/
theorem compiled_ixvm_driver_single_run_vset_full_fidelity_bits_124_pinned_of_checkLinked_auto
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
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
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
    (hroot : rootChecksFields8B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hCount : pc.cert.compiled.inlined.program.functions.length = 1710)
    (hExpand : pc.cert.compiled.inlined.maxExpandDepth = 5)
    (hFuel : fuelEraseMin = 4611686018427387903)
    (hFold : constFold = true)
    (hPtrSlope : activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 1)
    (hPtrSlack : activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan = 54)
    (hRom : effectiveRomDepthBound pc.cert.compiled.system
      pc.cert.specialized.program.enums 1 (2 ^ 39) = 29295387810463744)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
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
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ Refine.EndToEnd.CompiledIxVMAggrE2E.IxVMVSetFullFidelityLeafConclusion hΩ d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  obtain ⟨hMod, hPin, hCl, hImp, verifyM, hv, hBound⟩ :=
    compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked_auto hΩ
      hFrontDrv hLinkDrv hStrict hBind hRunTrans hLinked hb hex hk hsys hdec hkey hbase hplain
      hfixed hroot hpin hT hCount hExpand hFuel hFold hPtrSlope hPtrSlack hRom hbl hqn hqpow s₀
  let T := FixedTables.fixedTrace sys
    (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
  refine ⟨hMod, hPin, hCl, hImp, verifyM, hv, fun A adv Q W hQ hW out => ?_⟩
  obtain ⟨h124, h60, h80⟩ := hBound A adv Q W hQ hW out
  have hmono :
      prob (fun r l =>
          AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
          ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
            ¬ Refine.EndToEnd.CompiledIxVMAggrE2E.IxVMVSetFullFidelityLeafConclusion hΩ d)
        (byteExperiment verifyM (keyedAdversary key sys T adv)
          fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
      prob (fun r l =>
          AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
          ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
            ¬ IxVMVSetFullLeafConclusion hΩ d)
        (byteExperiment verifyM (keyedAdversary key sys T adv)
          fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] :=
    prob_mono (fun _ _ ⟨hacc, d, hcl, hnot⟩ =>
      ⟨hacc, d, hcl, fun hFull =>
        hnot (Refine.EndToEnd.CompiledIxVMAggrE2E.ixvmVSetFullFidelityLeafConclusion_of_compiledConclusion
          hΩ hFull.1.1)⟩) _ _
  exact ⟨hmono.trans h124, fun hw => hmono.trans (h60 hw), fun hw => hmono.trans (h80 hw)⟩

/-- **Live Ix 0.6 Pure Protocol `v7` + 29-Binding `B2M16` + 40-Chip Horizontally Vectorized
`IxVM-C` IX-19 Content-Fidelity Capstone (`compiled_ixvm_v7_vectorized_b2m16_29_fidelity_VSet`):**
connects the executed Pure Protocol `v7` dual-digest key gate
(`ShippedLinkGate.checkV7KeyPin vkV7Bytes keysText "ixvm-c" = true`, discharging `decodeV7Key`,
`CDHZ25` FRI bounds `lb=3, mla=4, lfp=8, 187 ≤ k.sys.fri.numQueries, qpow=28, cpow=0`,
`pinningOkV7`, `admissibleHeightOkV7`, `maxLogDegree = 25`, `!hasForbiddenMemseg`, and BOTH
64-byte `B2M16` digests `ixvm-c` = `b2m16Pure vkV7Bytes` and `ixvm-c-vk64` =
`k.vkDigest64.toBytes`), the executed 29-binding `B2M16` link gate
(`StreamBindings.checkLinkedB2M16_29`, including `b2m16.compress64` & `ixvm.bytes.pack16_mod`,
zero `blake3.*`, and all `BytesPrim`/`KernelPrim`/`CodecPrim`/`IxVMIO` world checks), and
40-chip horizontal vectorization (`CompiledVectorizedCertOf`, `Aiur.MultiStarkBridgeV7`, with
FRI queries bound directly to `v7KeyNumQueries vkV7Bytes = k.sys.fri.numQueries`) directly into
`IxVMVSetFullFidelityLeafConclusion hΩ d8` (IX-19 `OwnedPublicFidelity` + concrete `VSet.{u}`
`Model` + all-declaration `no-False`).

Note on `hLinked29` vs `hProg`: `hLinked29` discharges all 29-binding `B2M16` structural and
library-world invariants via `StreamBindings.checkLinkedB2M16_29_sound`; the semantic program
bridge `hProg : VerifiedIxVMProgramFields8BoundedWithCap rowCap ...` is supplied as a separate
hypothesis (not derived from `hLinked29`). -/
theorem compiled_ixvm_v7_vectorized_b2m16_29_fidelity_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {fr : Front} {l : TypedLinked}
    (hLinked29 : IxCC.AiurBackend.StreamBindings.checkLinkedB2M16_29 fr.levels.src l = true)
    {id : String → Except String Nat}
    {vcert : CompiledVectorizedCertOf l.prepared.environment.source l.entry id}
    (hv40 : vcert.entries.length = 40)
    (hCount : vcert.base.compiled.inlined.program.functions.length = 1710)
    (hExpand : vcert.base.compiled.inlined.maxExpandDepth = 5)
    {vkV7Bytes : ByteArray} {keysText : String}
    (hV7KeyPin : IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin vkV7Bytes keysText "ixvm-c" = true)
    {rowCap : Nat} (hrowCap : rowCap ≤ 2 ^ 39)
    (hProg : VerifiedIxVMProgramFields8BoundedWithCap rowCap
      l.prepared.environment.source l.entry vcert.base)
    {d8 : Digest8}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Aiur.Circuit.Erasure.Signed vcert.base.compiled.system ⟨l.entry, wires, output⟩)
    {root : Aiur.Circuit.Message Fp}
    (rooted : Aiur.Optimized.Depth.erase vcert.base.cfg root =
      Aiur.Circuit.Erasure.message vcert.base.compiled.system ⟨l.entry, wires, output⟩)
    (outside : root.channel ∉ vcert.base.cfg.names)
    (arguments : Aiur.DecodesValues vcert.base.specialized.program.enums wires
      (Aiur.entryValues ((List.ofFn d8).map .field)))
    (decoded : output.decode vcert.base.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames vcert.vplan.base).Nodup)
    (fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta)
    (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (romLayout : Aiur.MultiStarkSpec.RomLayout)
    (isZk : Bool)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (Aiur.MultiStarkBridge.CircuitTrace Fp))
    (hsat : Aiur.MultiStarkBridgeV7.LoweredVectorizedSystemSatisfiedWithPolicy callableId vcert.vplan
      fixedMaps romWidths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout
      isZk (IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes) .friAware root
      (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : Aiur.MultiStarkBridge.totalWeightedRows callableId vcert.vplan traces ≤ rowCap)
    (hromLen : (Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)).entries.length ≤ rowCap)
    (hbudget : Aiur.MultiStarkBridge.systemLookupBudget
      (Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy callableId vcert.vplan fixedMaps
        romWidths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout isZk
        (IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes) .friAware)
      traces < Aiur.Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
      (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus)
      romWidths (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces))
    (hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips vcert.vplan.base,
      ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system)
      (Aiur.Tiling.Grouped.allChips vcert.vplan.base) callableId root Aiur.Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    l.boundFunIds.length = 29 ∧
    l.byteListElimFired = true ∧
    IxCC.AiurBackend.BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions = true ∧
    (∀ sym ∈ IxCC.AiurBackend.StreamBindings.shipped29B2M16Symbols,
      ∃ g ∈ l.boundFunIds, IxCC.AiurBackend.StreamBindings.boundFunIntrinsic? fr.levels.src l g = some sym) ∧
    (∃ g ∈ l.boundFunIds, IxCC.AiurBackend.StreamBindings.boundFunIntrinsic? fr.levels.src l g = some "b2m16.compress64") ∧
    (∃ g ∈ l.boundFunIds, IxCC.AiurBackend.StreamBindings.boundFunIntrinsic? fr.levels.src l g = some "ixvm.bytes.pack16_mod") ∧
    IxCC.AiurBackend.BytesPrimSpec.checkBytesPrimWorld l.prepared.environment.source = true ∧
    IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld l.prepared.environment.source = true ∧
    IxCC.AiurBackend.CodecPrimSpec.checkCodecPrimWorld l.prepared.environment.source = true ∧
    IxCC.AiurBackend.WitnessIO.checkIxvmIOFunctions l.prepared.environment.source = true ∧
    IxCC.AiurBackend.InlineFuseDriverBridge.checkLibNoProgCallsExcept [l.entry] l.prepared.environment.source = true ∧
    vcert.entries.length = 40 ∧
    vcert.base.compiled.inlined.program.functions.length = 1710 ∧
    vcert.base.compiled.inlined.maxExpandDepth = 5 ∧
    (∃ k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key,
      Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes = some k ∧
      IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes = k.sys.fri.numQueries ∧
      IxCC.AiurBackend.ShippedLinkGate.checkV7FriParams k.sys.fri = true ∧
      Ix.Cert.V7.meetsCdhz25Floor (IxCC.AiurBackend.ShippedLinkGate.friToV7Params k.sys.fri) = true ∧
      MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      k.sys.fri.logBlowup = 3 ∧
      k.sys.fri.maxLogArity = 4 ∧
      k.sys.fri.logFinalPolyLen = 8 ∧
      187 ≤ k.sys.fri.numQueries ∧
      k.sys.fri.queryPowBits = 28 ∧
      k.sys.fri.commitPowBits = 0 ∧
      k.sys.maxLogDegree = 25 ∧
      MultiStark.V7.PureVerifierV7.pinningOkV7 false k.sys = true ∧
      MultiStark.V7.PureVerifierV7.admissibleHeightOkV7 false 0 k.sys = true ∧
      Ix.Cert.MultiStark.V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      IxCC.AiurBackend.ShippedLinkGate.digest64Of?
        (IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 keysText "ixvm-c") =
        some (_root_.Address.b2m16Pure vkV7Bytes).hash ∧
      IxCC.AiurBackend.ShippedLinkGate.digest64Of?
        (IxCC.AiurBackend.ShippedLinkGate.keysVkB2m16 keysText "ixvm-c-vk64") =
        some k.vkDigest64.toBytes) ∧
    (Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)).Valid ∧
    Refine.EndToEnd.CompiledIxVMAggrE2E.IxVMVSetFullFidelityLeafConclusion hΩ d8 := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hB29, hBle, hBpLib, hCov29, hB2M, hPack, hBP, hKP, hCP, hIO, hLib⟩ :=
    IxCC.AiurBackend.StreamBindings.checkLinkedB2M16_29_sound hLinked29
  unfold IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin at hV7KeyPin
  cases hdk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes with
  | none => rw [hdk] at hV7KeyPin; exact nomatch hV7KeyPin
  | some k =>
    rw [hdk] at hV7KeyPin
    obtain ⟨hFri, hCdhz, hCdhzFri, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
      hPinV7, hAdmH, hNoMemseg, _hMaxDegEq, hMaxDeg25, hFullDig, hVk64Dig⟩ :=
      IxCC.AiurBackend.ShippedLinkGate.checkV7KeyDecodedPin_sound hV7KeyPin
    have hNumQ : IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries vkV7Bytes =
        k.sys.fri.numQueries := by
      simp [IxCC.AiurBackend.ShippedLinkGate.v7KeyNumQueries, hdk]
    rw [hNumQ] at hsat hbudget
    set rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)
    have hromValid : rom.Valid :=
      Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy_extractWidthROM_valid_segmented_zmod
        Aiur.MultiStarkBridge.goldilocks_sixteen_lt_modulus callableId idOk vcert.vplan vcert.valid
        vcert.base.wellFormedActivation names fixedMaps romWidths hndRom hromWidths
        3 Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout isZk k.sys.fri.numQueries .friAware
        root ivlsOf hdisj traces hsat hromCnt
    have hctx : (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext
        (Aiur.Circuit.Erasure.rawROM rom) root = .ok () := by
      obtain ⟨hformed, hpub, _, hwf⟩ := Aiur.Circuit.System.checkContext_iff.mp hctxEmpty
      exact Aiur.Circuit.System.checkContext_iff.mpr
        ⟨hformed, hpub, Aiur.Circuit.Erasure.rawROM_valid hromValid, hwf⟩
    obtain ⟨vrows, hwtLe, hchecked⟩ :=
      Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo
        callableId idOk vcert.vplan vcert.valid vcert.base.wellFormedActivation names fixedMaps romWidths
        3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout isZk k.sys.fri.numQueries .friAware
        root (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) traces hsat
        Aiur.MultiStarkBridge.goldilocks_smallCast_modulus
        Aiur.MultiStarkBridge.goldilocks_sixteen_lt_modulus hbudget hromWidths hmemWidth hshaped hctx
    obtain ⟨rows, value, heap, hrowsLen, _, hevalB, hrep, hcells, hromDecValid⟩ :=
      evalFnBoundedCells_of_vectorizedCheckMemo vcert hromValid signed rooted outside
        (hwtLe.trans hrowsBound) hrowCap hchecked arguments decoded
    cases hrep
    rename_i hnil
    cases hnil
    obtain ⟨p, hOkP, hv⟩ := hProg d8 rom rows heap hromValid hromLen hrowsLen hcells hromDecValid hevalB
    have hConc : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d8 :=
      ixvmCompiledConclusion_of_verify_eq_one Ix.Kernel.VSet.{u} hOkP hv
    exact ⟨hB29, hBle, hBpLib, hCov29, hB2M, hPack, hBP, hKP, hCP, hIO, hLib,
      hv40, hCount, hExpand,
      ⟨k, rfl, hNumQ, hFri, hCdhz, hCdhzFri, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
        hMaxDeg25, hPinV7, hAdmH, hNoMemseg, hFullDig, hVk64Dig⟩,
      hromValid,
      Refine.EndToEnd.CompiledIxVMAggrE2E.ixvmVSetFullFidelityLeafConclusion_of_compiledConclusion hΩ hConc⟩

/-- **Concrete Pinned `IxVM-C` Live Pure Protocol `v7` / 29-Binding `B2M16` / 40-Chip Parameter
Non-Vacuity Witness:** premise-free kernel-checked verification that the shipped `IxVM-C`
dimensions (`1710` functions, `maxExpandDepth = 5`, `fuelEraseMin = 2^62 - 1`, `ptrSlope = 1`,
`ptrSlack = 54`, `romDepth = 29295387810463744`, `u32D = 16`, `rowCap = 2^39`, 29 `B2M16`
bindings with zero `blake3.*`, 40 vectorized chips, CDHZ25 `lb=3, mla=4, lfp=8, q=187, qpow=28`)
satisfy every arithmetic, call-depth, `hFuel`, and FRI parameter guard. -/
theorem pinned_ixvm_c_v7_params_nonvacuous :
    IxCC.AiurBackend.ShippedLinkGate.v7InlinedFnCount = 1710 ∧
    IxCC.AiurBackend.ShippedLinkGate.v7MaxExpandDepth = 5 ∧
    IxCC.AiurBackend.ShippedLinkGate.v7VectorizedCount = 40 ∧
    IxCC.AiurBackend.ShippedLinkGate.v7AllowlistCount = 29 ∧
    IxCC.AiurBackend.StreamBindings.shipped29B2M16Symbols.length = 29 ∧
    (∀ s ∈ IxCC.AiurBackend.StreamBindings.shipped29B2M16Symbols,
      s.toList.take 7 ≠ "blake3.".toList) ∧
    IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap (2 ^ 39) 1710 5 true 16 = true ∧
    IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true (2 ^ 39) (2 ^ 62 - 1)
      1710 5 63 256 1 54 29295387810463744 16 true = true ∧
    IxCC.AiurBackend.ShippedLinkGate.checkV7FriParams
      { logBlowup := 3, numQueries := 187, commitPowBits := 0,
        queryPowBits := 28, maxLogArity := 4, logFinalPolyLen := 8 } = true := by
  decide

/-! ## Section 5: Mechanical `#guard_msgs` Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.pinned_ixvm_c_v7_params_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pinned_ixvm_c_v7_params_nonvacuous

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_fidelity_bits_124_pinned_of_checkLinked_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_vset_full_fidelity_bits_124_pinned_of_checkLinked_auto

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_v7_vectorized_b2m16_29_fidelity_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_v7_vectorized_b2m16_29_fidelity_VSet

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.verifiedFields8_of_checkLinked_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedFields8_of_checkLinked_pinned

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_leaf_vset_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_leaf_vset_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_treeClosed_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_aggr_vset_of_deployed_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_vset_of_deployed_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_outer_aggr_of_known_target_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_outer_aggr_of_known_target_pinned_of_checkLinked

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

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_strict_narrow_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_balanced_fixed_ixvm_aggr_full_vset_e2e_bits_123_of_checkLinked

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked_auto

/-- info: 'Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked_auto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked_auto

end AxiomFences

end Refine.EndToEnd.StreamDriverFixedE2E
