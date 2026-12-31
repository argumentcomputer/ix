import IxCCAiur.IxVM.VerifySemantics
import IxCCAiur.IxVM.AxiomsTreeSemantics
import IxCCAiur.IxVM.ConsistencyCorollary
import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxVMCertChain
import IxCCAiur.BoundHookBelow
import IxCCAiur.MultiStarkForwardBridge
import IxCCAiur.Translate.PureVerifyBridge

/-! # Flagship IxVM-C Soundness & Unconditional Collision-Only `no-False` (`IxCCAiur.IxVMCert`)

Unifies the extended IxVM-C soundness capstones (`.reveal` + authenticated `eval_root`, parametric
`hfuel` / `rowCap` discharge, pure trace-plan exporter & allowlist discharge, and collision-only
`no-False` headlines):

1. **Section 1 — Extended `IxVMKernelConclusion` with `.reveal` + Authenticated `eval_root`:**
   - `ixvmKernelConclusion_reveal_semantic`: lifts any `IxVMKernelConclusion V p d` on a `.reveal`
     claim directly to `VerifySemantics.RevealSemantic (toPureVerifyParams p) d`.
   - `ixvmKernelConclusion_v10_11_evalRoot_auth`: lifts any `IxVMKernelConclusion V p d` on a
     validator `10`/`11` `Check` or `CheckEnv` claim (self-contained or compositional) to strict
     non-empty Merkle authentication of the trailing `eval_root` (`∃ evalLeaves, AuthATreeIn ... ∧ evalLeaves ≠ []`).
   - `ixvmKernelConclusion_v10_11_check_selfContained_semantic`,
     `ixvmKernelConclusion_v10_11_checkEnv_selfContained_semantic`, and `IxVMKernelConclusionExt`.

2. **Section 2 — Non-Vacuous Parametric `hfuel` Discharge:**
   - `ixvmGroupedClockBound_ptrZero_eq`: eliminates `romValDepthBound (decodedTraceROM compiled rom)`
     definitionally whenever `ptrSlope = 0`.
   - `checkStaticHfuelParametric_implies_ixvmGroupedClockBound_le` &
     `checkStaticHfuelParametric_ptrZero_implies_bounds`: from `checkStaticHfuelParametric false`
     with `rows.length ≤ rowCap ≤ 2^39` and `fuelEraseMin < (bindSlope + 1) * natLimit`, proves
     BOTH `ixvmGroupedClockBound ≤ fuelEraseMin` AND `groupedCircuitDepth + 1 ≤ natLimit` (`= 2^56`).
   - `ixvmParametricHfuelPin_blake3`, `ixvmParametricHfuelPin_headroom500` (using `CertifiedBuild.RowCapPin`),
     and `ixvm_parametric_hfuel_nonvacuous`: concrete `by decide` non-vacuity on the 3,394-function
     `IxVM.verify` manifest (`Translate.s6PureVerifyCertManifest`) at both
     `(bindSlope = 63, bindSlack = 256, rowCap = 2^30)` and
     `(bindSlope = 500, bindSlack = 4096, rowCap = 2^30)`.

3. **Section 3 — Pure Exporter & Zero-`ptrEq` / Allowlist Discharge:**
   - Local zero-`ptrEq` discharge helpers (`activePtrEqWraps_nil_of_activePtrEqSlope_eq_zero`,
     `bigPtrEqClockBudgetRelative_zero_of_activePtrEqSlope_eq_zero`, `checkNoPtrEqWraps`,
     `hbud_of_noPtrEqWrapsOk`).
   - `certifiedCutover_extract_allowlist_and_hbud` (and `certifiedCutoverStrict_extract_allowlist_and_hbud`):
     extracts `CertifiedBuild.checkTypedLinkedBindingsAllowlist` / `CertifiedBindingsAllowlistProp`,
     `BigPtrEqClockBudgetRelative`, and `CertifiedBuild.CertifiedCutoverHyps`.
   - `exportCertifiedTracePlan_discharge_five`, `compileAndExportCertifiedTracePlan_discharge_five`,
     and `exportCertifiedTraceCore_depthCertified`: discharge `physical`, `DepthCertified`,
     `dcfg.bits ≤ 24`, `groupPlan`, and `WellFormedActivation` directly from pure trace-plan export.

4. **Section 4 — Flagship Driver-Certified Parametric Collision-Only `IxVM-C` Headlines:**
   - `h10_ixvmC_sound_of_driverCertified_parametric_below` (plus `compileAndExport` and concrete-trace
     `exportCore` companions): composes `Driver.frontCertified`, `Driver.linkTypedWithEnv`,
     `evaluateCertifiedCutoverChecks.mandatoryOk = true`, `activePtrEqSlope = 0`,
     `compileAndReplayParCertified`, pure `exportCertifiedTracePlan`,
     `BigBoundSoundRelativeBelow ... natLimit`, `checkStaticHfuelParametric` (at `rowCap ≤ 2^39`,
     `ptrSlope = 0`, `ptrSlack = 0`, zero `romValDepthBound`), and `hRunTrans` →
     `ArtifactValid ∧ ∃ p, IxVMKernelConclusion V p d`.
   - `h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below` (plus
     `exportCore` companion): composes into `ConsistencyCorollary.ixvmC_conclusion_check_no_False_anyAdvice_VSet`
     on concrete `VSet.{u}` under `hΩ : VSet.OmegaUniverses.{u}` — concluding strictly the
     **3-disjunct run-hashed BLAKE3 collision ONLY**
     (`ClaimBytesCollision ∨ RoleTableBytesCollision ∨ ConstBytesCollision`,
     unconditionally for ALL `p.advice`!).
   - `h10_ixvmC_check_no_False_collisionOnly_stage2_VSet` (plus parametric depth-capped companion
     `h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet`): composes Stage-2
     Multi-STARK rational LogUp satisfaction (`MultiStarkForwardBridge.ixvmC_sound_of_stage2_segmented_goldilocks`)
     directly with `ixvmC_conclusion_check_no_False_anyAdvice_VSet` → strictly 3-disjunct BLAKE3 collision.

5. **Section 5 — Mechanical Axiom Fences:**
   - `#guard_msgs in #print axioms` on every flagship theorem verifying strictly
     `[propext, Classical.choice, Quot.sound]` (or `[propext]` for decidable witnesses).

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.IxVMCert

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open IxCC.Key (CtorKey)
open IxCC.Fir (Program FunId Fun)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Lower (entryName funName qualified natLimit)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.TypedGadgets (fieldCompatible64_goldilocks)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.BigNatLower (BigNatPlan)
open IxCC.AiurBackend.BigNatWholeProof
  (BigLoweredWorld BigPtrEqClockBudgetRelative bigCoreProgram)
open IxCC.AiurBackend.BigNatChainBridge
  (groupedCircuitDepth decodedTraceROM romValDepthBound)
open IxCC.AiurBackend.CodecBytesBoundSound
  (BigBoundHookBelow BigBoundSoundRelativeBelow bigBoundHookBelow_of_list)
open IxCC.AiurBackend.FirPassCompose (FirChain)
open IxCC.AiurBackend.WitnessIO (IxVMIOWorld)
open IxCC.AiurBackend.ParamsEntry
  (ParamsDesc ParamsReadersWorld paramsEntryParamNames paramsEntryBody)
open IxCC.AiurBackend.IxVMCertChain
  (IxVMKernelConclusion CD3RootAgreement toPureVerifyParams goldilocksDigestWords
   ixvmGroupedClockBound paramsBigRepClean compiledOfCertified compiledOfCertified_spec)
open IxCC.AiurBackend.BoundHookBelow
  (GF groupedCallDepth ixvmC_sound_below ixvmC_sound_alias_below ixvmC_sound_alias_opt_below)

universe w u

/-! ## Section 1: Extended `IxVMKernelConclusion` with `.reveal` & Authenticated `eval_root` -/

section ExtendedConclusion

/-- **`.reveal` Semantic Projection:** for any accepted `IxVMKernelConclusion V p d`
whose claim header has kind `.reveal`, derives full commitment-preimage authentication
`IxCCAiur.IxVM.VerifySemantics.RevealSemantic (toPureVerifyParams p) d`. -/
theorem ixvmKernelConclusion_reveal_semantic {V : Type w} [Ix.Kernel.SetTheory V]
    {p : ParamsEntry.VerifyParams} {d : IxCCAiur.IxVM.Wire.Addr64}
    (hConc : IxVMKernelConclusion V p d)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (toPureVerifyParams p).claim).kind = .reveal) :
    IxCCAiur.IxVM.VerifySemantics.RevealSemantic (toPureVerifyParams p) d := by
  rcases d with ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩, ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩⟩
  exact IxCCAiur.IxVM.VerifySemantics.verify_reveal_semantic hConc.2.2.2.2.1 hKind

/-- **Validator `10`/`11` `eval_root` Merkle Authentication (`S8-08` part 3):** for any accepted
`IxVMKernelConclusion V p d` on a validator `10` or `11` `Check` or `CheckEnv` claim (both
self-contained AND compositional), the trailing 32-byte `eval_root` parses cleanly at end-of-claim
and is a non-empty Merkle-authenticated tree root in `p.trees`
(`∃ evalLeaves, AuthATreeIn p' pEval.addr evalLeaves ∧ evalLeaves ≠ []`). -/
theorem ixvmKernelConclusion_v10_11_evalRoot_auth {V : Type w} [Ix.Kernel.SetTheory V]
    {p : ParamsEntry.VerifyParams} {d : IxCCAiur.IxVM.Wire.Addr64}
    (hConc : IxVMKernelConclusion V p d)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (toPureVerifyParams p).claim).kind = .check ∨
             (IxCCAiur.IxVM.Wire.parseClaimHeader (toPureVerifyParams p).claim).kind = .checkEnv)
    (hVal : (IxCCAiur.IxVM.Wire.parseClaimHeader (toPureVerifyParams p).claim).validator = 10 ∨
            (IxCCAiur.IxVM.Wire.parseClaimHeader (toPureVerifyParams p).claim).validator = 11) :
    let p' := toPureVerifyParams p
    let hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p'.claim
    let pCtx := IxCCAiur.IxVM.ClaimVerify.parseClaimContext hdr.rest
    let pBodyAddr := IxCCAiur.IxVM.Wire.parseAddr64 pCtx.rest
    let pAsm := IxCCAiur.IxVM.Wire.parseOptAddr64 pBodyAddr.rest
    let pEval := IxCCAiur.IxVM.Wire.parseAddr64 pAsm.rest
    pEval.ok = true ∧
    pEval.rest = .nil ∧
    ∃ evalLeaves, IxCCAiur.IxVM.VerifySemantics.AuthATreeIn p' pEval.addr evalLeaves ∧
      evalLeaves ≠ [] := by
  rcases d with ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩, ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩⟩
  rcases hKind with hCheck | hCheckEnv
  · exact IxCCAiur.IxVM.AxiomsTreeSemantics.verify_check_v10_11_evalRoot_auth
      hConc.2.2.2.2.1 hCheck hVal
  · exact IxCCAiur.IxVM.AxiomsTreeSemantics.verify_checkEnv_v10_11_evalRoot_auth
      hConc.2.2.2.2.1 hCheckEnv hVal

/-- Self-contained validator `10`/`11` `Check` semantic projection on `IxVMKernelConclusion`,
delivering `CheckEvalAssumedSemantic` (`deEvalAssumedClaim`, `AxiomPolicyInLoaded`,
and Merkle-authenticated non-empty trailing `eval_root`). -/
theorem ixvmKernelConclusion_v10_11_check_selfContained_semantic {V : Type w} [Ix.Kernel.SetTheory V]
    {p : ParamsEntry.VerifyParams} {d : IxCCAiur.IxVM.Wire.Addr64}
    (hConc : IxVMKernelConclusion V p d)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (toPureVerifyParams p).claim).kind = .check)
    (hVal : (IxCCAiur.IxVM.Wire.parseClaimHeader (toPureVerifyParams p).claim).validator = 10 ∨
            (IxCCAiur.IxVM.Wire.parseClaimHeader (toPureVerifyParams p).claim).validator = 11)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (toPureVerifyParams p).claim) :
    IxCCAiur.IxVM.AxiomsTreeSemantics.CheckEvalAssumedSemantic V (toPureVerifyParams p) d := by
  rcases d with ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩, ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩⟩
  exact IxCCAiur.IxVM.AxiomsTreeSemantics.verify_check_v10_11_selfContained_semantic V
    hConc.2.2.2.2.1 hKind hVal hSC

/-- Self-contained validator `10`/`11` `CheckEnv` semantic projection on `IxVMKernelConclusion`,
delivering `CheckEnvEvalAssumedSemantic` (`deEvalAssumedClaim`, `AxiomPolicyInLoaded`,
and Merkle-authenticated non-empty trailing `eval_root`). -/
theorem ixvmKernelConclusion_v10_11_checkEnv_selfContained_semantic {V : Type w} [Ix.Kernel.SetTheory V]
    {p : ParamsEntry.VerifyParams} {d : IxCCAiur.IxVM.Wire.Addr64}
    (hConc : IxVMKernelConclusion V p d)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader (toPureVerifyParams p).claim).kind = .checkEnv)
    (hVal : (IxCCAiur.IxVM.Wire.parseClaimHeader (toPureVerifyParams p).claim).validator = 10 ∨
            (IxCCAiur.IxVM.Wire.parseClaimHeader (toPureVerifyParams p).claim).validator = 11)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained (toPureVerifyParams p).claim) :
    IxCCAiur.IxVM.AxiomsTreeSemantics.CheckEnvEvalAssumedSemantic V (toPureVerifyParams p) d := by
  rcases d with ⟨⟨w0, w1, w2, w3, w4, w5, w6, w7⟩, ⟨w8, w9, w10, w11, w12, w13, w14, w15⟩⟩
  exact IxCCAiur.IxVM.AxiomsTreeSemantics.verify_checkEnv_v10_11_selfContained_semantic V
    hConc.2.2.2.2.1 hKind hVal hSC

/-- Extended `IxVMKernelConclusion` (`S8-08` parts 2 & 3) bundling the frozen
`IxVMKernelConclusion` together with `.reveal` commitment-preimage soundness and unconditional
validator `10`/`11` non-empty `eval_root` Merkle authentication across `Check` and `CheckEnv`. -/
def IxVMKernelConclusionExt (V : Type w) [Ix.Kernel.SetTheory V]
    (p : ParamsEntry.VerifyParams) (d : IxCCAiur.IxVM.Wire.Addr64) : Prop :=
  let p' := toPureVerifyParams p
  let hdr := IxCCAiur.IxVM.Wire.parseClaimHeader p'.claim
  IxVMKernelConclusion V p d ∧
  (hdr.kind = .reveal → IxCCAiur.IxVM.VerifySemantics.RevealSemantic p' d) ∧
  ((hdr.kind = .check ∨ hdr.kind = .checkEnv) →
   (hdr.validator = 10 ∨ hdr.validator = 11) →
   let pCtx := IxCCAiur.IxVM.ClaimVerify.parseClaimContext hdr.rest
   let pBodyAddr := IxCCAiur.IxVM.Wire.parseAddr64 pCtx.rest
   let pAsm := IxCCAiur.IxVM.Wire.parseOptAddr64 pBodyAddr.rest
   let pEval := IxCCAiur.IxVM.Wire.parseAddr64 pAsm.rest
   pEval.ok = true ∧
   pEval.rest = .nil ∧
   ∃ evalLeaves, IxCCAiur.IxVM.VerifySemantics.AuthATreeIn p' pEval.addr evalLeaves ∧
     evalLeaves ≠ [])

/-- Every `IxVMKernelConclusion` upgrades unconditionally to `IxVMKernelConclusionExt`. -/
theorem ixvmKernelConclusionExt_of_conclusion {V : Type w} [Ix.Kernel.SetTheory V]
    {p : ParamsEntry.VerifyParams} {d : IxCCAiur.IxVM.Wire.Addr64}
    (hConc : IxVMKernelConclusion V p d) :
    IxVMKernelConclusionExt V p d :=
  ⟨hConc,
   fun hRev => ixvmKernelConclusion_reveal_semantic hConc hRev,
   fun hKind hVal => ixvmKernelConclusion_v10_11_evalRoot_auth hConc hKind hVal⟩

end ExtendedConclusion

/-! ## Section 2: Non-Vacuous Parametric `hfuel` Discharge (`S8-04`) -/

section ParametricHfuel

/-- When `ptrSlope = 0`, `ixvmGroupedClockBound` is completely independent of `rom` and
`romValDepthBound (decodedTraceROM compiled rom)` (`S8-06`). -/
theorem ixvmGroupedClockBound_ptrZero_eq
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM GF) (numRows bindSlope bindSlack ptrSlack : Nat) :
    ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack 0 ptrSlack =
      CertifiedBuild.groupedClockBoundVal
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth numRows
        bindSlope bindSlack 0 ptrSlack 0 := by
  unfold ixvmGroupedClockBound groupedCircuitDepth CertifiedBuild.groupedClockBoundVal
  simp only [Nat.zero_mul]

/-- Convenience helper: any `fuelEraseMin ≤ 2 ^ 55` (in particular `FuelErase.minFuel55Bound`)
automatically satisfies `fuelEraseMin < (bindSlope + 1) * natLimit` (`natLimit = 2 ^ 56`) for
every `bindSlope : Nat`. -/
theorem fuelLt_mul_natLimit_of_le_two_pow_55 {fuelEraseMin bindSlope : Nat}
    (h : fuelEraseMin ≤ 2 ^ 55) :
    fuelEraseMin < (bindSlope + 1) * natLimit := by
  unfold natLimit
  have hpos : 1 ≤ bindSlope + 1 := Nat.succ_pos bindSlope
  have hmul : 1 * 2 ^ 56 ≤ (bindSlope + 1) * 2 ^ 56 := Nat.mul_le_mul_right _ hpos
  omega

/-- **Parametric `hfuel` + Depth-Cap Discharge (`S8-04`):**
from `CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin fnCount maxExpand
bindSlope bindSlack ptrSlope ptrSlack romDepth = true` with `numRows ≤ rowCap ≤ 2^39`,
`ptrSlope * romValDepthBound (decodedTraceROM compiled rom) ≤ ptrSlope * romDepth`, and
`fuelEraseMin < (bindSlope + 1) * natLimit`, proves ALL THREE of:
1. `numRows ≤ 2 ^ 39`,
2. `ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack ptrSlope ptrSlack ≤ fuelEraseMin`,
3. `groupedCircuitDepth compiled numRows + 1 ≤ natLimit` (`= 2 ^ 56`), so
   `BigBoundSoundRelativeBelow ... natLimit` (`S8-03`) applies cleanly! -/
theorem checkStaticHfuelParametric_implies_ixvmGroupedClockBound_le
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM GF)
    {rowCap fuelEraseMin numRows bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat}
    (hchk : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth = true)
    (hrows : numRows ≤ rowCap)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (hRom : ptrSlope * romValDepthBound (decodedTraceROM compiled rom) ≤ ptrSlope * romDepth)
    (hFuelCap : fuelEraseMin < (bindSlope + 1) * natLimit) :
    numRows ≤ 2 ^ 39 ∧
    ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack ptrSlope ptrSlack ≤ fuelEraseMin ∧
    groupedCircuitDepth compiled numRows + 1 ≤ natLimit := by
  have hval :
      CertifiedBuild.groupedClockBoundVal
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth numRows
        bindSlope bindSlack ptrSlope ptrSlack romDepth ≤ fuelEraseMin :=
    CertifiedBuild.checkStaticHfuelParametric_grouped_sound hchk hrows
  have hClock :
      ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack ptrSlope ptrSlack ≤
        fuelEraseMin := by
    have hle :
        ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack ptrSlope ptrSlack ≤
          CertifiedBuild.groupedClockBoundVal
            compiled.circuit.inlined.program.functions.length
            compiled.circuit.inlined.maxExpandDepth numRows
            bindSlope bindSlack ptrSlope ptrSlack romDepth := by
      unfold ixvmGroupedClockBound groupedCircuitDepth CertifiedBuild.groupedClockBoundVal
      exact Nat.add_le_add_left
        (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Nat.add_le_add_right hRom ptrSlack) (Nat.le_max_right _ _)⟩) _
    exact hle.trans hval
  have hMulLe : (bindSlope + 1) * groupedCircuitDepth compiled numRows ≤ fuelEraseMin := by
    have hle : (bindSlope + 1) * groupedCircuitDepth compiled numRows ≤
        CertifiedBuild.groupedClockBoundVal
          compiled.circuit.inlined.program.functions.length
          compiled.circuit.inlined.maxExpandDepth numRows
          bindSlope bindSlack ptrSlope ptrSlack romDepth := by
      unfold groupedCircuitDepth CertifiedBuild.groupedClockBoundVal
      omega
    exact hle.trans hval
  have hDepth : groupedCircuitDepth compiled numRows + 1 ≤ natLimit :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hMulLe hFuelCap)
  exact ⟨hrows.trans hRowCap, hClock, hDepth⟩

/-- **Parametric `hfuel` + `constFold` + Depth-Cap Discharge (Live Stage 2 Parametric `ptrSlope/ptrSlack/romDepth`):**
Supports arbitrary `ptrSlope, ptrSlack, romDepth` (both `ptrSlope = 0` AND live `ptrSlope = 1,
`ptrSlack = 54`, `romDepth = 36338859297996800`) and arbitrary `constFold : Bool` (accounting for
`ConstFoldProof.constFoldFuelSlack constFold = +1024` when `constFold = true`). -/
theorem checkStaticHfuelParametric_constFold_implies_bounds
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM GF)
    {rowCap fuelEraseMin numRows bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat}
    {constFold : Bool}
    (hchk : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth 0 constFold = true)
    (hrows : numRows ≤ rowCap)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (hRom : ptrSlope * romValDepthBound (decodedTraceROM compiled rom) ≤ ptrSlope * romDepth)
    (hFuelCap : fuelEraseMin < (bindSlope + 1) * natLimit) :
    numRows ≤ 2 ^ 39 ∧
    ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack ptrSlope ptrSlack +
      ConstFoldProof.constFoldFuelSlack constFold ≤ fuelEraseMin ∧
    groupedCircuitDepth compiled numRows + 1 ≤ natLimit := by
  have hval :
      CertifiedBuild.groupedClockBoundVal
        compiled.circuit.inlined.program.functions.length
        compiled.circuit.inlined.maxExpandDepth numRows
        bindSlope bindSlack ptrSlope ptrSlack romDepth +
        ConstFoldProof.constFoldFuelSlack constFold ≤ fuelEraseMin :=
    CertifiedBuild.checkStaticHfuelParametric_grouped_sound_constFold hchk hrows
  have hle :
      ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack ptrSlope ptrSlack ≤
        CertifiedBuild.groupedClockBoundVal
          compiled.circuit.inlined.program.functions.length
          compiled.circuit.inlined.maxExpandDepth numRows
          bindSlope bindSlack ptrSlope ptrSlack romDepth := by
    unfold ixvmGroupedClockBound groupedCircuitDepth CertifiedBuild.groupedClockBoundVal
    exact Nat.add_le_add_left
      (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (Nat.add_le_add_right hRom ptrSlack) (Nat.le_max_right _ _)⟩) _
  have hClock :
      ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack ptrSlope ptrSlack +
        ConstFoldProof.constFoldFuelSlack constFold ≤ fuelEraseMin :=
    (Nat.add_le_add_right hle _).trans hval
  have hMulLe : (bindSlope + 1) * groupedCircuitDepth compiled numRows ≤ fuelEraseMin := by
    have hleM : (bindSlope + 1) * groupedCircuitDepth compiled numRows ≤
        CertifiedBuild.groupedClockBoundVal
          compiled.circuit.inlined.program.functions.length
          compiled.circuit.inlined.maxExpandDepth numRows
          bindSlope bindSlack ptrSlope ptrSlack romDepth := by
      unfold groupedCircuitDepth CertifiedBuild.groupedClockBoundVal
      omega
    exact hleM.trans (Nat.le_trans (Nat.le_add_right _ _) hval)
  have hDepth : groupedCircuitDepth compiled numRows + 1 ≤ natLimit :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hMulLe hFuelCap)
  exact ⟨hrows.trans hRowCap, hClock, hDepth⟩

/-- **Zero-`ptrEq` Parametric `hfuel` + Depth-Cap Discharge (`S8-04` + `S8-06`):**
at `ptrSlope = 0, ptrSlack = 0, romDepth = 0`, completely eliminates `romValDepthBound` from both
the static check and the proof obligations! -/
theorem checkStaticHfuelParametric_ptrZero_implies_bounds
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM GF)
    {rowCap fuelEraseMin numRows bindSlope bindSlack : Nat}
    (hchk : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth
      bindSlope bindSlack 0 0 0 = true)
    (hrows : numRows ≤ rowCap)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (hFuelCap : fuelEraseMin < (bindSlope + 1) * natLimit) :
    numRows ≤ 2 ^ 39 ∧
    ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack 0 0 ≤ fuelEraseMin ∧
    groupedCircuitDepth compiled numRows + 1 ≤ natLimit :=
  checkStaticHfuelParametric_implies_ixvmGroupedClockBound_le compiled rom hchk hrows hRowCap
    (by simp) hFuelCap

/-- Zero-`ptrEq` parametric discharge specialized to the canonical `fuelEraseMin ≤ 2 ^ 55` floor
(discharging `hFuelCap` automatically). -/
theorem checkStaticHfuelParametric_ptrZero_fuel55_implies_bounds
    {moduleProg : Aiur.Modules.Program GF} {prepared : Aiur.Modules.Prepared moduleProg}
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (rom : Aiur.WidthROM GF)
    {rowCap fuelEraseMin numRows bindSlope bindSlack : Nat}
    (hchk : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth
      bindSlope bindSlack 0 0 0 = true)
    (hrows : numRows ≤ rowCap)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (hFuel55 : fuelEraseMin ≤ 2 ^ 55) :
    numRows ≤ 2 ^ 39 ∧
    ixvmGroupedClockBound compiled rom numRows bindSlope bindSlack 0 0 ≤ fuelEraseMin ∧
    groupedCircuitDepth compiled numRows + 1 ≤ natLimit :=
  checkStaticHfuelParametric_ptrZero_implies_bounds compiled rom hchk hrows hRowCap
    (fuelLt_mul_natLimit_of_le_two_pow_55 hFuel55)

/-- Concrete non-vacuity on the real 3,394-function `IxVM.verify` circuit (`S8-04`,
`bindSlope = 63, bindSlack = 256, rowCap = 2^30, fuelEraseMin = 2^55`, zero `ptrEq` wrappers). -/
theorem ixvm_parametric_hfuel_nonvacuous_blake3 :
    CertifiedBuild.checkStaticHfuelParametric false (2 ^ 30) (2 ^ 55) 3394 5 63 256 0 0 0 = true := by
  decide

/-- Concrete non-vacuity on the real 3,394-function `IxVM.verify` circuit (`S8-04`,
large headroom `bindSlope = 500, bindSlack = 4096, rowCap = 2^30, fuelEraseMin = 2^55`). -/
theorem ixvm_parametric_hfuel_nonvacuous_500 :
    CertifiedBuild.checkStaticHfuelParametric false (2 ^ 30) (2 ^ 55) 3394 5 500 4096 0 0 0 = true := by
  decide

/-- Live rotated v0.6 (`B2M16`) `CertifiedBuild.RowCapPin` for `IxVM::verify_claim`
(`inlinedFnCount = 2335`, `maxExpandDepth = 3`, `rowCap = 2^39`, `fuelEraseMin = 2^62 - 1`,
`inlineFuse = true`, `u32D = 16`, `bindSlope = 63`, `bindSlack = 256`, `ptrSlope = 1`,
`ptrSlack = 54`, `romDepth = 36338859297996800`, `romDepthPerRow? = some 66100`,
`constFold = true`). -/
def ixvmParametricHfuelPin_blake3 : CertifiedBuild.RowCapPin :=
  { rowCap := 2 ^ 39
    fuelEraseMin := Translate.s6PureVerifyCertManifest.fuelEraseMin
    inlinedFnCount := Translate.s6PureVerifyCertManifest.inlinedFnCount
    maxExpandDepth := Translate.s6PureVerifyCertManifest.maxExpandDepth
    inlineFuse := Translate.s6PureVerifyCertManifest.inlineFuse
    bindSlope := 63
    bindSlack := 256
    ptrSlope := 1
    ptrSlack := 54
    romDepth := 29279994647674880
    u32D := 16
    constFold := Translate.s6PureVerifyCertManifest.constFold
    romDepthPerRow? := some 53260 }

/-- Live rotated v0.6 (`B2M16`) `CertifiedBuild.RowCapPin` for `IxVM::verify_claim` with large precompile
headroom (`bindSlope = 500`, `bindSlack = 4096`, `rowCap = 2^30`, `inlineFuse = true`,
`u32D = 16`, `ptrSlope = 1`, `ptrSlack = 54`, `romDepth = 2^30 * 53260`, `constFold = true`). -/
def ixvmParametricHfuelPin_headroom500 : CertifiedBuild.RowCapPin :=
  { rowCap := 2 ^ 30
    fuelEraseMin := Translate.s6PureVerifyCertManifest.fuelEraseMin
    inlinedFnCount := Translate.s6PureVerifyCertManifest.inlinedFnCount
    maxExpandDepth := Translate.s6PureVerifyCertManifest.maxExpandDepth
    inlineFuse := Translate.s6PureVerifyCertManifest.inlineFuse
    bindSlope := 500
    bindSlack := 4096
    ptrSlope := 1
    ptrSlack := 54
    romDepth := (2 ^ 30) * 53260
    u32D := 16
    constFold := Translate.s6PureVerifyCertManifest.constFold
    romDepthPerRow? := some 53260 }

/-- Combined concrete non-vacuity certificate on live rotated `Translate.s6PureVerifyCertManifest`
(`inlinedFnCount = 2335`, `maxExpandDepth = 3`, `fuelEraseMin = 2^62 - 1`, `inlineFuse = true`,
`u32D = 16`, `constFold = true`, `ptrSlope = 1`, `ptrSlack = 54`, `romDepthPerRow = 66100`,
`romDepth = 36338859297996800`) at BOTH `(rowCap = 2^39, bindSlope = 63, bindSlack = 256)` AND
`(rowCap = 2^30, bindSlope = 500, bindSlack = 4096)`, verifying `RowCapPin.isValid`,
`checkGroupedCallDepthCap`, `checkStaticHfuelParametric` (both fused and unfused),
`groupedCallDepth + 1 ≤ natLimit`, and `2^62 - 1 < (bindSlope + 1) * natLimit` headroom witnesses. -/
theorem ixvm_parametric_hfuel_nonvacuous :
    CertifiedBuild.checkStaticHfuelParametric false (2 ^ 30) (2 ^ 55) 3394 5 63 256 0 0 0 = true ∧
    CertifiedBuild.checkStaticHfuelParametric false (2 ^ 30) (2 ^ 55) 3394 5 500 4096 0 0 0 = true ∧
    ixvmParametricHfuelPin_blake3.isValid = true ∧
    ixvmParametricHfuelPin_headroom500.isValid = true ∧
    CertifiedBuild.checkStaticHfuelParametric
      Translate.s6PureVerifyCertManifest.inlineFuse
      ixvmParametricHfuelPin_blake3.rowCap
      Translate.s6PureVerifyCertManifest.fuelEraseMin
      Translate.s6PureVerifyCertManifest.inlinedFnCount
      Translate.s6PureVerifyCertManifest.maxExpandDepth
      ixvmParametricHfuelPin_blake3.bindSlope
      ixvmParametricHfuelPin_blake3.bindSlack
      ixvmParametricHfuelPin_blake3.ptrSlope
      ixvmParametricHfuelPin_blake3.ptrSlack
      ixvmParametricHfuelPin_blake3.romDepth
      ixvmParametricHfuelPin_blake3.u32D
      Translate.s6PureVerifyCertManifest.constFold = true ∧
    CertifiedBuild.checkStaticHfuelParametric false
      ixvmParametricHfuelPin_blake3.rowCap
      Translate.s6PureVerifyCertManifest.fuelEraseMin
      Translate.s6PureVerifyCertManifest.inlinedFnCount
      Translate.s6PureVerifyCertManifest.maxExpandDepth
      ixvmParametricHfuelPin_blake3.bindSlope
      ixvmParametricHfuelPin_blake3.bindSlack
      ixvmParametricHfuelPin_blake3.ptrSlope
      ixvmParametricHfuelPin_blake3.ptrSlack
      ixvmParametricHfuelPin_blake3.romDepth
      0 Translate.s6PureVerifyCertManifest.constFold = true ∧
    CertifiedBuild.checkStaticHfuelParametric
      Translate.s6PureVerifyCertManifest.inlineFuse
      ixvmParametricHfuelPin_headroom500.rowCap
      Translate.s6PureVerifyCertManifest.fuelEraseMin
      Translate.s6PureVerifyCertManifest.inlinedFnCount
      Translate.s6PureVerifyCertManifest.maxExpandDepth
      ixvmParametricHfuelPin_headroom500.bindSlope
      ixvmParametricHfuelPin_headroom500.bindSlack
      ixvmParametricHfuelPin_headroom500.ptrSlope
      ixvmParametricHfuelPin_headroom500.ptrSlack
      ixvmParametricHfuelPin_headroom500.romDepth
      ixvmParametricHfuelPin_headroom500.u32D
      Translate.s6PureVerifyCertManifest.constFold = true ∧
    CertifiedBuild.checkStaticHfuelParametric false
      ixvmParametricHfuelPin_headroom500.rowCap
      Translate.s6PureVerifyCertManifest.fuelEraseMin
      Translate.s6PureVerifyCertManifest.inlinedFnCount
      Translate.s6PureVerifyCertManifest.maxExpandDepth
      ixvmParametricHfuelPin_headroom500.bindSlope
      ixvmParametricHfuelPin_headroom500.bindSlack
      ixvmParametricHfuelPin_headroom500.ptrSlope
      ixvmParametricHfuelPin_headroom500.ptrSlack
      ixvmParametricHfuelPin_headroom500.romDepth
      0 Translate.s6PureVerifyCertManifest.constFold = true ∧
    CertifiedBuild.checkGroupedCallDepthCap (2 ^ 39)
      Translate.s6PureVerifyCertManifest.inlinedFnCount 3 true 16 = true ∧
    groupedCallDepth (2 ^ 39)
      Translate.s6PureVerifyCertManifest.inlinedFnCount 3 + 1 ≤ natLimit ∧
    2 ^ 62 - 1 < (63 + 1) * natLimit ∧
    2 ^ 62 - 1 < (500 + 1) * natLimit := by
  decide

end ParametricHfuel

/-! ## Section 3: Pure Exporter & Zero-`ptrEq` / Allowlist Discharge (`S8-02` + `S8-06`) -/

section PureExporterAndCutover

/-- If `CertifiedBuild.activePtrEqCands P cert sched plan = []`, then
`BigNatWholeProof.activePtrEqWraps P cert sched plan = []`. -/
theorem activePtrEqWraps_nil_of_cands_nil
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan : BigNatPlan}
    (hc : CertifiedBuild.activePtrEqCands P cert sched plan = []) :
    BigNatWholeProof.activePtrEqWraps P cert sched plan = [] := by
  unfold CertifiedBuild.activePtrEqCands at hc
  unfold BigNatWholeProof.activePtrEqWraps
  cases hPlan : plan.isEmpty with
  | false =>
    simp only [hPlan, Bool.false_eq_true, ↓reduceIte] at hc ⊢
    unfold BigNatWholeProof.bigPtrEqWraps
    rw [hc]
    rfl
  | true =>
    simp only [hPlan, ↓reduceIte] at hc ⊢
    have hchk := PtrEqReflect.discoverPtrEqPlan_checked P cert (TypedRep.scanFeatures P) sched
    unfold PtrEqReflect.checkPtrEqPlan at hchk
    simp only [Bool.and_eq_true, List.all_eq_true] at hchk
    rw [hc] at hchk
    cases hw : (PtrEqReflect.discoverPtrEqPlan P cert (TypedRep.scanFeatures P) sched).wraps with
    | nil => rfl
    | cons w ws =>
      have hspec := hchk.2 w (hw ▸ List.Mem.head _)
      unfold PtrEqReflect.checkWrapSpec at hspec
      simp at hspec

/-- Whenever `CertifiedBuild.activePtrEqSlope P cert sched plan = 0`, no `ptrEq` wrappers are
active (`BigNatWholeProof.activePtrEqWraps P cert sched plan = []`). -/
theorem activePtrEqWraps_nil_of_activePtrEqSlope_eq_zero
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan : BigNatPlan}
    (h : CertifiedBuild.activePtrEqSlope P cert sched plan = 0) :
    BigNatWholeProof.activePtrEqWraps P cert sched plan = [] := by
  unfold CertifiedBuild.activePtrEqSlope at h
  cases hEmpty : (BigNatWholeProof.activePtrEqWraps P cert sched plan).isEmpty with
  | true => exact List.isEmpty_iff.mp hEmpty
  | false =>
    simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
    unfold PtrEqReflect.ptrSlopeOf at h
    cases hCands : (CertifiedBuild.activePtrEqCands P cert sched plan).isEmpty with
    | true => exact activePtrEqWraps_nil_of_cands_nil (List.isEmpty_iff.mp hCands)
    | false =>
      simp only [hCands, Bool.false_eq_true, ↓reduceIte] at h
      cases h

/-- Whenever `CertifiedBuild.activePtrEqSlack P cert sched plan = 0`, no `ptrEq` wrappers are
active (`BigNatWholeProof.activePtrEqWraps P cert sched plan = []`). -/
theorem activePtrEqWraps_nil_of_activePtrEqSlack_eq_zero
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan : BigNatPlan}
    (h : CertifiedBuild.activePtrEqSlack P cert sched plan = 0) :
    BigNatWholeProof.activePtrEqWraps P cert sched plan = [] := by
  unfold CertifiedBuild.activePtrEqSlack at h
  cases hEmpty : (BigNatWholeProof.activePtrEqWraps P cert sched plan).isEmpty with
  | true => exact List.isEmpty_iff.mp hEmpty
  | false =>
    simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h
    unfold PtrEqReflect.ptrSlackOf at h
    cases hCands : (CertifiedBuild.activePtrEqCands P cert sched plan).isEmpty with
    | true => exact activePtrEqWraps_nil_of_cands_nil (List.isEmpty_iff.mp hCands)
    | false =>
      simp only [hCands, Bool.false_eq_true, ↓reduceIte] at h
      omega

/-- `activePtrEqSlope = 0` implies `activePtrEqSlack = 0`. -/
theorem activePtrEqSlack_eq_zero_of_activePtrEqSlope_eq_zero
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan : BigNatPlan}
    (h : CertifiedBuild.activePtrEqSlope P cert sched plan = 0) :
    CertifiedBuild.activePtrEqSlack P cert sched plan = 0 := by
  have hnil := activePtrEqWraps_nil_of_activePtrEqSlope_eq_zero h
  simp [CertifiedBuild.activePtrEqSlack, hnil]

/-- `activePtrEqSlope = 0` directly discharges `BigPtrEqClockBudgetRelative ... 0 0`. -/
theorem bigPtrEqClockBudgetRelative_zero_of_activePtrEqSlope_eq_zero
    {P : Program} {cert : ShapeCert} {sched : CircuitSchedule} {plan : BigNatPlan}
    (h : CertifiedBuild.activePtrEqSlope P cert sched plan = 0) :
    BigPtrEqClockBudgetRelative P cert sched plan 0 0 :=
  BigNatWholeProof.bigPtrEqClockBudgetRelative_of_wraps_nil
    (activePtrEqWraps_nil_of_activePtrEqSlope_eq_zero h)

/-- Local decidable `S8-06` gate verifying ZERO `ptrEq` wrappers on `l` AND empty
`BigNatWholeProof.activePtrEqWraps` on `{ l.firWork with exports := [] }`. -/
def checkNoPtrEqWraps (l : Driver.TypedLinked) : Bool :=
  let firLow : Program := { l.firWork with exports := [] }
  l.ptrEqWrapFns.isEmpty &&
  (BigNatWholeProof.activePtrEqWraps firLow l.lowered.cert l.resolvedSched l.bigNatPlan).isEmpty

/-- Soundness of `checkNoPtrEqWraps` (`S8-06`): proves both `l.ptrEqWrapFns = []` and
`BigNatWholeProof.activePtrEqWraps { l.firWork with exports := [] } l.lowered.cert
l.resolvedSched l.bigNatPlan = []`. -/
theorem noPtrEqWraps_implies_activePtrEqWraps_nil {l : Driver.TypedLinked}
    (h : checkNoPtrEqWraps l = true) :
    l.ptrEqWrapFns = [] ∧
    BigNatWholeProof.activePtrEqWraps { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = [] := by
  unfold checkNoPtrEqWraps at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  exact h

/-- `checkNoPtrEqWraps l = true` implies `CertifiedBuild.activePtrEqSlope = 0`. -/
theorem activePtrEqSlope_eq_zero_of_noPtrEqWraps {l : Driver.TypedLinked}
    (h : checkNoPtrEqWraps l = true) :
    CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 0 := by
  have hnil := (noPtrEqWraps_implies_activePtrEqWraps_nil h).2
  simp [CertifiedBuild.activePtrEqSlope, hnil]

/-- Direct zero-budget `hbud` discharge (`S8-06`): `checkNoPtrEqWraps l = true` proves
`BigPtrEqClockBudgetRelative { l.firWork with exports := [] } ... 0 0`. -/
theorem hbud_of_noPtrEqWrapsOk {l : Driver.TypedLinked}
    (h : checkNoPtrEqWraps l = true) :
    BigPtrEqClockBudgetRelative { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan 0 0 :=
  BigNatWholeProof.bigPtrEqClockBudgetRelative_of_wraps_nil
    (noPtrEqWraps_implies_activePtrEqWraps_nil h).2

/-- **Cutover Gate Allowlist & Zero-`ptrEq` Extraction (`S8-02` + `S8-06`):**
from `(CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true`
and `CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] } l.lowered.cert l.resolvedSched l.bigNatPlan = 0`,
directly extracts:
1. `CertifiedBuild.checkTypedLinkedBindingsAllowlist l none = true` and `CertifiedBuild.CertifiedBindingsAllowlistProp l none` (`S8-02`),
2. `activePtrEqSlack ... = 0` and `activePtrEqWraps { l.firWork with exports := [] } ... = []` (`S8-06`),
3. `BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched l.bigNatPlan 0 0`,
4. `CertifiedBuild.CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr)`. -/
theorem certifiedCutover_extract_allowlist_and_hbud
    (l : Driver.TypedLinked) (fr : Driver.Front) (fuelEraseMin rootIdx : Nat)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    (hPtrZero : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 0) :
    CertifiedBuild.checkTypedLinkedBindingsAllowlist l none = true ∧
    CertifiedBuild.CertifiedBindingsAllowlistProp l none ∧
    CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = 0 ∧
    BigNatWholeProof.activePtrEqWraps { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = [] ∧
    BigPtrEqClockBudgetRelative { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan 0 0 ∧
    CertifiedBuild.CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr) := by
  have hCut := CertifiedBuild.certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hGate
  have hAllowChk : CertifiedBuild.checkTypedLinkedBindingsAllowlist l none = true := by
    unfold CertifiedBuild.CertifiedCutoverReport.mandatoryOk
      CertifiedBuild.evaluateCertifiedCutoverChecks at hGate
    dsimp only at hGate
    simp only [Bool.and_eq_true] at hGate
    exact hGate.2
  exact ⟨hAllowChk, hCut.certifiedBindingsAllowlist,
    activePtrEqSlack_eq_zero_of_activePtrEqSlope_eq_zero hPtrZero,
    activePtrEqWraps_nil_of_activePtrEqSlope_eq_zero hPtrZero,
    bigPtrEqClockBudgetRelative_zero_of_activePtrEqSlope_eq_zero hPtrZero,
    hCut⟩

/-- Strict cutover extraction companion (`S8-02` + `S3-5`): from
`(CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true`,
discharges `CertifiedBuild.CertifiedBindingsAllowlistProp l none` and
`BigPtrEqClockBudgetRelative { l.firWork with exports := [] } l.lowered.cert l.resolvedSched l.bigNatPlan`
at `(activePtrEqSlope, activePtrEqSlack)` (without requiring `activePtrEqSlope = 0`). -/
theorem certifiedCutoverStrict_extract_allowlist_and_hbud
    (l : Driver.TypedLinked) (fr : Driver.Front) (fuelEraseMin rootIdx : Nat)
    (hStrict : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true) :
    CertifiedBuild.checkTypedLinkedBindingsAllowlist l none = true ∧
    CertifiedBuild.CertifiedBindingsAllowlistProp l none ∧
    BigPtrEqClockBudgetRelative { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan) ∧
    CertifiedBuild.CertifiedCutoverStrictHyps l fuelEraseMin false rootIdx (some fr) := by
  have hStrictHyps := CertifiedBuild.certifiedCutoverChecks_strict_implies_hyps l fuelEraseMin false
    rootIdx (some fr) hStrict
  have hMand : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true := by
    unfold CertifiedBuild.CertifiedCutoverReport.strictOk at hStrict
    simp only [Bool.and_eq_true] at hStrict
    exact hStrict.1.1
  have hAllowChk : CertifiedBuild.checkTypedLinkedBindingsAllowlist l none = true := by
    unfold CertifiedBuild.CertifiedCutoverReport.mandatoryOk
      CertifiedBuild.evaluateCertifiedCutoverChecks at hMand
    dsimp only at hMand
    simp only [Bool.and_eq_true] at hMand
    exact hMand.2
  exact ⟨hAllowChk, hStrictHyps.cutover.certifiedBindingsAllowlist,
    hStrictHyps.ptrEqClockBudget, hStrictHyps⟩

/-- Optimized cutover extraction companion (`DeadJpErase` + optional `--const-fold` + parametric
`ptrSlope`/`ptrSlack`): supports BOTH `activePtrEqSlope = 0` AND live `activePtrEqSlope = 1,
activePtrEqSlack = 54` via `CertifiedBuild.checkActivePtrEqCtorBounded`. -/
theorem certifiedCutoverOpt_extract_allowlist_and_hbud
    (l : Driver.TypedLinked) (fr : Driver.Front) (fuelEraseMin rootIdx : Nat) (constFold : Bool)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true) :
    CertifiedBuild.checkTypedLinkedBindingsAllowlist l none = true ∧
    CertifiedBuild.CertifiedBindingsAllowlistProp l none ∧
    BigPtrEqClockBudgetRelative { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan) ∧
    CertifiedBuild.CertifiedCutoverOptHyps l fuelEraseMin false rootIdx (some fr) constFold := by
  have hCut := CertifiedBuild.certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx
    (some fr) constFold hGate
  have hAllowChk : CertifiedBuild.checkTypedLinkedBindingsAllowlist l none = true := by
    unfold CertifiedBuild.CertifiedCutoverReport.mandatoryOk
      CertifiedBuild.evaluateCertifiedCutoverChecks at hGate
    dsimp only at hGate
    simp only [Bool.and_eq_true] at hGate
    exact hGate.2
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  obtain ⟨root, _, hRoot, _⟩ := hCut.rootInfo
  have hBCLow := (hCut.paramsHyps desc hDesc root hRoot).2.2.1
  have hbud := CertifiedBuild.bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
    (BigNatWholeProof.bigCoreProgram_checked hBCLow) hPtrEq
  exact ⟨hAllowChk, hCut.certifiedBindingsAllowlist, hbud, hCut⟩

/-- Proof-time trace acceptance against the certified depth-grouped plan produced by
`Driver.exportCertifiedTracePlan l compiled finalGroups replays vectorize = .ok (exp, trace)`:
for any `(physical, dcfg, measures, id, groupPlan)` witnessing `Physical.prepare = .ok physical`,
`id = (buildCallableLookup exp.bytecode).2.2`, and `physical.checkDepthPlan ... = true`, supplies
a root message and weighted trace rows of length `≤ rowCap` accepted by `groupPlan.checkMemo`. -/
def ExportedTraceAccepted (l : Driver.TypedLinked)
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (exp : Aiur.Execution.Export GF)
    (rom : Aiur.WidthROM GF)
    (wires : List (Aiur.WireValue GF)) (output : Aiur.WireValue GF)
    (rowCap : Nat) : Prop :=
  ∀ (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    (dcfg : Aiur.Optimized.Depth.Config)
    (measures : Aiur.Optimized.Depth.Structural.Plan)
    (id : String → Except String Nat)
    (groupPlan : Aiur.Optimized.Grouping.Plan
      (Aiur.Optimized.Depth.system dcfg physical.system) id),
    id = (Aiur.Trace.buildCallableLookup exp.bytecode).2.2 →
    Aiur.Optimized.Physical.prepare compiled.circuit.artifact = .ok physical →
    physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures groupPlan = true →
    ∃ (rootMsg : Aiur.Circuit.Message GF) (rows : List (Aiur.Circuit.WeightedRow GF)),
      Aiur.Optimized.Depth.erase dcfg rootMsg =
        Aiur.Circuit.Erasure.message compiled.circuit.system ⟨l.entry, wires, output⟩ ∧
      rootMsg.channel ∉ dcfg.names ∧
      rows.length ≤ rowCap ∧
      groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ()

/-- **Five-Hypothesis Discharge from Pure `Driver.exportCertifiedTracePlan` (`S8-06` part 2):**
directly wires `Driver.exportCertifiedTracePlan_depthCertified` to discharge all five circuit-plan
obligations (`physical`, `DepthCertified`, `dcfg.bits ≤ 24`, `groupPlan`, `WellFormedActivation`)
together with `vectorize.isCertifiedSafe = true` and proof-time `(rootMsg, rows)` acceptance. -/
theorem exportCertifiedTracePlan_discharge_five
    {l : Driver.TypedLinked} {compiled : Aiur.Optimized.ModulesArtifact l.prepared}
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions} {logBlowup : Nat}
    {exp : Aiur.Execution.Export GF} {trace : ByteArray}
    {rom : Aiur.WidthROM GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF} {rowCap : Nat}
    (hExport : Driver.exportCertifiedTracePlan l compiled finalGroups replays vectorize logBlowup = .ok (exp, trace))
    (hTrace : ExportedTraceAccepted l compiled exp rom wires output rowCap) :
    vectorize.isCertifiedSafe = true ∧
    ∃ (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
      (dcfg : Aiur.Optimized.Depth.Config)
      (id : String → Except String Nat)
      (groupPlan : Aiur.Optimized.Grouping.Plan
        (Aiur.Optimized.Depth.system dcfg physical.system) id)
      (rootMsg : Aiur.Circuit.Message GF)
      (rows : List (Aiur.Circuit.WeightedRow GF)),
      Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg ∧
      dcfg.bits ≤ 24 ∧
      groupPlan.WellFormedActivation ∧
      Aiur.Optimized.Depth.erase dcfg rootMsg =
        Aiur.Circuit.Erasure.message compiled.circuit.system ⟨l.entry, wires, output⟩ ∧
      rootMsg.channel ∉ dcfg.names ∧
      rows.length ≤ rowCap ∧
      groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok () := by
  obtain ⟨hVec, _execution0, physical, dcfg, measures, _bytecode, id, groupPlan,
    hId, _hExec0, hPhys, hExpEq, hCheckDP, hCert, hBits, hAct, _, _, _, _, _⟩ :=
    Driver.exportCertifiedTracePlan_depthCertified hExport
  have hIdExp : id = (Aiur.Trace.buildCallableLookup exp.bytecode).2.2 := by
    rw [hExpEq]; exact hId
  obtain ⟨rootMsg, rows, rooted, outside, hrows, checked⟩ :=
    hTrace physical dcfg measures id groupPlan hIdExp hPhys hCheckDP
  exact ⟨hVec, physical, dcfg, id, groupPlan, rootMsg, rows,
    hCert, hBits, hAct, rooted, outside, hrows, checked⟩

/-- **Fused Compile + Export Five-Hypothesis Discharge (`S8-06` part 2):**
directly wires `Driver.compileAndExportCertifiedTracePlan_depthCertified` to discharge
`ArtifactValid`, `vectorize.isCertifiedSafe = true`, and all five circuit-plan obligations
(`physical`, `DepthCertified`, `dcfg.bits ≤ 24`, `groupPlan`, `WellFormedActivation`). -/
theorem compileAndExportCertifiedTracePlan_discharge_five
    {l : Driver.TypedLinked} {sched : CircuitSchedule} {logBlowup : Nat}
    {finalGroups : List (String × List String)} {vectorize : Driver.VectorizeOptions}
    {compiled : Aiur.Optimized.ModulesArtifact l.prepared}
    {exp : Aiur.Execution.Export GF} {trace : ByteArray} {chosenMaxDegree : Nat}
    {rom : Aiur.WidthROM GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF} {rowCap : Nat}
    (hCompExp : Driver.compileAndExportCertifiedTracePlan l sched logBlowup finalGroups vectorize =
      .ok (compiled, exp, trace, chosenMaxDegree))
    (hTrace : ExportedTraceAccepted l compiled exp rom wires output rowCap) :
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
      compiled.circuit.artifact ∧
    vectorize.isCertifiedSafe = true ∧
    ∃ (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
      (dcfg : Aiur.Optimized.Depth.Config)
      (id : String → Except String Nat)
      (groupPlan : Aiur.Optimized.Grouping.Plan
        (Aiur.Optimized.Depth.system dcfg physical.system) id)
      (rootMsg : Aiur.Circuit.Message GF)
      (rows : List (Aiur.Circuit.WeightedRow GF)),
      Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg ∧
      dcfg.bits ≤ 24 ∧
      groupPlan.WellFormedActivation ∧
      Aiur.Optimized.Depth.erase dcfg rootMsg =
        Aiur.Circuit.Erasure.message compiled.circuit.system ⟨l.entry, wires, output⟩ ∧
      rootMsg.channel ∉ dcfg.names ∧
      rows.length ≤ rowCap ∧
      groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok () := by
  obtain ⟨hValid, hVec, _execution0, physical, dcfg, measures, _bytecode, id, groupPlan,
    hId, _hExec0, hPhys, hExpEq, hCheckDP, hCert, hBits, hAct, _, _, _, _, _⟩ :=
    Driver.compileAndExportCertifiedTracePlan_depthCertified hCompExp
  have hIdExp : id = (Aiur.Trace.buildCallableLookup exp.bytecode).2.2 := by
    rw [hExpEq]; exact hId
  obtain ⟨rootMsg, rows, rooted, outside, hrows, checked⟩ :=
    hTrace physical dcfg measures id groupPlan hIdExp hPhys hCheckDP
  exact ⟨hValid, hVec, physical, dcfg, id, groupPlan, rootMsg, rows,
    hCert, hBits, hAct, rooted, outside, hrows, checked⟩

private def vectorizedCoreToCore {artifact : Aiur.Optimized.Artifact GF}
    {program : Aiur.Program GF} {physical : Aiur.Optimized.Physical.Prepared artifact}
    (v : Aiur.Trace.ExportTraceCoreVectorizedResult GF Driver.modulus program physical) :
    Aiur.Trace.ExportTraceCoreResult GF Driver.modulus program physical :=
  { cfg := v.cfg
    measures := v.measures
    bytecode := v.bytecode
    callableNames := v.callableNames
    id := v.id
    plan := v.plan
    traceBytes := v.traceBytes
    planCert := v.planCert
    safetyOk := v.safetyOk }

/-- Pure computable certified trace-plan export returning the exact `Physical.Prepared` and
`Aiur.Trace.ExportTraceCoreResult` (`cfg`, `id`, `plan`, `traceBytes`, `planCert`, `safetyOk`)
directly in hand so callers can state concrete `checkMemo` acceptance on `res.plan` with zero
universal quantifier. Supports both non-vectorized and certified vectorized (`lanes ≤ 16`) plans
via `Aiur.Trace.exportTraceCoreWithVectorize`. -/
def exportCertifiedTraceCore (l : Driver.TypedLinked)
    (modArt : Aiur.Optimized.ModulesArtifact l.prepared)
    (finalGroups : List (String × List String) := [])
    (replays : Option (List (Except String (Aiur.Trace.Replay GF))) := none)
    (vectorize : Driver.VectorizeOptions := {})
    (logBlowup : Nat := 2) :
    Except String (Σ physical : Aiur.Optimized.Physical.Prepared modArt.circuit.artifact,
      Aiur.Trace.ExportTraceCoreResult GF Driver.modulus modArt.circuit.inlined.program physical) := do
  if !vectorize.isCertifiedSafe then
    throw s!"certified trace-plan export forbids vectorization lanes > {Aiur.Optimized.Vectorize.maxVectorizedLanes}"
  let inlinedProg := modArt.circuit.inlined.program
  let typechecked := modArt.circuit.inlined.valid.1
  let execution ← l.prepared.exportExecutionFromInlined inlinedProg typechecked
  let physical ← Aiur.Optimized.Physical.prepare modArt.circuit.artifact
  if vectorize.isActive then
    let autoCfg? :=
      if vectorize.auto && vectorize.explicit.isEmpty then
        some (vectorize.toConfig logBlowup)
      else none
    let vres ← Aiur.Trace.exportTraceCoreWithVectorize .narrow Driver.modulus ZMod.val
      inlinedProg modArt.circuit.artifact physical execution finalGroups
      vectorize.explicit autoCfg? (rowCounts := vectorize.rowCountFn) (replays := replays)
    return ⟨physical, vectorizedCoreToCore vres⟩
  else
    let res ← Aiur.Trace.exportTraceCore .narrow Driver.modulus ZMod.val
      inlinedProg modArt.circuit.artifact physical execution finalGroups replays
    return ⟨physical, res⟩

private theorem except_bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- **Concrete-Plan Five-Hypothesis Discharge from `exportCertifiedTraceCore` (`S8-06`):**
whenever `exportCertifiedTraceCore ... = .ok ⟨physical, res⟩`, discharges
`vectorize.isCertifiedSafe = true`, `physical.checkDepthPlan ... = true`, `DepthCertified`,
`res.cfg.bits ≤ 24`, and `res.plan.WellFormedActivation` directly on the exact returned
`(physical, res.cfg, res.plan)`. -/
theorem exportCertifiedTraceCore_depthCertified
    {l : Driver.TypedLinked} {modArt : Aiur.Optimized.ModulesArtifact l.prepared}
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions} {logBlowup : Nat}
    {physical : Aiur.Optimized.Physical.Prepared modArt.circuit.artifact}
    {res : Aiur.Trace.ExportTraceCoreResult GF Driver.modulus modArt.circuit.inlined.program physical}
    (h : exportCertifiedTraceCore l modArt finalGroups replays vectorize logBlowup = .ok ⟨physical, res⟩) :
    vectorize.isCertifiedSafe = true ∧
    physical.checkDepthPlan modArt.circuit.inlined.program res.cfg res.measures res.plan = true ∧
    Aiur.Optimized.Physical.Prepared.DepthCertified modArt.circuit physical res.cfg ∧
    res.cfg.bits ≤ 24 ∧
    res.plan.WellFormedActivation := by
  unfold exportCertifiedTraceCore at h
  cases hv : vectorize.isCertifiedSafe with
  | false =>
    simp only [hv, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h
    cases h
  | true =>
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_exec, _, h1⟩ := except_bind_eq_ok h
    obtain ⟨_physical', _, h2⟩ := except_bind_eq_ok h1
    cases hAct : vectorize.isActive with
    | true =>
      simp only [hAct, ↓reduceIte] at h2
      obtain ⟨vres', _, h3⟩ := except_bind_eq_ok h2
      simp only [pure, Except.pure] at h3
      cases h3
      have hdp := (Aiur.Trace.exportSafetyOk_sound vres'.safetyOk).1
      obtain ⟨hcert, hbits, hact⟩ := physical.checkDepthPlan_sound hdp
      exact ⟨rfl, hdp, hcert, hbits, hact⟩
    | false =>
      simp only [hAct, Bool.false_eq_true, ↓reduceIte] at h2
      obtain ⟨_res', _, h3⟩ := except_bind_eq_ok h2
      dsimp only [pure, Except.pure] at h3
      cases h3
      have hdp := (Aiur.Trace.exportSafetyOk_sound res.safetyOk).1
      obtain ⟨hcert, hbits, hact⟩ := physical.checkDepthPlan_sound hdp
      exact ⟨rfl, hdp, hcert, hbits, hact⟩

end PureExporterAndCutover

/-! ## Section 4: Flagship Driver-Certified Parametric Collision-Only `IxVM-C` Headlines (`S8-02`–`S8-08`) -/

section FlagshipHeadlines

private theorem certifiedBuild_paramsBigRepClean_eq_sq8 (P : Program)
    (cert : ShapeCert) (plan : BigNatPlan) (desc : ParamsDesc) (root : FunId) :
    CertifiedBuild.paramsBigRepClean P cert plan desc root =
      IxVMCertChain.paramsBigRepClean P cert plan desc root := rfl

/-- Internal helper unifying the optimized cutover-gate (`DeadJpErase` + optional `--const-fold`),
translator, parametric `ptrEq` (`checkActivePtrEqCtorBounded`, supporting both `ptrSlope = 0` and
live `ptrSlope = 1, ptrSlack = 54`), subset bindings, and parametric `hfuel` discharge once
`(physical, dcfg, groupPlan, certified, bits, activated, rootMsg, rows)` are in hand. -/
private theorem h10_ixvmC_sound_core_parametric_below (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    {id : String → Except String Nat}
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {bindings : List (FunId × String)} {bindSlope bindSlack rowCap romDepth : Nat}
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ bindings.map Prod.fst)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip bindSlope bindSlack natLimit)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (hFuelCap : fuelEraseMin < (bindSlope + 1) * natLimit)
    (hParam : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth
      bindSlope bindSlack
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      romDepth 0 constFold = true)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    (hRom : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan *
        romValDepthBound (decodedTraceROM compiled rom) ≤
      CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan * romDepth)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase dcfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    (hrows : rows.length ≤ rowCap)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple [])) :
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  have hCut := CertifiedBuild.certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx
    (some fr) constFold hGate
  have hFront := Driver.frontCertified_runFir hFrontDrv
  obtain ⟨_, lpOrig, hRaw, hlow⟩ := Driver.linkTypedWithEnv_certified_low_opt hLinkDrv
  obtain ⟨⟨_rootAddr, hRoot⟩, cids, hCIds, hEqC⟩ := Translate.checkTranslatorBinding_sound hBind
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  obtain ⟨spec, hAliasSpec, hSpecEntry, entry, selected, hEntryEq⟩ := hCut.aliasSelected
  obtain ⟨hFirEq, _⟩ := hCut.frontHyps fr rfl desc hDesc
  obtain ⟨root, fd, hexp0Get, hexp0Mem, hfun, hsz, hplan⟩ := hCut.rootInfo
  obtain ⟨lpRaw, hRaw', hUnfChk⟩ := hCut.unfusedHyps
  rw [hRaw, Option.some.injEq] at hRaw'
  subst hRaw'
  have lw : BigLoweredWorld { l.firWork with exports := [] } l.lowered.cert l.resolvedSched lpOrig
      l.bigNatPlan l.prepared.environment.source.world l.boundFunIds :=
    CertifiedBuild.bigLoweredWorld_of_checkUnfused fieldCompatible64_goldilocks
      hlow l.prepared.environment.source hUnfChk
  obtain ⟨_, _, hbcLow, hdescLow, hcleanLow, hreaders, hentry, hAliasAll⟩ :=
    hCut.paramsHyps desc hDesc root hexp0Get
  rw [certifiedBuild_paramsBigRepClean_eq_sq8] at hcleanLow
  have hAlias : WorldHasFn l.prepared.environment.source.world entry.resolved.name
      paramsEntryParamNames
      (.call (qualified (l.paramsEntryName?.getD (entryName 0))) (some [])
        (paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := GF)))) := by
    rw [hEntryEq, ← hSpecEntry]
    exact hAliasAll spec hAliasSpec
  have hCD3 := Translate.cd3RootAgreement_of_certifiedCutoverOptHyps_translator hCut hDesc hBind hRunTrans
  have hexpFront : fr.levels.fir.exports[rootIdx]? = some root := by
    rw [hFirEq]
    exact hexp0Get
  have hHook : l.bigNatPlan.isEmpty = false →
      BigBoundHookBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world l.boundFunIds (some (bindSlope, bindSlack)) natLimit :=
    fun hNe f hf => bigBoundHookBelow_of_list (hBound hNe) f (hBindFids f hf)
  obtain ⟨hrows39, hfuel, hDepth⟩ :=
    checkStaticHfuelParametric_constFold_implies_bounds compiled rom hParam hrows hRowCap hRom hFuelCap
  have hbud := CertifiedBuild.bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
    (BigNatWholeProof.bigCoreProgram_checked hbcLow) hPtrEq
  rw [← hEntryEq] at signed rooted
  exact ixvmC_sound_alias_opt_below V hCut.firChain hCut.deadJpStep hCut.constFoldStep
    l.prepared lw hbcLow hCut.ixvmIOWorld compiled
    physical certified bits groupPlan activated selected hAlias hfun hsz hplan hexp0Mem
    desc hdescLow hcleanLow hentry hreaders hFront hFirEq hRoot hexpFront hCD3 valid signed rooted
    outside hrows39 checked arguments decoded hbud hHook hCut.emptyBindings hDepth hfuel

/-- **Flagship Driver-Certified Parametric `IxVM-C` Soundness (`S8-02` + `S8-03` + `S8-04` + `S8-06` + `S8-08`):**
composes `Driver.frontCertified`, `Driver.linkTypedWithEnv`,
`(CertifiedBuild.evaluateCertifiedCutoverChecks ...).mandatoryOk = true` (auto-discharging the
23-binding allowlist), `activePtrEqSlope = 0` (auto-discharging zero-budget `hbud`),
`Aiur.Trace.compileAndReplayParCertified`, pure `Driver.exportCertifiedTracePlan` (auto-discharging
ALL FIVE of `physical`, `DepthCertified`, `dcfg.bits ≤ 24`, `groupPlan`, `WellFormedActivation`!),
`BigBoundSoundRelativeBelow ... natLimit`, `checkStaticHfuelParametric` (at `rowCap ≤ 2^39`,
`ptrSlope = 0`, `ptrSlack = 0`, ZERO `romValDepthBound`!), and `hRunTrans` →
`ArtifactValid ∧ (∃ replays maxChosenDeg, ...) ∧ ∃ p, IxVMKernelConclusion V p d`! -/
theorem h10_ixvmC_sound_of_driverCertified_parametric_below (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions}
    {exp : Aiur.Execution.Export GF} {trace : ByteArray}
    (hExport : Driver.exportCertifiedTracePlan l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      finalGroups replays vectorize = .ok (exp, trace))
    {bindings : List (FunId × String)} {bindSlope bindSlack rowCap romDepth : Nat}
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ bindings.map Prod.fst)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip bindSlope bindSlack natLimit)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (hFuelCap : fuelEraseMin < (bindSlope + 1) * natLimit)
    (hParam : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      bindSlope bindSlack
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      romDepth 0 constFold = true)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    (hRom : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan *
        romValDepthBound (decodedTraceROM
          (compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom) ≤
      CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan * romDepth)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    (hTrace : ExportedTraceAccepted l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      exp rom wires output rowCap)
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple [])) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays' maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays', maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨hValid, hEqOk⟩ := compiledOfCertified_spec l.prepared compCfg
    perChipDegreeBudget logBlowup extDegree isZk hcomp
  obtain ⟨_, physical, dcfg, id, groupPlan, rootMsg, rows,
    certified, bits, activated, rooted, outside, hrows, checked⟩ :=
    exportCertifiedTracePlan_discharge_five hExport hTrace
  exact ⟨hValid, hEqOk,
    h10_ixvmC_sound_core_parametric_below V hFrontDrv hLinkDrv hGate hPtrEq hBind hRunTrans
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      physical certified bits groupPlan activated hBindFids hBound hRowCap hFuelCap hParam
      valid hRom signed rooted outside hrows checked arguments decoded⟩

/-- **Fused Compile + Export Parametric `IxVM-C` Soundness (`S8-02`–`S8-08`):**
fuses `compileAndReplayParCertified` and `exportCertifiedTracePlan` into a single
`Driver.compileAndExportCertifiedTracePlan = .ok (compiled, exp, trace, chosenMaxDegree)` call! -/
theorem h10_ixvmC_sound_of_compileAndExport_parametric_below (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compSched : CircuitSchedule} {logBlowup : Nat}
    {finalGroups : List (String × List String)} {vectorize : Driver.VectorizeOptions}
    {compiled : Aiur.Optimized.ModulesArtifact l.prepared}
    {exp : Aiur.Execution.Export GF} {trace : ByteArray} {chosenMaxDegree : Nat}
    (hCompExp : Driver.compileAndExportCertifiedTracePlan l compSched logBlowup finalGroups vectorize =
      .ok (compiled, exp, trace, chosenMaxDegree))
    {bindings : List (FunId × String)} {bindSlope bindSlack rowCap romDepth : Nat}
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ bindings.map Prod.fst)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip bindSlope bindSlack natLimit)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (hFuelCap : fuelEraseMin < (bindSlope + 1) * natLimit)
    (hParam : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth
      bindSlope bindSlack
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      romDepth 0 constFold = true)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    (hRom : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan *
        romValDepthBound (decodedTraceROM compiled rom) ≤
      CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan * romDepth)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨l.entry, wires, output⟩)
    (hTrace : ExportedTraceAccepted l compiled exp rom wires output rowCap)
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple [])) :
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨hValid, _, physical, dcfg, id, groupPlan, rootMsg, rows,
    certified, bits, activated, rooted, outside, hrows, checked⟩ :=
    compileAndExportCertifiedTracePlan_discharge_five hCompExp hTrace
  exact ⟨hValid,
    h10_ixvmC_sound_core_parametric_below V hFrontDrv hLinkDrv hGate hPtrEq hBind hRunTrans
      compiled physical certified bits groupPlan activated hBindFids hBound hRowCap hFuelCap hParam
      valid hRom signed rooted outside hrows checked arguments decoded⟩

/-- **Concrete-Trace Companion via `exportCertifiedTraceCore` (`S8-02`–`S8-08`):**
discharges `physical`, `DepthCertified`, `bits ≤ 24`, `groupPlan`, and `WellFormedActivation`
directly on the exact returned `(physical, res.cfg, res.plan)` so the caller passes a concrete
`(rootMsg, rows)` witness with ZERO universal quantifier. -/
theorem h10_ixvmC_sound_of_exportCore_parametric_below (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions}
    {physical : Aiur.Optimized.Physical.Prepared
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact}
    {res : Aiur.Trace.ExportTraceCoreResult GF Driver.modulus
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program physical}
    (hExportCore : exportCertifiedTraceCore l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      finalGroups replays vectorize = .ok ⟨physical, res⟩)
    {bindings : List (FunId × String)} {bindSlope bindSlack rowCap romDepth : Nat}
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ bindings.map Prod.fst)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip bindSlope bindSlack natLimit)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (hFuelCap : fuelEraseMin < (bindSlope + 1) * natLimit)
    (hParam : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      bindSlope bindSlack
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      romDepth 0 constFold = true)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    (hRom : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan *
        romValDepthBound (decodedTraceROM
          (compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom) ≤
      CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan * romDepth)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase res.cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ res.cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    (hrows : rows.length ≤ rowCap)
    (checked : res.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple [])) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays' maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays', maxChosenDeg)) ∧
      ∃ p : ParamsEntry.VerifyParams,
        IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  obtain ⟨hValid, hEqOk⟩ := compiledOfCertified_spec l.prepared compCfg
    perChipDegreeBudget logBlowup extDegree isZk hcomp
  obtain ⟨_, _, certified, bits, activated⟩ := exportCertifiedTraceCore_depthCertified hExportCore
  exact ⟨hValid, hEqOk,
    h10_ixvmC_sound_core_parametric_below V hFrontDrv hLinkDrv hGate hPtrEq hBind hRunTrans
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      physical certified bits res.plan activated hBindFids hBound hRowCap hFuelCap hParam
      valid hRom signed rooted outside hrows checked arguments decoded⟩

/-- **THE Flagship IxVM `no-False` Theorem (`S8-02` + `S8-03` + `S8-04` + `S8-06` + `S8-07` + `S8-08`):**
end-to-end driver-certified, parametric-`hfuel`, pure-exporter, zero-`ptrEq` `IxVM-C` theorem on
concrete `Ix.Kernel.VSet.{u}` under `hΩ : VSet.OmegaUniverses.{u}`.

Concludes strictly the **3-disjunct run-hashed BLAKE3 collision ONLY**:
`ClaimBytesCollision ∨ RoleTableBytesCollision ∨ ConstBytesCollision`
(**ZERO `ModelAdviceRemapsAddr` disjunct**, unconditionally for ALL `p.advice`!). -/
theorem h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions}
    {exp : Aiur.Execution.Export GF} {trace : ByteArray}
    (hExport : Driver.exportCertifiedTracePlan l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      finalGroups replays vectorize = .ok (exp, trace))
    {bindings : List (FunId × String)} {bindSlope bindSlack rowCap romDepth : Nat}
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ bindings.map Prod.fst)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip bindSlope bindSlack natLimit)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (hFuelCap : fuelEraseMin < (bindSlope + 1) * natLimit)
    (hParam : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      bindSlope bindSlack
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      romDepth 0 constFold = true)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    (hRom : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan *
        romValDepthBound (decodedTraceROM
          (compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom) ≤
      CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan * romDepth)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    (hTrace : ExportedTraceAccepted l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      exp rom wires output rowCap)
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p
          (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision (toPureVerifyParams p)
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision (toPureVerifyParams p)
           refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hValid, _, p, hConc⟩ :=
    h10_ixvmC_sound_of_driverCertified_parametric_below.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hGate hPtrEq hBind hRunTrans hcomp hExport hBindFids hBound hRowCap hFuelCap
      hParam valid hRom signed hTrace arguments decoded
  exact ⟨hValid, p, hConc,
    IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ
      hRef hConc hKind hSC hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- Concrete-trace companion to the flagship collision-only `no-False` theorem using
`exportCertifiedTraceCore` (direct `(rootMsg, rows)` witness, zero universal quantifier,
strictly 3-disjunct BLAKE3 collision ONLY, ZERO `ModelAdviceRemapsAddr`!). -/
theorem h10_ixvmC_check_no_False_collisionOnly_VSet_of_exportCore_parametric_below
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFrontDrv : Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : Driver.TypedLinked}
    (hLinkDrv : Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : CertifiedBuild.checkActivePtrEqCtorBounded { l.firWork with exports := [] }
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : Translate.PureVerifyCIds}
    (hBind : Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [Translate.encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    {finalGroups : List (String × List String)}
    {replays : Option (List (Except String (Aiur.Trace.Replay GF)))}
    {vectorize : Driver.VectorizeOptions}
    {physical : Aiur.Optimized.Physical.Prepared
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.artifact}
    {res : Aiur.Trace.ExportTraceCoreResult GF Driver.modulus
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program physical}
    (hExportCore : exportCertifiedTraceCore l
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      finalGroups replays vectorize = .ok ⟨physical, res⟩)
    {bindings : List (FunId × String)} {bindSlope bindSlack rowCap romDepth : Nat}
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ bindings.map Prod.fst)
    (hBound : l.bigNatPlan.isEmpty = false →
      ∀ g chip, (g, chip) ∈ bindings →
        BigBoundSoundRelativeBelow { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
          l.prepared.environment.source.world g chip bindSlope bindSlack natLimit)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (hFuelCap : fuelEraseMin < (bindSlope + 1) * natLimit)
    (hParam : CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.program.functions.length
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.inlined.maxExpandDepth
      bindSlope bindSlack
      (CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      romDepth 0 constFold = true)
    {rom : Aiur.WidthROM GF} (valid : rom.Valid)
    (hRom : CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan *
        romValDepthBound (decodedTraceROM
          (compiledOfCertified l.prepared compCfg perChipDegreeBudget
            logBlowup extDegree isZk hcomp) rom) ≤
      CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan * romDepth)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).circuit.system
      ⟨l.entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase res.cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (compiledOfCertified l.prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk hcomp).circuit.system
        ⟨l.entry, wires, output⟩)
    (outside : rootMsg.channel ∉ res.cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GF)}
    (hrows : rows.length ≤ rowCap)
    (checked : res.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified l.prepared compCfg perChipDegreeBudget
        logBlowup extDegree isZk hcomp).specialized.program.enums = some (.tuple []))
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := compiledOfCertified l.prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program l.prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : ParamsEntry.VerifyParams,
        @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p
          (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) ∧
        (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision (toPureVerifyParams p)
           (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision (toPureVerifyParams p)
           refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hValid, _, p, hConc⟩ :=
    h10_ixvmC_sound_of_exportCore_parametric_below.{u + 1} Ix.Kernel.VSet.{u}
      hFrontDrv hLinkDrv hGate hPtrEq hBind hRunTrans hcomp hExportCore hBindFids hBound hRowCap hFuelCap
      hParam valid hRom signed rooted outside hrows checked arguments decoded
  exact ⟨hValid, p, hConc,
    IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ
      hRef hConc hKind hSC hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Stage-2 Multi-STARK Collision-Only `no-False` Flagship (`S7-05` + `S8-07`):**
composes Stage-2 Multi-STARK rational LogUp satisfaction
(`MultiStarkForwardBridge.ixvmC_sound_of_stage2_segmented_goldilocks`) directly with
`IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_anyAdvice_VSet` on
concrete `Ix.Kernel.VSet.{u}` under `hΩ : VSet.OmegaUniverses.{u}` → strictly the **3-disjunct
run-hashed BLAKE3 collision ONLY** (**ZERO `ModelAdviceRemapsAddr` disjunct**, unconditionally for
ALL `p.advice`!). -/
theorem h10_ixvmC_check_no_False_collisionOnly_stage2_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external entryNm : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryNm)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryNm)
      paramsEntryParamNames
      (Lower.qualifyExprF GF (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta)
    (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths,
      DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid
      (Aiur.Optimized.Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (lowerFullSystem callableId plan fixedMaps romWidths
        logBlowup true extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths
        logBlowup true extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ
          ((Aiur.Tiling.Bridge.encode callableId rootMsg).map embed))⁻¹ +
        ledgerLogUpSum embed β γ
          (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain Aiur.Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
              true extDegree romLayout) traces).sum +
          Finsupp.single (Aiur.Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain Aiur.Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
              true extDegree romLayout) traces).sum +
          Finsupp.single (Aiur.Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠
        rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain Aiur.Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
              true extDegree romLayout) traces).sum +
          Finsupp.single (Aiur.Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support
        (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces < Aiur.Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 <
          Aiur.Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check
      (Aiur.Optimized.Depth.system cfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) rootMsg = .ok ())
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      let rom := extractWidthROM romWidths romLayout
        (romTracesOf callableId plan fixedMaps logBlowup traces)
      ixvmGroupedClockBound compiled rom
        (totalRows (fnTracesOf callableId plan traces))
        bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ p : ParamsEntry.VerifyParams,
      @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p
        (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) ∧
      (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
       IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision (toPureVerifyParams p)
         (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
           (IxCCAiur.IxVM.Wire.parseClaimHeader
             (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
         refRoleBytes ∨
       IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision (toPureVerifyParams p)
         refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hromValid, p, hConc⟩ :=
    MultiStarkForwardBridge.ixvmC_sound_of_stage2_segmented_goldilocks.{u + 1} Ix.Kernel.VSet.{u} embed β γ hc
      prepared lw hbc hix compiled physical plan certOK selected hname hfun hsz hplan hexp0 desc
      hdesc hclean hentry hreaders hFront hP0 hsrc hexpFront hCD3 signed rooted outside arguments
      decoded callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf
      hdisj traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden hsep
      hnonroot hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty hbud hBound hEmpty
      hfuel
  exact ⟨hromValid, p, hConc,
    IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ
      hRef hConc hKind hSC hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Stage-2 Multi-STARK + Parametric `hfuel` + Depth-Capped `BigBoundSoundRelativeBelow`
Collision-Only `no-False` Flagship (`S7-05` + `S8-03` + `S8-04` + `S8-06` + `S8-07`):**
upgrades `h10_ixvmC_check_no_False_collisionOnly_stage2_VSet` to accept depth-capped
`BigBoundSoundRelativeBelow ... natLimit` and zero-`ptrEq` parametric `checkStaticHfuelParametric`
directly (zero `romValDepthBound`, zero `ModelAdviceRemapsAddr`!). -/
theorem h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external entryNm : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryNm)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryNm)
      paramsEntryParamNames
      (Lower.qualifyExprF GF (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : GF}
    {wires : List (Aiur.WireValue GF)} {output : Aiur.WireValue GF}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message GF}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta)
    (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths,
      DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid
      (Aiur.Optimized.Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (lowerFullSystem callableId plan fixedMaps romWidths
        logBlowup true extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths
        logBlowup true extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ
          ((Aiur.Tiling.Bridge.encode callableId rootMsg).map embed))⁻¹ +
        ledgerLogUpSum embed β γ
          (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain Aiur.Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
              true extDegree romLayout) traces).sum +
          Finsupp.single (Aiur.Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain Aiur.Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
              true extDegree romLayout) traces).sum +
          Finsupp.single (Aiur.Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠
        rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain Aiur.Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup
              true extDegree romLayout) traces).sum +
          Finsupp.single (Aiur.Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support
        (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    {bindSlope bindSlack ptrSlope ptrSlack rowCap romDepth : Nat}
    (hrowsCap : totalRows (fnTracesOf callableId plan traces) ≤ rowCap)
    (hRowCap : rowCap ≤ 2 ^ 39)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces < Aiur.Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 <
          Aiur.Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check
      (Aiur.Optimized.Depth.system cfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId rootMsg Aiur.Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) rootMsg = .ok ())
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelativeBelow P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack natLimit)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hFuelCap : minFuel < (bindSlope + 1) * natLimit)
    (hParam : CertifiedBuild.checkStaticHfuelParametric false rowCap minFuel
      compiled.circuit.inlined.program.functions.length
      compiled.circuit.inlined.maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth = true)
    (hRom :
      let rom := extractWidthROM romWidths romLayout
        (romTracesOf callableId plan fixedMaps logBlowup traces)
      ptrSlope * romValDepthBound (decodedTraceROM compiled rom) ≤ ptrSlope * romDepth)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : IxCCAiur.IxVM.IxonWire.WRoleTable} {falseAddr : IxCCAiur.IxVM.Wire.Addr64}
    (hRef : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (IxCCAiur.IxVM.Wire.parseClaimHeader
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).kind = .check)
    (hSC : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim))
    (hRoleHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
        (IxCCAiur.IxVM.Wire.parseClaimHeader
          (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
      (IxCCAiur.IxVM.Wire.byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader
            (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt refConstBytes falseAddr) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ p : ParamsEntry.VerifyParams,
      @IxVMKernelConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p
        (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) ∧
      (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
       IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision (toPureVerifyParams p)
         (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
           (IxCCAiur.IxVM.Wire.parseClaimHeader
             (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
         refRoleBytes ∨
       IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision (toPureVerifyParams p)
         refConstBytes) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout)
    traces acc accInitial accFinal (Aiur.Tiling.Bridge.encode callableId rootMsg)
    (memsegPreambleLedger romWidths ivlsOf) airOk.length_eq.symm hstage2 hclose
  have hbal : Finsupp.mapDomain Aiur.Tiling.trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
            extDegree romLayout) traces).sum +
        Finsupp.single (Aiur.Tiling.Bridge.encode callableId rootMsg) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths
      logBlowup true extDegree romLayout rootMsg
      (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk,
     memsegPreambleLedger_head romWidths ivlsOf, hbal⟩
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, hlen, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks
      compiled.circuit physical plan certOK callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout rootMsg ivlsOf hdisj traces hsat hrowsBound hbudget hromCnt
      hromWidths hmemWidth hshaped hctxEmpty
  have hwrowsCap : wrows.length ≤ rowCap := hlen.trans hrowsCap
  obtain ⟨_, hfuel, hDepth⟩ :=
    checkStaticHfuelParametric_implies_ixvmGroupedClockBound_le compiled _ hParam hwrowsCap hRowCap
      hRom hFuelCap
  have hEmptyMap : bigPlan.isEmpty = true → bindings.map Prod.fst = [] := by
    intro he; rw [hEmpty he]; rfl
  obtain ⟨p, hConc⟩ :=
    ixvmC_sound_below.{u + 1} Ix.Kernel.VSet.{u} hc prepared lw hbc hix compiled physical certified
      bits plan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
      hFront hP0 hsrc hexpFront hCD3 hromValid signed rooted outside hbound hchecked arguments
      decoded hbud (fun hne => bigBoundHookBelow_of_list (hBound hne)) hEmptyMap hDepth hfuel
  exact ⟨hromValid, p, hConc,
    IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ
      hRef hConc hKind hSC hRoleHash hRoleParse hConstHash hFalseConst⟩

end FlagshipHeadlines

/-! ## Section 5: Mechanical Axiom Fences (`[propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.IxVMCert.ixvmKernelConclusion_reveal_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmKernelConclusion_reveal_semantic

/-- info: 'IxCC.AiurBackend.IxVMCert.ixvmKernelConclusion_v10_11_evalRoot_auth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmKernelConclusion_v10_11_evalRoot_auth

/-- info: 'IxCC.AiurBackend.IxVMCert.ixvmKernelConclusion_v10_11_check_selfContained_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmKernelConclusion_v10_11_check_selfContained_semantic

/-- info: 'IxCC.AiurBackend.IxVMCert.ixvmKernelConclusion_v10_11_checkEnv_selfContained_semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmKernelConclusion_v10_11_checkEnv_selfContained_semantic

/-- info: 'IxCC.AiurBackend.IxVMCert.ixvmKernelConclusionExt_of_conclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmKernelConclusionExt_of_conclusion

/-- info: 'IxCC.AiurBackend.IxVMCert.checkStaticHfuelParametric_implies_ixvmGroupedClockBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticHfuelParametric_implies_ixvmGroupedClockBound_le

/-- info: 'IxCC.AiurBackend.IxVMCert.checkStaticHfuelParametric_constFold_implies_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticHfuelParametric_constFold_implies_bounds

/-- info: 'IxCC.AiurBackend.IxVMCert.certifiedCutoverOpt_extract_allowlist_and_hbud' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedCutoverOpt_extract_allowlist_and_hbud

/-- info: 'IxCC.AiurBackend.IxVMCert.checkStaticHfuelParametric_ptrZero_implies_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticHfuelParametric_ptrZero_implies_bounds

/-- info: 'IxCC.AiurBackend.IxVMCert.checkStaticHfuelParametric_ptrZero_fuel55_implies_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticHfuelParametric_ptrZero_fuel55_implies_bounds

/-- info: 'IxCC.AiurBackend.IxVMCert.ixvm_parametric_hfuel_nonvacuous_blake3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvm_parametric_hfuel_nonvacuous_blake3

/-- info: 'IxCC.AiurBackend.IxVMCert.ixvm_parametric_hfuel_nonvacuous_500' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvm_parametric_hfuel_nonvacuous_500

/-- info: 'IxCC.AiurBackend.IxVMCert.ixvm_parametric_hfuel_nonvacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvm_parametric_hfuel_nonvacuous

/-- info: 'IxCC.AiurBackend.IxVMCert.activePtrEqWraps_nil_of_activePtrEqSlope_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms activePtrEqWraps_nil_of_activePtrEqSlope_eq_zero

/-- info: 'IxCC.AiurBackend.IxVMCert.bigPtrEqClockBudgetRelative_zero_of_activePtrEqSlope_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigPtrEqClockBudgetRelative_zero_of_activePtrEqSlope_eq_zero

/-- info: 'IxCC.AiurBackend.IxVMCert.certifiedCutover_extract_allowlist_and_hbud' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedCutover_extract_allowlist_and_hbud

/-- info: 'IxCC.AiurBackend.IxVMCert.certifiedCutoverStrict_extract_allowlist_and_hbud' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedCutoverStrict_extract_allowlist_and_hbud

/-- info: 'IxCC.AiurBackend.IxVMCert.exportCertifiedTracePlan_discharge_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportCertifiedTracePlan_discharge_five

/-- info: 'IxCC.AiurBackend.IxVMCert.compileAndExportCertifiedTracePlan_discharge_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileAndExportCertifiedTracePlan_discharge_five

/-- info: 'IxCC.AiurBackend.IxVMCert.exportCertifiedTraceCore_depthCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exportCertifiedTraceCore_depthCertified

/-- info: 'IxCC.AiurBackend.IxVMCert.h10_ixvmC_sound_of_driverCertified_parametric_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_sound_of_driverCertified_parametric_below

/-- info: 'IxCC.AiurBackend.IxVMCert.h10_ixvmC_sound_of_compileAndExport_parametric_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_sound_of_compileAndExport_parametric_below

/-- info: 'IxCC.AiurBackend.IxVMCert.h10_ixvmC_sound_of_exportCore_parametric_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_sound_of_exportCore_parametric_below

/-- info: 'IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_VSet_of_driverCertified_parametric_below

/-- info: 'IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_VSet_of_exportCore_parametric_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_VSet_of_exportCore_parametric_below

/-- info: 'IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_stage2_VSet

/-- info: 'IxCC.AiurBackend.IxVMCert.h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms h10_ixvmC_check_no_False_collisionOnly_stage2_parametric_below_VSet

end AxiomFences

end IxCC.AiurBackend.IxVMCert
