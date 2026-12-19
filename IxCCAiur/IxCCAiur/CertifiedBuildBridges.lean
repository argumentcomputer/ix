import IxCCAiur.BigNatChainBridge
import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.InlineFuseDriverBridge
import Aiur.Generic.SourceSimulation

/-! # Square 4 Thin Bridge & Certification Satellite (`S4-04`, `S4-05`, `S4-06`, `S4-07`)

Modular satellite module collecting the Square 4 consumer bridges without bloating
`Driver.lean`, `CertifiedBuild.lean`, or `BigNatChainBridge.lean`:

1. **`CertifiedBuild` Soundness Bridges (`S4-05`, `S4-07`)**:
   - `u32WorldSpecBounded_of_certifiedCheck`: discharges `U32WorldSpecBounded s.world u32SpecDepth`
     from `CertifiedBuild.checkU32WorldSpecBoundedOk s = true` via
     `InlineFuseDriverBridge.u32WorldSpecBounded_of_check`.
   - `u32WorldSpecBounded_unfusedWorld_of_certifiedCheck` /
     `u32WorldSpecBounded_unfusedWorldExcept_of_certifiedCheck`: discharges `U32WorldSpecBounded`
     on `unfusedWorld` / `unfusedWorldExcept`.
   - `checkNoUncertifiedPasses_sound`: proves `CertifiedBuild.checkNoUncertifiedPasses` forces
     `fieldLower = false ∧ partialEval = false ∧ enableGuesses = false ∧ constFold = false`.
2. **Goldilocks `InlineFuse` Headlines with Automatic `spec0` Discharge (`S4-05`)**:
   - `typed_circuit_sound_big_firChain_inlineFuse_of_check_goldilocks`
   - `typed_circuit_sound_big_firChain_inlineFuse_except_of_check_goldilocks`
   - Plus combined `S4-05` + `S3-5` variants discharging both `spec0` and `hbud` automatically.
3. **`Driver.typedWorldReportOfSource` `.u64` Pinning Verification (`S4-04`)**:
   - `typedWorldReportOfSource_u64_pins_all`: proves tier `.u64` pins
     `UInt64::{from_fields, add, eq}` via `Gadgets.checkU64Functions`, plus
     `typedWorldReportOfSource_u64_extraContracts` and negative-control tamper refusals.
4. **`Driver.pruneUnreachableEnums` Preservation & `EvalFn` Equivalence (`S4-07`)**:
   - `pruneUnreachableEnums_sublist` / `pruneUnreachableEnums_subset`
   - `pruneSourceEnums_preserves_structure` (`functions`, `tables`, `maps`, `structs`, `consts`)
   - `pruneUnreachableEnums_source_evalFn_backward` (unconditional backward soundness)
   - `pruneUnreachableEnums_source_evalFn_eq` (bidirectional `EvalFn` equivalence on closed
     reachable function sets via `Aiur.Generic.SourceSemantics.evalFn_iff`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`, zero `unsafe`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedBuildBridges

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId evalCall)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.Key (CtorKey)
open IxCC.AiurBackend.Lower (Fn qualified entryName natLimit)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedBackward (exportParamsOk)
open IxCC.AiurBackend.BigNatLower (BigNatPlan lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof
  (bigFast isUnboundFnName bigCoreProgram retBigRep BTVR
   BigPtrEqClockBudgetRelative activePtrEqCands)
open IxCC.AiurBackend.FirPassCompose (FirChain)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (U32WorldSpecBounded u32SpecDepth unfusedWorld unfusedWorldExcept
   checkInlineFuseDriver checkInlineFuseDriverExcept inlineFuseDepthBound
   u32WorldSpecBounded_of_check u32WorldSpecBounded_unfusedWorld_of_check
   u32WorldSpecBounded_unfusedWorldExcept_of_check)
open IxCC.AiurBackend.BigNatChainBridge
  (BigBoundSoundRelative groupedCircuitDepth romValDepthBound decodedTraceROM
   typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks
   typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks
   typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks_of_checkReflEq
   typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks_of_checkReflEq)

/-! ## Section 1: CertifiedBuild Discharge Lemmas (`S4-05` + `S4-07`) -/

section CertifiedCheckDischarge

/-- **Direct `U32WorldSpecBounded` Discharge from `CertifiedBuild.checkU32WorldSpecBoundedOk`
(`S4-05` + `S4-07`):** automatically constructs `U32WorldSpecBounded s.world u32SpecDepth`
via `InlineFuseDriverBridge.u32WorldSpecBounded_of_check`. -/
theorem u32WorldSpecBounded_of_certifiedCheck {F : Type} [Field F] [DecidableEq F]
    (fc : TypedGadgets.FieldCompatible64 F) {s : Generic.Source F}
    (h : CertifiedBuild.checkU32WorldSpecBoundedOk s = true) :
    U32WorldSpecBounded s.world u32SpecDepth :=
  u32WorldSpecBounded_of_check fc h

/-- **Unfused-World `U32WorldSpecBounded` Discharge from
`CertifiedBuild.checkU32WorldSpecUnfusedOk` (`S4-05` + `S4-07`).** -/
theorem u32WorldSpecBounded_unfusedWorld_of_certifiedCheck {F : Type} [Field F] [DecidableEq F]
    (fc : TypedGadgets.FieldCompatible64 F) {s : Generic.Source F} {fns : List Fn}
    (h : CertifiedBuild.checkU32WorldSpecUnfusedOk s fns = true) :
    U32WorldSpecBounded (unfusedWorld s.world fns) u32SpecDepth := by
  simp only [CertifiedBuild.checkU32WorldSpecUnfusedOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨htier, hextra⟩, hlibT⟩, hlibNoProg⟩, hnd⟩, hhelpers⟩ := h
  exact u32WorldSpecBounded_unfusedWorld_of_check fc htier hextra hlibT hlibNoProg hnd hhelpers

/-- **Wrapper-Exempt Unfused-World `U32WorldSpecBounded` Discharge from
`CertifiedBuild.checkU32WorldSpecUnfusedExceptOk` (`S4-05` + `S4-07`).** -/
theorem u32WorldSpecBounded_unfusedWorldExcept_of_certifiedCheck {F : Type} [Field F] [DecidableEq F]
    (fc : TypedGadgets.FieldCompatible64 F) {skip : List String} {s : Generic.Source F}
    {fns : List Fn}
    (h : CertifiedBuild.checkU32WorldSpecUnfusedExceptOk skip s fns = true) :
    U32WorldSpecBounded (unfusedWorldExcept skip s.world fns) u32SpecDepth := by
  simp only [CertifiedBuild.checkU32WorldSpecUnfusedExceptOk, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hskip, htier⟩, hextra⟩, hlibT⟩, hlibNoProg⟩, hnd⟩, hhelpers⟩ := h
  exact u32WorldSpecBounded_unfusedWorldExcept_of_check fc hskip htier hextra hlibT
    hlibNoProg hnd hhelpers

/-- **Soundness of `CertifiedBuild.checkNoUncertifiedPasses` (`S4-07`):**
passing the boolean gate guarantees all four uncertified pass flags are `false`. -/
theorem checkNoUncertifiedPasses_sound {fieldLower partialEval enableGuesses constFold : Bool}
    (h : CertifiedBuild.checkNoUncertifiedPasses fieldLower partialEval enableGuesses constFold = true) :
    fieldLower = false ∧ partialEval = false ∧ enableGuesses = false ∧ constFold = false := by
  cases fieldLower <;> cases partialEval <;> cases enableGuesses <;> cases constFold <;>
    simp_all [CertifiedBuild.checkNoUncertifiedPasses]

/-- Bidirectional characterization of `CertifiedBuild.checkNoUncertifiedPasses`. -/
theorem checkNoUncertifiedPasses_iff (fieldLower partialEval enableGuesses constFold : Bool) :
    CertifiedBuild.checkNoUncertifiedPasses fieldLower partialEval enableGuesses constFold = true ↔
      fieldLower = false ∧ partialEval = false ∧ enableGuesses = false ∧ constFold = false := by
  cases fieldLower <;> cases partialEval <;> cases enableGuesses <;> cases constFold <;>
    simp [CertifiedBuild.checkNoUncertifiedPasses]

/-- `Driver.inferBigNatPlanForMode` mode dispatch lemmas (`S4-07`). -/
theorem inferBigNatPlanForMode_all (P : Program) (cert : ShapeCert) (soundMode : Bool) :
    Driver.inferBigNatPlanForMode P cert true soundMode =
      BigNatLower.inferBigNatPlanAll P cert := rfl

theorem inferBigNatPlanForMode_sound (P : Program) (cert : ShapeCert) :
    Driver.inferBigNatPlanForMode P cert false true =
      BigNatLower.inferBigNatPlanSound P cert := rfl

theorem inferBigNatPlanForMode_fast (P : Program) (cert : ShapeCert) :
    Driver.inferBigNatPlanForMode P cert false false =
      BigNatLower.inferBigNatPlanFast P cert {}
        (BigNatLower.buildFastRepEnv P cert (TypedRep.scanFeatures P)) := rfl

end CertifiedCheckDischarge

/-! ## Section 2: Goldilocks `InlineFuse` Headlines Discharging `spec0` (`S4-05`) -/

section InlineFuseSpecDischarge

/-- **Goldilocks Clock-Discharged `InlineFuse` Headline with Automatic `spec0` Discharge (`S4-05`):**
Replaces the semantic `spec0 : U32WorldSpecBounded (unfusedWorld ...) u32D` obligation of
`typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks` with the purely decidable
boolean gate `CertifiedBuild.checkU32WorldSpecUnfusedOk`, fixing `u32D := u32SpecDepth = 16`. -/
theorem typed_circuit_sound_big_firChain_inlineFuse_of_check_goldilocks
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    (hu32 : CertifiedBuild.checkU32WorldSpecUnfusedOk prepared.environment.source
      lpRun.program.functions = true)
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32SpecDepth (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32SpecDepth (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks hc prepared hlow hbc hexpOk
    hRunTier hRunSub hKp hdrv
    (u32WorldSpecBounded_unfusedWorld_of_certifiedCheck TypedGadgets.fieldCompatible64_goldilocks hu32)
    hbud hBound hEmpty compiled physical certified bits groupPlan activated selected hname hexp4
    hplan hexp0 valid signed rooted outside bound checked arguments decoded hfuel

/-- **Goldilocks Wrapper-Exempt `InlineFuse` Headline with Automatic `spec0` Discharge (`S4-05`):**
Replaces the semantic `spec0 : U32WorldSpecBounded (unfusedWorldExcept skip ...) u32D` obligation
of `typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks` with the purely
decidable boolean gate `CertifiedBuild.checkU32WorldSpecUnfusedExceptOk`, fixing
`u32D := u32SpecDepth = 16`. -/
theorem typed_circuit_sound_big_firChain_inlineFuse_except_of_check_goldilocks
    {skip : List String} {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    (hu32 : CertifiedBuild.checkU32WorldSpecUnfusedExceptOk skip prepared.environment.source
      lpRun.program.functions = true)
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions)
        g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32SpecDepth (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32SpecDepth (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack (ptrSlope * romValDepthBound (decodedTraceROM compiled rom) + ptrSlack) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks hc prepared hlow hbc hexpOk
    hRunTier hRunSub hKp hdrv
    (u32WorldSpecBounded_unfusedWorldExcept_of_certifiedCheck
      TypedGadgets.fieldCompatible64_goldilocks hu32)
    hbud hBound hEmpty compiled physical certified bits groupPlan activated selected hname hexp4
    hplan hexp0 valid signed rooted outside bound checked arguments decoded hfuel

/-- **Combined `S4-05` + `S3-5` Goldilocks `InlineFuse` Headline:** discharges BOTH `spec0`
(`checkU32WorldSpecUnfusedOk`) AND `hbud` (`checkReflEqProgramCtorBounded`) automatically. -/
theorem typed_circuit_sound_big_firChain_inlineFuse_of_check_and_checkReflEq_goldilocks
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    (hu32 : CertifiedBuild.checkU32WorldSpecUnfusedOk prepared.environment.source
      lpRun.program.functions = true)
    {bindSlope bindSlack : Nat}
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32SpecDepth (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32SpecDepth (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_firChain_inlineFuse_relative_goldilocks_of_checkReflEq hc prepared hlow
    hbc hexpOk hrefl hRunTier hRunSub hKp hdrv
    (u32WorldSpecBounded_unfusedWorld_of_certifiedCheck TypedGadgets.fieldCompatible64_goldilocks hu32)
    hBound hEmpty compiled physical certified bits groupPlan activated selected hname hexp4 hplan
    hexp0 valid signed rooted outside bound checked arguments decoded hfuel

/-- **Combined `S4-05` + `S3-5` Goldilocks Wrapper-Exempt `InlineFuse` Headline:** discharges
BOTH `spec0` (`checkU32WorldSpecUnfusedExceptOk`) AND `hbud` (`checkReflEqProgramCtorBounded`). -/
theorem typed_circuit_sound_big_firChain_inlineFuse_except_of_check_and_checkReflEq_goldilocks
    {skip : List String} {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : exportParamsOk P4 cert = true)
    (hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P4 cert
      (activePtrEqCands P4 cert sched bigPlan) = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false → KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    (hu32 : CertifiedBuild.checkU32WorldSpecUnfusedExceptOk skip prepared.environment.source
      lpRun.program.functions = true)
    {bindSlope bindSlack : Nat}
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions)
        g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (bindSlope + 1) * inlineFuseDepthBound u32SpecDepth (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ≤
        minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (bindSlope + 1) * inlineFuseDepthBound u32SpecDepth (groupedCircuitDepth compiled rows.length) +
        Nat.max bindSlack
          (PtrEqReflect.ptrSlopeOf P4 cert (activePtrEqCands P4 cert sched bigPlan) *
              romValDepthBound (decodedTraceROM compiled rom) +
            PtrEqReflect.ptrSlackOf P4 cert (activePtrEqCands P4 cert sched bigPlan)) ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lpOrig.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f) v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_big_firChain_inlineFuse_except_relative_goldilocks_of_checkReflEq hc prepared
    hlow hbc hexpOk hrefl hRunTier hRunSub hKp hdrv
    (u32WorldSpecBounded_unfusedWorldExcept_of_certifiedCheck
      TypedGadgets.fieldCompatible64_goldilocks hu32)
    hBound hEmpty compiled physical certified bits groupPlan activated selected hname hexp4 hplan
    hexp0 valid signed rooted outside bound checked arguments decoded hfuel

end InlineFuseSpecDischarge

/-! ## Section 3: `Driver.typedWorldReportOfSource` Tier `.u64` Pinning (`S4-04`) -/

section TypedWorldReportU64

/-- **Tier `.u64` Pinning Verification (`S4-04`):**
When `lp.tier = .u64`, `(Driver.typedWorldReportOfSource s lp aliasSpec?).ok = true` pins
`World.checkTables s`, `TypedWorld.checkU32Functions s`, `Gadgets.checkU64Functions s`,
`Gadgets.checkU64ExtraFunctions s`, and `Gadgets.U64ExtraWorld s.world` (including the exact
bodies of `UInt64::from_fields`, `UInt64::add`, and `UInt64::eq`). -/
theorem typedWorldReportOfSource_u64_pins_all {p : Nat} [Fact (Nat.Prime p)]
    {s : Aiur.Generic.Source (ZMod p)} {lp : LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec}
    (htier : lp.tier = .u64)
    (hok : (Driver.typedWorldReportOfSource s lp aliasSpec?).ok = true) :
    World.checkTables s = true ∧
    TypedWorld.checkU32Functions s = true ∧
    Gadgets.checkU64Functions s = true ∧
    Gadgets.checkU64ExtraFunctions s = true ∧
    Gadgets.U64ExtraWorld s.world := by
  unfold Driver.WorldReport.ok Driver.typedWorldReportOfSource at hok
  rw [htier] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨htables, ⟨⟨⟨hu32, hu64⟩, _hfields⟩, _hcomp⟩⟩, _hfns⟩, _href⟩ := hok
  exact ⟨htables, hu32, hu64, Gadgets.checkU64ExtraFunctions_of_checkU64Functions hu64,
    Gadgets.u64ExtraWorld_of_checkU64Functions s hu64⟩

/-- Full operational `U64ExtraContracts` (`UInt64::from_fields`, `UInt64::add`, `UInt64::eq`)
extracted from `(Driver.typedWorldReportOfSource s lp aliasSpec?).ok = true` at tier `.u64`. -/
theorem typedWorldReportOfSource_u64_extraContracts {p : Nat} [Fact (Nat.Prime p)]
    (fc : Gadgets.FieldCompatible (ZMod p))
    {s : Aiur.Generic.Source (ZMod p)} {lp : LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec}
    (htier : lp.tier = .u64)
    (hok : (Driver.typedWorldReportOfSource s lp aliasSpec?).ok = true) :
    Gadgets.U64ExtraContracts s.world := by
  obtain ⟨htables, _, hu64, _, _⟩ := typedWorldReportOfSource_u64_pins_all htier hok
  exact Gadgets.u64ExtraContracts_of_check fc (World.u8TablesMatch_of_check htables) hu64

/-- Negative control: tampering with or omitting `UInt64::from_fields` makes
`(Driver.typedWorldReportOfSource s lp aliasSpec?).ok = false` at tier `.u64`. -/
theorem typedWorldReportOfSource_u64_false_of_fromFields_ne {p : Nat} [Fact (Nat.Prime p)]
    {s : Aiur.Generic.Source (ZMod p)} {lp : LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec}
    (htier : lp.tier = .u64)
    (h : ∀ f, s.program.findFunction? "UInt64::from_fields" = some f →
      f.body ≠ Gadgets.u64FromFieldsBody) :
    (Driver.typedWorldReportOfSource s lp aliasSpec?).ok = false := by
  unfold Driver.WorldReport.ok Driver.typedWorldReportOfSource
  rw [htier, Gadgets.checkU64Functions_false_of_fromFields_ne h]
  simp

/-- Negative control: tampering with or omitting `UInt64::add` makes
`(Driver.typedWorldReportOfSource s lp aliasSpec?).ok = false` at tier `.u64`. -/
theorem typedWorldReportOfSource_u64_false_of_add_ne {p : Nat} [Fact (Nat.Prime p)]
    {s : Aiur.Generic.Source (ZMod p)} {lp : LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec}
    (htier : lp.tier = .u64)
    (h : ∀ f, s.program.findFunction? "UInt64::add" = some f → f.body ≠ Gadgets.u64AddBody) :
    (Driver.typedWorldReportOfSource s lp aliasSpec?).ok = false := by
  unfold Driver.WorldReport.ok Driver.typedWorldReportOfSource
  rw [htier, Gadgets.checkU64Functions_false_of_add_ne h]
  simp

/-- Negative control: tampering with or omitting `UInt64::eq` makes
`(Driver.typedWorldReportOfSource s lp aliasSpec?).ok = false` at tier `.u64`. -/
theorem typedWorldReportOfSource_u64_false_of_eq_ne {p : Nat} [Fact (Nat.Prime p)]
    {s : Aiur.Generic.Source (ZMod p)} {lp : LoweredProgram}
    {aliasSpec? : Option CompressionIntrinsics.AliasSpec}
    (htier : lp.tier = .u64)
    (h : ∀ f, s.program.findFunction? "UInt64::eq" = some f → f.body ≠ Gadgets.u64EqBody) :
    (Driver.typedWorldReportOfSource s lp aliasSpec?).ok = false := by
  unfold Driver.WorldReport.ok Driver.typedWorldReportOfSource
  rw [htier, Gadgets.checkU64Functions_false_of_eq_ne h]
  simp

end TypedWorldReportU64

/-! ## Section 4: `Driver.pruneUnreachableEnums` Preservation & `EvalFn` Equivalence (`S4-07`) -/

section PruneUnreachableEnums

/-- Apply `Driver.pruneUnreachableEnums` to the `enums` field of a prepared `Generic.Source F`,
leaving `functions`, `tables`, `maps`, `structs`, `aliases`, `consts`, and static `tables`
completely unchanged. -/
def pruneSourceEnums {F : Type} [DecidableEq F] (s : Aiur.Generic.Source F) :
    Aiur.Generic.Source F :=
  { s with
    program :=
      { s.program with
        enums := Driver.pruneUnreachableEnums s.program.functions s.program.enums } }

/-- `pruneSourceEnums` preserves `functions`, `tables`, `maps`, `structs`, `aliases`, `consts`,
and static `tables` verbatim. -/
theorem pruneSourceEnums_preserves_structure {F : Type} [DecidableEq F]
    (s : Aiur.Generic.Source F) :
    (pruneSourceEnums s).program.functions = s.program.functions ∧
    (pruneSourceEnums s).program.tables = s.program.tables ∧
    (pruneSourceEnums s).program.maps = s.program.maps ∧
    (pruneSourceEnums s).program.structs = s.program.structs ∧
    (pruneSourceEnums s).program.aliases = s.program.aliases ∧
    (pruneSourceEnums s).program.consts = s.program.consts ∧
    (pruneSourceEnums s).tables = s.tables :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Driver.pruneUnreachableEnums` always returns an order-preserving `Sublist` of `enums`. -/
theorem pruneUnreachableEnums_sublist {α : Type} (fns : List (Aiur.Generic.Function α))
    (enums : List Aiur.Generic.EnumDecl) :
    (Driver.pruneUnreachableEnums fns enums).Sublist enums := by
  unfold Driver.pruneUnreachableEnums
  dsimp only [Id.run]
  split
  · exact List.nil_sublist enums
  · exact List.filter_sublist

/-- **Subset Theorem (`S4-07`):** every `EnumDecl` retained by `Driver.pruneUnreachableEnums`
belongs to the original `enums` list. -/
theorem pruneUnreachableEnums_subset {α : Type} (fns : List (Aiur.Generic.Function α))
    (enums : List Aiur.Generic.EnumDecl) :
    ∀ e ∈ Driver.pruneUnreachableEnums fns enums, e ∈ enums :=
  fun _ he => (pruneUnreachableEnums_sublist fns enums).subset he

private theorem find?_eq_of_mem_nodup {xs : List Aiur.Generic.EnumDecl}
    (hnd : (xs.map (·.name)).Nodup) {d : Aiur.Generic.EnumDecl} (hmem : d ∈ xs) :
    xs.find? (·.name == d.name) = some d := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.find?]
    · have hne : (hd.name == d.name) = false := by
        refine beq_false_of_ne fun heq => hnd.1 ?_
        rw [heq]
        exact List.mem_map_of_mem htl
      simp only [List.find?, hne]
      exact ih hnd.2 htl

private theorem find?_mono_of_sublist_nodup {xs ys : List Aiur.Generic.EnumDecl}
    (hsub : xs.Sublist ys) (hnd : (ys.map (·.name)).Nodup)
    {nm : String} {d : Aiur.Generic.EnumDecl}
    (hfind : xs.find? (·.name == nm) = some d) :
    ys.find? (·.name == nm) = some d := by
  have hmem : d ∈ ys := hsub.subset (List.mem_of_find?_eq_some hfind)
  have hnm : d.name = nm := by simpa using List.find?_some hfind
  rw [← hnm]
  exact find?_eq_of_mem_nodup hnd hmem

theorem pruneSourceEnums_findEnum?_mono {F : Type} [DecidableEq F]
    {s : Aiur.Generic.Source F}
    (hnd : (s.program.nominals.map (·.name)).Nodup)
    {nm : String} {d : Aiur.Generic.EnumDecl}
    (hf : (pruneSourceEnums s).program.findEnum? nm = some d) :
    s.program.findEnum? nm = some d := by
  unfold Aiur.Generic.Program.findEnum? Aiur.Generic.Program.nominals at hf ⊢
  have hsub :
      ((pruneSourceEnums s).program.enums ++
        (pruneSourceEnums s).program.structs.map Aiur.Generic.StructDecl.signature).Sublist
      (s.program.enums ++ s.program.structs.map Aiur.Generic.StructDecl.signature) :=
    (pruneUnreachableEnums_sublist s.program.functions s.program.enums).append_right _
  exact find?_mono_of_sublist_nodup hsub hnd hf

theorem pruneSourceEnums_enum?_mono {F : Type} [DecidableEq F]
    {s : Aiur.Generic.Source F}
    (hnd : (s.program.nominals.map (·.name)).Nodup)
    {nm : String} {d : Aiur.EnumDecl}
    (he : (pruneSourceEnums s).program.enum? nm = some d) :
    s.program.enum? nm = some d := by
  unfold Aiur.Generic.Program.enum? at he ⊢
  cases hsym : Aiur.Generic.Instance.ofSymbol nm with
  | error e => simp [hsym, bind, Except.bind, Except.toOption] at he
  | ok key =>
    simp only [hsym, bind, Except.bind, Except.toOption] at he ⊢
    unfold Aiur.Generic.resolveEnum at he ⊢
    cases hf : (pruneSourceEnums s).program.findEnum? key.name with
    | none => simp [hf] at he
    | some decl =>
      have hf' := pruneSourceEnums_findEnum?_mono hnd hf
      rw [hf] at he
      rw [hf']
      exact he

/-- When `s.program.consts = []`, `pruneSourceEnums` leaves `world.constant` definitionally equal. -/
theorem pruneSourceEnums_constant_eq_of_noConsts {F : Type} [DecidableEq F]
    {s : Aiur.Generic.Source F} (hno : s.program.consts = []) :
    (pruneSourceEnums s).world.constant = s.world.constant := by
  funext nm t
  simp [Aiur.Generic.Source.world, Aiur.Generic.sourceWorld, pruneSourceEnums,
    Aiur.Generic.elaborateConst, Aiur.Generic.Consts.lookup, hno, bind, Except.bind]

private theorem wellFormed_mono {F A : Type}
    {e1 e2 : String → Option Aiur.EnumDecl}
    (hmono : ∀ n d, e1 n = some d → e2 n = some d)
    (v : Aiur.Value F A) (hv : Aiur.Generic.wellFormed e1 v = true) :
    Aiur.Generic.wellFormed e2 v = true := by
  cases v with
  | field _ | ptr _ _ => simp [Aiur.Generic.wellFormed]
  | tuple xs =>
    simp only [Aiur.Generic.wellFormed, List.all_map, List.all_eq_true,
      Function.comp_def, id_eq] at hv ⊢
    intro x hx
    exact wellFormed_mono hmono x (hv x hx)
  | construct n c xs =>
    simp only [Aiur.Generic.wellFormed] at hv ⊢
    cases he1 : e1 n with
    | none => simp [he1] at hv
    | some d =>
      have he2 := hmono n d he1
      simp only [he1, he2, bind, Option.bind] at hv ⊢
      cases hc : d.constructors.find? (·.name == c) with
      | none => simp [hc] at hv
      | some ctor =>
        simp only [hc, Bool.and_eq_true, decide_eq_true_eq, List.all_map, List.all_eq_true,
          Function.comp_def, id_eq] at hv ⊢
        refine ⟨hv.1, fun x hx => wellFormed_mono hmono x (hv.2 x hx)⟩
termination_by sizeOf v

private theorem hasType_mono {F A : Type}
    {e1 e2 : String → Option Aiur.EnumDecl}
    (hmono : ∀ n d, e1 n = some d → e2 n = some d)
    (t : Aiur.Ty) (v : Aiur.Value F A)
    (ht : Aiur.Generic.hasType e1 t v = true) :
    Aiur.Generic.hasType e2 t v = true := by
  simp only [Aiur.Generic.hasType, Bool.and_eq_true] at ht ⊢
  exact ⟨ht.1, wellFormed_mono hmono v ht.2⟩

private theorem evalFn_mono_world {F : Type} [Field F] [DecidableEq F]
    {w1 w2 : World F}
    (hconst : w1.constant = w2.constant)
    (hdepth : w1.constDepth = w2.constDepth)
    (hprep : ∀ nm args r, w1.prepare nm args = .ok r → w2.prepare nm args = .ok r)
    (htyped : ∀ t v, w1.typed t v = true → w2.typed t v = true)
    {nm : String} {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    (ev : EvalFn w1 nm args before result after) :
    EvalFn w2 nm args before result after := by
  have hmatch : w1.matchPattern = w2.matchPattern := by
    simp only [World.matchPattern, hconst, hdepth]
  have hsel : ∀ ts h v arms,
      SourceSemantics.selectArm w1 ts h v arms = SourceSemantics.selectArm w2 ts h v arms := by
    intro ts h v arms
    induction arms with
    | nil => rfl
    | cons a rest ih => simp only [SourceSemantics.selectArm, hmatch, ih]
  induction ev using EvalFn.rec
    (motive_1 := fun ts ls e b r a _ => EvalExpr w2 ts ls e b r a)
    (motive_2 := fun ts ls es b vs a _ => EvalArgs w2 ts ls es b vs a)
    (motive_4 := fun ts ls e b tgt r a _ => EvalExit w2 ts ls e b tgt r a)
    (motive_5 := fun ts ls es b tgt r a _ => EvalArgsExit w2 ts ls es b tgt r a) with
  | block _ ih => exact .block ih
  | blockExit _ ih => exact .blockExit ih
  | literal => exact .literal
  | var h => exact .var h
  | global lookup interp _ ih => exact .global (hconst ▸ lookup) interp ih
  | tuple _ ih => exact .tuple ih
  | array _ ih => exact .array ih
  | «repeat» _ ih => exact .repeat ih
  | index _ p ih => exact .index ih p
  | slice _ s ih => exact .slice ih s
  | builtin _ a ih => exact .builtin ih a
  | update _ u ih => exact .update ih u
  | record _ ih => exact .record ih
  | member _ p ih => exact .member ih p
  | construct _ ih => exact .construct ih
  | constructAs _ ih => exact .constructAs ih
  | project _ p ih => exact .project ih p
  | letValue _ matched _ ih1 ih2 => exact .letValue ih1 (hmatch ▸ matched) ih2
  | store _ ih => exact .store ih
  | load _ l ih => exact .load ih l
  | hint _ typed ih => exact .hint ih (htyped _ _ typed)
  | neg _ op ih => exact .neg ih op
  | binary _ _ op ih1 ih2 => exact .binary ih1 ih2 op
  | call _ _ ih1 ih2 => exact .call ih1 ih2
  | matchValue _ sel _ ih1 ih2 => exact .matchValue ih1 (hsel _ _ _ _ ▸ sel) ih2
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | intro prep _ ih => exact .intro (hprep _ _ _ prep) ih
  | returned prep _ ih => exact .returned (hprep _ _ _ prep) ih
  | exit _ ih => exact .exit ih
  | exitPayload _ ih => exact .exitPayload ih
  | fromBlock diff _ ih => exact .fromBlock diff ih
  | fromGlobal lookup interp _ ih => exact .fromGlobal (hconst ▸ lookup) interp ih
  | fromTuple _ ih => exact .fromTuple ih
  | fromArray _ ih => exact .fromArray ih
  | fromRepeat _ ih => exact .fromRepeat ih
  | fromIndex _ ih => exact .fromIndex ih
  | fromSlice _ ih => exact .fromSlice ih
  | fromBuiltin _ ih => exact .fromBuiltin ih
  | fromUpdate _ ih => exact .fromUpdate ih
  | fromRecord _ ih => exact .fromRecord ih
  | fromMember _ ih => exact .fromMember ih
  | fromConstruct _ ih => exact .fromConstruct ih
  | fromConstructAs _ ih => exact .fromConstructAs ih
  | fromProject _ ih => exact .fromProject ih
  | fromLetValue _ ih => exact .fromLetValue ih
  | letBody _ matched _ ih1 ih2 => exact .letBody ih1 (hmatch ▸ matched) ih2
  | fromStore _ ih => exact .fromStore ih
  | fromLoad _ ih => exact .fromLoad ih
  | fromHint _ ih => exact .fromHint ih
  | fromNeg _ ih => exact .fromNeg ih
  | binaryLeft _ ih => exact .binaryLeft ih
  | binaryRight _ _ ih1 ih2 => exact .binaryRight ih1 ih2
  | fromCall _ ih => exact .fromCall ih
  | fromMatchValue _ ih => exact .fromMatchValue ih
  | matchBody _ sel _ ih1 ih2 => exact .matchBody ih1 (hsel _ _ _ _ ▸ sel) ih2
  | head _ ih => exact .head ih
  | tail _ _ ih1 ih2 => exact .tail ih1 ih2

/-- **Unconditional Backward Soundness of `Driver.pruneUnreachableEnums` (`S4-07`):**
Any `EvalFn` derivation in the enum-pruned source transfers unconditionally back to the original
source `s` whenever `s.program.nominals` has unique names and `world.constant` agrees. -/
theorem pruneUnreachableEnums_source_evalFn_backward {F : Type} [Field F] [DecidableEq F]
    (s : Aiur.Generic.Source F)
    (hnd : (s.program.nominals.map (·.name)).Nodup)
    (hconst : (pruneSourceEnums s).world.constant = s.world.constant)
    {nm : String} {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    (ev : EvalFn (pruneSourceEnums s).world nm args before result after) :
    EvalFn s.world nm args before result after := by
  have hemono : ∀ n d, (pruneSourceEnums s).program.enum? n = some d → s.program.enum? n = some d :=
    fun _ _ h => pruneSourceEnums_enum?_mono hnd h
  refine evalFn_mono_world hconst rfl ?_ (fun t v ht => hasType_mono hemono t v ht) ev
  intro n xs r hp
  simp only [Aiur.Generic.Source.world, Aiur.Generic.sourceWorld] at hp ⊢
  have hsf : (pruneSourceEnums s).program.sourceFunction? n = s.program.sourceFunction? n := rfl
  rw [hsf] at hp
  cases hfn : s.program.sourceFunction? n with
  | none =>
    rw [hfn] at hp
    simpa [pruneSourceEnums] using hp
  | some sf =>
    rw [hfn] at hp
    dsimp only at hp ⊢
    unfold Aiur.Generic.SourceFunction.prepare at hp ⊢
    split at hp
    · rename_i hcond
      have hcond' : sf.params.map Prod.snd = xs.map Value.type ∧
          (xs.map (Aiur.Generic.wellFormed s.program.enum?)).all id = true := by
        refine ⟨hcond.1, ?_⟩
        have hall := hcond.2
        simp only [List.all_map, List.all_eq_true, Function.comp_def, id_eq] at hall ⊢
        intro x hx
        exact wellFormed_mono hemono x (hall x hx)
      simp only [hcond']
      exact hp
    · cases hp

/-- Whether every enum name referenced by core type `t` (ignoring opaque pointer targets,
matching `Aiur.Generic.wellFormed`) resolves under `lookup`. -/
def enumKnown (lookup : String → Option Aiur.EnumDecl) : Aiur.Ty → Bool
  | .field | .ptr _ => true
  | .tuple ts => (ts.map (enumKnown lookup)).all id
  | .enum n => (lookup n).isSome
termination_by t => sizeOf t

/-- Closure of a resolved enum table: every constructor field type of every resolved enum
only references enums that also resolve in `lookup`. -/
def enumLookupClosed (lookup : String → Option Aiur.EnumDecl) : Prop :=
  ∀ n d, lookup n = some d → ∀ c ∈ d.constructors, ∀ t ∈ c.fields, enumKnown lookup t = true

private theorem wellFormed_eq_of_mono_closed {F A : Type}
    {e1 e2 : String → Option Aiur.EnumDecl}
    (hmono : ∀ n d, e1 n = some d → e2 n = some d)
    (hclosed : enumLookupClosed e1)
    (v : Aiur.Value F A) (hk : enumKnown e1 v.type = true) :
    Aiur.Generic.wellFormed e1 v = Aiur.Generic.wellFormed e2 v := by
  cases v with
  | field _ | ptr _ _ => simp [Aiur.Generic.wellFormed]
  | tuple xs =>
    simp only [Value.type, enumKnown, List.all_map, List.all_eq_true,
      Function.comp_def, id_eq] at hk
    simp only [Aiur.Generic.wellFormed]
    congr 1
    apply List.map_congr_left
    intro x hx
    exact wellFormed_eq_of_mono_closed hmono hclosed x (hk x hx)
  | construct n c xs =>
    simp only [Value.type, enumKnown] at hk
    cases he1 : e1 n with
    | none => simp [he1] at hk
    | some d =>
      have he2 := hmono n d he1
      simp only [Aiur.Generic.wellFormed, he1, he2, bind, Option.bind]
      cases hc : d.constructors.find? (·.name == c) with
      | none => rfl
      | some ctor =>
        by_cases hty : xs.map Value.type = ctor.fields
        · simp only [hty, decide_true, Bool.true_and]
          congr 1
          apply List.map_congr_left
          intro x hx
          apply wellFormed_eq_of_mono_closed hmono hclosed x
          apply hclosed n d he1 ctor (List.mem_of_find?_eq_some hc)
          rw [← hty]
          exact List.mem_map_of_mem hx
        · simp [hty]
termination_by sizeOf v

private theorem hasType_eq_of_mono_closed {F A : Type}
    {e1 e2 : String → Option Aiur.EnumDecl}
    (hmono : ∀ n d, e1 n = some d → e2 n = some d)
    (hclosed : enumLookupClosed e1)
    (t : Aiur.Ty) (hk : enumKnown e1 t = true) (v : Aiur.Value F A) :
    Aiur.Generic.hasType e1 t v = Aiur.Generic.hasType e2 t v := by
  by_cases hty : v.type = t
  · simp [Aiur.Generic.hasType, hty,
      wellFormed_eq_of_mono_closed hmono hclosed v (hty ▸ hk)]
  · simp [Aiur.Generic.hasType, hty]

private theorem all_wellFormed_eq_of_params_known {F : Type}
    {e1 e2 : String → Option Aiur.EnumDecl}
    (hmono : ∀ n d, e1 n = some d → e2 n = some d)
    (hclosed : enumLookupClosed e1)
    {ps : List (String × Aiur.Ty)} {xs : List (SourceValue F)}
    (hknown : ∀ p ∈ ps, enumKnown e1 p.2 = true)
    (htys : ps.map Prod.snd = xs.map Value.type) :
    (xs.map (Aiur.Generic.wellFormed e1)).all id =
      (xs.map (Aiur.Generic.wellFormed e2)).all id := by
  congr 1
  apply List.map_congr_left
  intro x hx
  have hmemTy : x.type ∈ ps.map Prod.snd := by
    rw [htys]
    exact List.mem_map_of_mem hx
  obtain ⟨p, hp, hpt⟩ := List.mem_map.mp hmemTy
  exact wellFormed_eq_of_mono_closed hmono hclosed x (hpt ▸ hknown p hp)

/-- **Full Bidirectional `EvalFn` Equivalence for `Driver.pruneUnreachableEnums` (`S4-07`):**
On any closed set of reachable function names `names` whose parameter types, hint types, and
referenced enum constructor fields are retained in `pruneSourceEnums s`, `EvalFn` over the
enum-pruned source is logically equivalent (`↔`) to `EvalFn` over the original source `s`. -/
theorem pruneUnreachableEnums_source_evalFn_eq {F : Type} [Field F] [DecidableEq F]
    (s : Aiur.Generic.Source F) (names : List String)
    (hnd : (s.program.nominals.map (·.name)).Nodup)
    (hconst : (pruneSourceEnums s).world.constant = s.world.constant)
    (hclosed : enumLookupClosed (pruneSourceEnums s).program.enum?)
    (hparams : ∀ n ∈ names, ∀ sf, s.program.sourceFunction? n = some sf →
      ∀ p ∈ sf.params, enumKnown (pruneSourceEnums s).program.enum? p.2 = true)
    (hscope : ∀ n ∈ names, ∀ args types locals body,
      s.world.prepare n args = .ok (types, locals, body) →
      inScope names (enumKnown (pruneSourceEnums s).program.enum?) types body = true)
    {nm : String} (hnm : nm ∈ names)
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F} :
    EvalFn (pruneSourceEnums s).world nm args before result after ↔
      EvalFn s.world nm args before result after := by
  have hemono : ∀ n d, (pruneSourceEnums s).program.enum? n = some d → s.program.enum? n = some d :=
    fun _ _ h => pruneSourceEnums_enum?_mono hnd h
  have hagree : Agreement s.world (pruneSourceEnums s).world names
      (enumKnown (pruneSourceEnums s).program.enum?) :=
    { constants := hconst.symm
      constDepth := rfl
      prepare := fun n hn xs types locals body => by
        simp only [Aiur.Generic.Source.world, Aiur.Generic.sourceWorld]
        have hsf : (pruneSourceEnums s).program.sourceFunction? n = s.program.sourceFunction? n := rfl
        rw [hsf]
        cases hfn : s.program.sourceFunction? n with
        | none =>
          simp only [pruneSourceEnums]
        | some sf =>
          unfold Aiur.Generic.SourceFunction.prepare
          by_cases htys : sf.params.map Prod.snd = xs.map Value.type
          · have hwf := all_wellFormed_eq_of_params_known hemono hclosed
              (hparams n hn sf hfn) htys
            simp only [htys, hwf, true_and]
          · simp only [htys, false_and, ↓reduceIte]
      hint := fun t ht v => by
        simp only [Aiur.Generic.Source.world, Aiur.Generic.sourceWorld]
        rw [hasType_eq_of_mono_closed hemono hclosed t ht v]
      closed := hscope }
  exact (evalFn_iff hagree hnm).symm

end PruneUnreachableEnums

/-! ## Section 5: Standard Axiom Fences -/

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.u32WorldSpecBounded_of_certifiedCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms u32WorldSpecBounded_of_certifiedCheck

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.u32WorldSpecBounded_unfusedWorld_of_certifiedCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms u32WorldSpecBounded_unfusedWorld_of_certifiedCheck

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.u32WorldSpecBounded_unfusedWorldExcept_of_certifiedCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms u32WorldSpecBounded_unfusedWorldExcept_of_certifiedCheck

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.checkNoUncertifiedPasses_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms checkNoUncertifiedPasses_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.typed_circuit_sound_big_firChain_inlineFuse_of_check_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_firChain_inlineFuse_of_check_goldilocks

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.typed_circuit_sound_big_firChain_inlineFuse_except_of_check_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_firChain_inlineFuse_except_of_check_goldilocks

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.typed_circuit_sound_big_firChain_inlineFuse_of_check_and_checkReflEq_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_firChain_inlineFuse_of_check_and_checkReflEq_goldilocks

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.typed_circuit_sound_big_firChain_inlineFuse_except_of_check_and_checkReflEq_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typed_circuit_sound_big_firChain_inlineFuse_except_of_check_and_checkReflEq_goldilocks

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.typedWorldReportOfSource_u64_pins_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typedWorldReportOfSource_u64_pins_all

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.typedWorldReportOfSource_u64_extraContracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms typedWorldReportOfSource_u64_extraContracts

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.pruneUnreachableEnums_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pruneUnreachableEnums_subset

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.pruneUnreachableEnums_source_evalFn_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pruneUnreachableEnums_source_evalFn_backward

/-- info: 'IxCC.AiurBackend.CertifiedBuildBridges.pruneUnreachableEnums_source_evalFn_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pruneUnreachableEnums_source_evalFn_eq

end IxCC.AiurBackend.CertifiedBuildBridges
