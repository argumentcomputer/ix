import IxCCAiur.CertifiedBuild
import IxCCAiur.BigNatClaim
import IxCCAiur.SourceForward
import IxCCAiur.Compose

/-! # Driver-Level Soundness & Completeness from `GeneralCertifiedHyps` (`IxCCAiur.GeneralDriverSound`)

Closes finding `B-4`: connects the decidable general certified-build gate
`(CertifiedBuild.evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled).mandatoryOk = true`
(via `CertifiedBuild.generalCertifiedChecks_implies_hyps`) directly to:

1. **Direct `BigNatClaim.big_accepted_nat` backward soundness** (`generalCertified_big_accepted_nat`,
   `generalCertified_big_accepted_nat_exists`) and **full `FirChain` + `BigNatChainBridge` backward
   soundness** (`generalCertified_big_accepted_nat_firChain`,
   `generalCertified_fieldNat_accepted_firChain`):
   from an accepted Goldilocks grouped trace / `AcceptedInRom` back to the checked source program
   `fr.levels.src`, discharging `FirChain`, `BigLoweredWorld`, `bigCoreProgram`, `exportParamsOk`,
   `BigPtrEqClockBudgetRelative` (`activePtrEqSlope`/`activePtrEqSlack`), `emptyBindings`,
   `checkP4Root`, and `Progress.NeverStuck` directly from the gate.
2. **Grounded backward correctness to Lean/`IxCK` kernel meaning** (`generalCertified_big_accepted_grounded_nat`,
   `_VSet`, `_defEq_eq`, `generalCertified_big_accepted_grounded_nat_firChain`, `_VSet`, `_defEq_eq`,
   `generalCertified_fieldNat_accepted_grounded_nat_firChain`, `_VSet`, plus byte-level
   `Driver.frontGrounded` / `Driver.frontAutoGrounded` specializations):
   composes the general certified gate with `CertifiedBuild.groundCheckFront fr = .ok (target, abi)`
   (`abi.result = .nat`), automatically discharging `Progress.checkShapeCanonNat` (ruling out the
   enum branch of `GeneralCertifiedHyps.shapeCanonSpec` via `GroundCompose.resTy_enum_of_enumRootCanonOk`)
   and needing **zero** `Recheck.FrontTableRefines` hypothesis because `IxCC.Correct.groundCheck`
   grounds `fr.levels.src` directly against `fr.input.kernel.acc.env`.
3. **End-to-end Sq1 → Sq5 forward completeness** (`generalCertified_forward_sq1_to_sq5`, `_VSet`,
   `_unbounded`, `_unbounded_VSet`, `_checkRunSub`):
   connects `(evaluateGeneralCertifiedChecks ...).mandatoryOk = true` and
   `CertifiedBuild.groundCheckFront fr = .ok (target, abi)` to
   `SourceForward.ix_to_aiur_forward_sq1_to_sq5` (discharging Goldilocks `FieldCompatible64`,
   `groundCheck`, `exportParamsOk`, `fuelPlan.get? g = none`, and `l.firWork = l.firBase`).

Every headline theorem is axiom-pinned via `#guard_msgs (whitespace := lax) in #print axioms` to
strictly `[propext, Classical.choice, Quot.sound]`. Zero `sorry`, zero `admit`, zero custom axioms,
zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.GeneralDriverSound

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower (qualified funName entryName natLimit)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedGadgets (fieldCompatible64_goldilocks)
open IxCC.AiurBackend.TypedBackward (exportParamsOk)
open IxCC.AiurBackend.Claim (G Accepted vals_of_fields val_natCast_lt obs_nat)
open IxCC.AiurBackend.Progress
  (checkShape checkShapeCanonNat checkShape_of_checkShapeCanonNat
   checkShape_of_checkShapeCanonEnum enumRootCanonOk_of_checkShapeCanonEnum
   canonNat_of_checkShapeCanonNat)
open IxCC.AiurBackend.BigNatLower (BigNatPlan retBigRep lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof (BigLoweredWorld BTVR bigFast)
open IxCC.AiurBackend.BigNatChainBridge
  (BigBoundSoundRelative decodedTraceROM romValDepthBound groupedCircuitDepth
   typed_circuit_sound_big_bound_firChain_relative_goldilocks)
open IxCC.AiurBackend.FirPassCompose (FirChain FirChainExact firChain_exports_getElem?)
open IxCC.AiurBackend.BigNatClaim
  (BigNatResult AcceptedInRom decodedTraceROM_valid retBigRep_eq_bigNat_of_exportIsBigNat
   retBigRep_eq_base_of_getD_false result_bigNat_rom result_big_fieldNat
   big_accepted_nat big_accepted_nat_exists
   big_accepted_grounded_nat big_accepted_grounded_nat_VSet big_accepted_grounded_nat_defEq_eq)
open IxCC.AiurBackend.GroundCompose
  (GroundedFrontWitness StrongModelDenotesEqVSet groundedFrontWitness_of_checks
   groundCheck_spec natBasis_of_grounded exactDeclared_of_arity
   closedExpr_mkAppN_const_lits acceptedEnv_strongModel resTy_enum_of_enumRootCanonOk)
open IxCC.AiurBackend.CertifiedBuild
  (GeneralCertifiedHyps evaluateGeneralCertifiedChecks generalCertifiedChecks_implies_hyps
   groundCheckFront groundCheckFront_spec
   activePtrEqSlope activePtrEqSlack bigLoweredWorld_of_checkUnfused)
open IxCC.AiurBackend.SourceForward
  (LinkedSourceCompat BoundFnFwdSpec boundQualifiedNames
   ix_to_aiur_forward_sq1_to_sq5 ix_to_aiur_forward_sq1_to_sq5_VSet
   ix_to_aiur_forward_sq1_to_sq5_unbounded ix_to_aiur_forward_sq1_to_sq5_unbounded_VSet
   ix_to_aiur_forward_sq1_to_sq5_checkRunSub)
open IxCC.AiurBackend.BigNatForward (BigNatForwardWorld BigNatForwardDom)
open IxCC.AiurBackend.LinkPasses (certifiedLinkFns checkRunSub)

universe u w

/-! ## 1. Gate Extraction & Grounding Discharge Helpers -/

/-- `CertifiedBuild.firView` (production, `Denotes`-free) is equal to `GroundCompose.firView`. -/
theorem firView_eq_groundCompose (src : Src.Program) :
    CertifiedBuild.firView src = GroundCompose.firView src := by
  funext o
  cases o with
  | none => rfl
  | some v =>
    cases v with
    | nat _ | word _ | bytes _ | arr _ => rfl
    | ctor _ xs =>
      cases xs with
      | nil => rfl
      | cons _ _ => rfl

/-- Extract a `Progress.checkShape` witness at root 0 directly from `GeneralCertifiedHyps`
(covering both the `Nat` and `Enum` branches of `shapeCanonSpec`). -/
theorem checkShape_of_generalHyps {l : Driver.TypedLinked} {fr : Driver.Front}
    {arity fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    (hyps : GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled) :
    ∃ addr root,
      fr.levels.src.roots[0]? = some (addr, root) ∧
      checkShape fr.levels.src (IxCC.SrcShape.Produce.produce fr.levels.src root) 0 arity = true := by
  obtain ⟨addr, root, hroot0, hcanon⟩ := hyps.shapeCanonSpec
  refine ⟨addr, root, hroot0, ?_⟩
  rcases hcanon with hNat | ⟨D, hEnum⟩
  · exact checkShape_of_checkShapeCanonNat hNat
  · exact checkShape_of_checkShapeCanonEnum hEnum

/-- Automatic discharge of `Progress.checkShapeCanonNat` from `GeneralCertifiedHyps` and a
successful `IxCC.Correct.groundCheck` with `abi.result = .nat`: the enum branch of
`hyps.shapeCanonSpec` forces `Correct.resTy = some (.enum D)` (contradicting `ResultOk` at
`abi.result = .nat`). -/
theorem checkShapeCanonNat_of_generalHyps_groundCheck {l : Driver.TypedLinked} {fr : Driver.Front}
    {arity fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    (hyps : GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled)
    {view : Correct.View} {target : Ixon.Address} {abi : Correct.Abi}
    (hg : Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked
      fr.cert.relevance view target = .ok abi)
    (hnat : abi.result = .nat) :
    ∃ root : Src.CId,
      fr.levels.src.roots.head? = some (target, root) ∧
      checkShapeCanonNat fr.levels.src
        (IxCC.SrcShape.Produce.produce fr.levels.src root) 0 arity = true := by
  obtain ⟨root, res, hroot, hres, -, -, -, hResOk⟩ := groundCheck_spec hg
  obtain ⟨addr', c, hroot0, hcanon⟩ := hyps.shapeCanonSpec
  have hroot0' : fr.levels.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  rw [hroot0'] at hroot0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hroot0)
  rcases hcanon with hNat | ⟨D, hEnum⟩
  · exact ⟨root, hroot, hNat⟩
  · have hResEnum : Correct.resTy fr.levels.src root = some (.enum D) :=
      resTy_enum_of_enumRootCanonOk hroot0' (enumRootCanonOk_of_checkShapeCanonEnum hEnum)
    rw [hResEnum, Option.some.injEq] at hres
    subst hres
    obtain ⟨_, hEq, -⟩ := hResOk
    rw [hnat] at hEq
    cases hEq

/-- Construct `BigNatWholeProof.BigLoweredWorld` for `l.prepared.environment.source.world`
directly from `GeneralCertifiedHyps` and `lowerProgramWithBigNat`. -/
theorem bigLoweredWorld_of_generalHyps {l : Driver.TypedLinked} {fr : Driver.Front}
    {arity fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    (hyps : GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled)
    {lpRaw : LoweredProgram}
    (hRaw : l.loweredRaw? = some lpRaw)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (lpRaw, l.bigNatPlan)) :
    BigLoweredWorld l.firWork l.lowered.cert l.resolvedSched lpRaw l.bigNatPlan
      l.prepared.environment.source.world l.boundFunIds := by
  obtain ⟨lpRaw', hRaw', hUnf⟩ := hyps.unfusedBigLoweredWorld
  rw [hRaw, Option.some.injEq] at hRaw'
  subst hRaw'
  exact bigLoweredWorld_of_checkUnfused fieldCompatible64_goldilocks hlow
    l.prepared.environment.source hUnf

/-- Extract root 0's `Fir.FunId` export and `fuelPlan.get? f = none` from `GeneralCertifiedHyps`. -/
theorem generalHyps_root_export_and_plan {l : Driver.TypedLinked} {fr : Driver.Front}
    {arity fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    (hyps : GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled) :
    ∃ f : Fir.FunId,
      fr.levels.fir.exports[0]? = some f ∧
      l.firWork.exports[0]? = some f ∧
      f ∈ fr.levels.fir.exports ∧
      l.fuelErase.plan.get? f = none := by
  obtain ⟨f, _, hexpIn, hfMem, _, _, hplan⟩ := hyps.rootInfo
  have hexp0 : fr.levels.fir.exports[0]? = some f := by
    rw [hyps.frontFirEq]; exact hexpIn
  have hexp4 : l.firWork.exports[0]? = some f := by
    rw [hyps.constFoldEq]
    exact (firChain_exports_getElem? hyps.firChain 0).trans hexpIn
  exact ⟨f, hexp0, hexp4, by rw [hyps.frontFirEq]; exact hfMem, hplan⟩

/-! ## 2. Direct `BigNatClaim.big_accepted_nat` Bridges (`B-4`) -/

/-- **Direct bridge from `evaluateGeneralCertifiedChecks` to `BigNatClaim.big_accepted_nat`:**
when the general certified gate passes (`mandatoryOk = true`) with `l.firWork = fr.levels.fir`
and `lowerProgramWithBigNat` produces `(l.lowered, l.bigNatPlan)`, discharges `bigCoreProgram`,
`exportParamsOk`, `checkTypedWorld`, `checkKernelPrimWorld`, root 0 export, and `checkShape`
automatically from the gate and concludes escape-free arbitrary-precision `BigNat` soundness. -/
theorem generalCertified_big_accepted_nat {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hNoFirPass : l.firWork = fr.levels.fir)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (l.lowered, l.bigNatPlan))
    (hbig : l.lowered.exportIsBigNat[0]? = some true)
    (acc : AcceptedInRom l.prepared 0 rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result)
    (hcov : fr.levels.Covered fr.cert (0, as.map ZMod.val)) :
    ∃ k v, Sem.Lang.run (⟨fr.levels.src, fr.levels.checked⟩ : CheckedProgram) (0, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat r.toNat) := by
  have hyps := generalCertifiedChecks_implies_hyps l fr as.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨g0, _, hexp0, _⟩ := hyps.rootExport
  obtain ⟨_, _, _, hshape⟩ := checkShape_of_generalHyps hyps
  have hbc : BigNatWholeProof.bigCoreProgram fr.levels.fir l.lowered.cert l.bigNatPlan = true := by
    rw [← hNoFirPass]; exact hyps.bigCore
  have hexpOk : exportParamsOk fr.levels.fir l.lowered.cert = true := by
    rw [← hNoFirPass]; exact hyps.exportParams
  have hlow' : lowerProgramWithBigNat fr.levels.fir l.lowered.cert l.resolvedSched true profileRows =
      .ok (l.lowered, l.bigNatPlan) := by
    rw [← hNoFirPass]; exact hlow
  exact big_accepted_nat hf hbc hexpOk hlow' l.prepared hyps.typedWorld hyps.kernelPrimWorld
    hexp0 hbig acc hrom hcov hshape

/-- **Existential `Claim.Accepted` bridge from `evaluateGeneralCertifiedChecks` to
`BigNatClaim.big_accepted_nat_exists`.** -/
theorem generalCertified_big_accepted_nat_exists {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {as : List G} {result : Aiur.Value G}
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hNoFirPass : l.firWork = fr.levels.fir)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (l.lowered, l.bigNatPlan))
    (hbig : l.lowered.exportIsBigNat[0]? = some true)
    (acc : Accepted l.prepared 0 (as.map Value.field) result)
    (hcov : fr.levels.Covered fr.cert (0, as.map ZMod.val)) :
    ∃ (r : BigNatResult) (rom : Aiur.ROM G) (heap : Heap G) (value : SourceValue G),
      rom.Valid ∧
      r.Decodes rom heap value result ∧
      ∃ k v, Sem.Lang.run (⟨fr.levels.src, fr.levels.checked⟩ : CheckedProgram) (0, as.map ZMod.val) k = .ok v ∧
        Sem.Lang.obs (S := CheckedProgram) v = some (.nat r.toNat) := by
  have hyps := generalCertifiedChecks_implies_hyps l fr as.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨g0, _, hexp0, _⟩ := hyps.rootExport
  obtain ⟨_, _, _, hshape⟩ := checkShape_of_generalHyps hyps
  have hbc : BigNatWholeProof.bigCoreProgram fr.levels.fir l.lowered.cert l.bigNatPlan = true := by
    rw [← hNoFirPass]; exact hyps.bigCore
  have hexpOk : exportParamsOk fr.levels.fir l.lowered.cert = true := by
    rw [← hNoFirPass]; exact hyps.exportParams
  have hlow' : lowerProgramWithBigNat fr.levels.fir l.lowered.cert l.resolvedSched true profileRows =
      .ok (l.lowered, l.bigNatPlan) := by
    rw [← hNoFirPass]; exact hlow
  exact big_accepted_nat_exists hf hbc hexpOk hlow' l.prepared hyps.typedWorld hyps.kernelPrimWorld
    hexp0 hbig acc hcov hshape

/-! ## 3. Full `FirChain` Driver-Level Backward Soundness (`BigNat` & Unboxed Field-`Nat`) -/

/-- **Full `FirChain` driver-level arbitrary-precision `BigNat` backward soundness (`B-4`):**
connects `(evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true`
directly through `FirPassCompose.FirChain`, `BigNatChainBridge`, `Recheck.runFir`, and
`Progress.NeverStuck` for an accepted Goldilocks grouped trace, discharging `FirChain`,
`BigLoweredWorld`, `bigCoreProgram`, `exportParamsOk`, `BigPtrEqClockBudgetRelative`,
`emptyBindings`, root 0 export/fuel plan, and `NeverStuck` automatically from the gate! -/
theorem generalCertified_big_accepted_nat_firChain {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {lpRaw : LoweredProgram} {bindings : List (Fir.FunId × String)}
    {id : String → Except String Nat}
    {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hRaw : l.loweredRaw? = some lpRaw)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (lpRaw, l.bigNatPlan))
    (hbig : lpRaw.exportIsBigNat[0]? = some true)
    (hBindIds : bindings.map Prod.fst = l.boundFunIds)
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan l.prepared.environment.source.world
        g chip bindSlope bindSlack)
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              romValDepthBound (decodedTraceROM compiled rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin)
    (hrom : r.RepresentsRom (decodedTraceROM compiled rom) result)
    (hcov : fr.levels.Covered fr.cert (0, as.map ZMod.val)) :
    ∃ k vSrc,
      Sem.Lang.run (⟨fr.levels.src, fr.levels.checked⟩ : CheckedProgram) (0, as.map ZMod.val) k = .ok vSrc ∧
      Sem.Lang.obs (S := CheckedProgram) vSrc = some (.nat r.toNat) := by
  have hyps := generalCertifiedChecks_implies_hyps l fr as.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨f, hexp0, hexp4, hfMem, hplan⟩ := generalHyps_root_export_and_plan hyps
  have hc : FirChain fr.levels.fir l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf := by
    rw [hyps.frontFirEq, hyps.constFoldEq]
    exact hyps.firChain
  have lw : BigLoweredWorld l.firWork l.lowered.cert l.resolvedSched lpRaw l.bigNatPlan
      l.prepared.environment.source.world (bindings.map Prod.fst) := by
    rw [hBindIds]
    exact bigLoweredWorld_of_generalHyps hyps hRaw hlow
  have hEmpty : l.bigNatPlan.isEmpty = true → bindings = [] := fun hE => by
    have hMap := hyps.emptyBindings hE
    rw [← hBindIds] at hMap
    exact List.map_eq_nil_iff.mp hMap
  obtain ⟨value, heap, ns, k, v4, v0, hns, hargs, _, _, _, hbtvr, hrep, h0, hrel, _, _⟩ :=
    typed_circuit_sound_big_bound_firChain_relative_goldilocks hc l.prepared lw hyps.bigCore
      hyps.exportParams compiled physical certified bits groupPlan activated selected hname
      hexp4 hplan hfMem valid signed rooted outside hrows checked arguments decoded
      hyps.ptrEqClockBudget hBound hEmpty hfuel
  rw [retBigRep_eq_bigNat_of_exportIsBigNat hlow hexp4 hbig] at hbtvr
  have hvalid : (decodedTraceROM compiled rom).Valid := decodedTraceROM_valid compiled valid
  obtain ⟨rfl, hobsNat, _⟩ :=
    result_bigNat_rom fieldCompatible64_goldilocks.toFieldCompatible hvalid hbtvr hrep hrom
  have hv0 : v0 = .lit (.nat r.toNat) := hrel.eq_of_lit
  subst hv0
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  have hrun0 : Fir.run fr.levels.fir k f (ns.map fun n => .lit (.nat n)) = .ok (.lit (.nat r.toNat)) := by
    rw [IxCC.Fir.run_eq]; exact h0
  rw [hvals] at hcov ⊢
  have hp : Compose.NeverStuck ⟨fr.levels.src, fr.levels.checked⟩ (0, ns) :=
    hyps.neverStuck ns (by rw [← hvals, List.length_map])
  obtain ⟨kSrc, vSrc, hrun, hobs⟩ := Compose.source_of_fir_run_of_neverStuck hf hexp0 hrun0 hcov hp
  exact ⟨kSrc, vSrc, hrun, Eq.trans hobs hobsNat⟩

/-- **Full `FirChain` driver-level unboxed field-`Nat` backward soundness (`B-4`):**
handles the common non-`BigNat` field-represented `Nat` return case (`lpRaw.exportIsBigNat.getD 0 false = false`,
`lpRaw.exportReps[0]? = some retR`, `retR.isFieldNat = true`, output `.field y`) directly from
`(evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true`. -/
theorem generalCertified_fieldNat_accepted_firChain {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {lpRaw : LoweredProgram} {bindings : List (Fir.FunId × String)}
    {id : String → Except String Nat}
    {retR : Rep} {as : List G} {y : G}
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hRaw : l.loweredRaw? = some lpRaw)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (lpRaw, l.bigNatPlan))
    (hnotBig : lpRaw.exportIsBigNat.getD 0 false = false)
    (hret : lpRaw.exportReps[0]? = some retR)
    (hfn : retR.isFieldNat = true)
    (hBindIds : bindings.map Prod.fst = l.boundFunIds)
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan l.prepared.environment.source.world
        g chip bindSlope bindSlack)
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              romValDepthBound (decodedTraceROM compiled rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin)
    (hcov : fr.levels.Covered fr.cert (0, as.map ZMod.val)) :
    y.val < natLimit ∧
      ∃ k vSrc,
        Sem.Lang.run (⟨fr.levels.src, fr.levels.checked⟩ : CheckedProgram) (0, as.map ZMod.val) k = .ok vSrc ∧
        Sem.Lang.obs (S := CheckedProgram) vSrc = some (.nat y.val) := by
  have hyps := generalCertifiedChecks_implies_hyps l fr as.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨f, hexp0, hexp4, hfMem, hplan⟩ := generalHyps_root_export_and_plan hyps
  have hc : FirChain fr.levels.fir l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf := by
    rw [hyps.frontFirEq, hyps.constFoldEq]
    exact hyps.firChain
  have lw : BigLoweredWorld l.firWork l.lowered.cert l.resolvedSched lpRaw l.bigNatPlan
      l.prepared.environment.source.world (bindings.map Prod.fst) := by
    rw [hBindIds]
    exact bigLoweredWorld_of_generalHyps hyps hRaw hlow
  have hEmpty : l.bigNatPlan.isEmpty = true → bindings = [] := fun hE => by
    have hMap := hyps.emptyBindings hE
    rw [← hBindIds] at hMap
    exact List.map_eq_nil_iff.mp hMap
  obtain ⟨value, heap, ns, k, v4, v0, hns, hargs, _, _, hrepGet, hbtvr, hrep, h0, hrel, _, _⟩ :=
    typed_circuit_sound_big_bound_firChain_relative_goldilocks hc l.prepared lw hyps.bigCore
      hyps.exportParams compiled physical certified bits groupPlan activated selected hname
      hexp4 hplan hfMem valid signed rooted outside hrows checked arguments decoded
      hyps.ptrEqClockBudget hBound hEmpty hfuel
  rw [retBigRep_eq_base_of_getD_false hlow hexp4 hnotBig hrepGet hret] at hbtvr
  obtain ⟨n, hltN, rfl, hyEq⟩ := result_big_fieldNat hfn hbtvr hrep
  have hval : y.val = n := by rw [← hyEq]; exact val_natCast_lt hltN
  have hv0 : v0 = .lit (.nat n) := hrel.eq_of_lit
  subst hv0
  have hvals : as.map ZMod.val = ns := vals_of_fields hns hargs
  have hrun0 : Fir.run fr.levels.fir k f (ns.map fun n => .lit (.nat n)) = .ok (.lit (.nat n)) := by
    rw [IxCC.Fir.run_eq]; exact h0
  rw [hvals] at hcov ⊢
  have hp : Compose.NeverStuck ⟨fr.levels.src, fr.levels.checked⟩ (0, ns) :=
    hyps.neverStuck ns (by rw [← hvals, List.length_map])
  obtain ⟨kSrc, vSrc, hrun, hobs⟩ := Compose.source_of_fir_run_of_neverStuck hf hexp0 hrun0 hcov hp
  exact ⟨by rw [hval]; exact hltN, kSrc, vSrc, hrun, by rw [hval]; exact Eq.trans hobs (obs_nat n)⟩

/-! ## 4. Grounded Correctness to Lean/`IxCK` Kernel Meaning (`B-4` + `B-3`) -/

/-- **Direct bridge from `evaluateGeneralCertifiedChecks` + `groundCheckFront` to
`BigNatClaim.big_accepted_grounded_nat`:**
zero separate `checkShapeCanonNat`, `hroot`, or `FrontTableRefines` hypotheses needed! -/
theorem generalCertified_big_accepted_grounded_nat {limits : Ix.Kernel.Admission.Limits}
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {target : Ixon.Address} {abi : Correct.Abi}
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hacc : Src.KernelFront.accept fr.input.env limits = .ok fr.input.kernel.acc)
    (hrd : Src.KernelFront.Reading.build fr.input.kernel.acc fr.input.program = .ok fr.input.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance fr.cfg fr.input fr.cert.table fr.cert.relevance = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hNoFirPass : l.firWork = fr.levels.fir)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (l.lowered, l.bigNatPlan))
    (hbig : l.lowered.exportIsBigNat[0]? = some true)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hlen : as.length = abi.arity)
    (acc : AcceptedInRom l.prepared 0 rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result) :
    ∃ root : Src.CId,
      fr.levels.src.roots.head? = some (target, root) ∧
      GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd root) ∧
      Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE r.toNat) := by
  have hyps := generalCertifiedChecks_implies_hyps l fr as.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨g0, _, hexp0, _⟩ := hyps.rootExport
  obtain ⟨root, hroot, hg⟩ := groundCheckFront_spec hgc
  obtain ⟨root', hroot', hshape⟩ := checkShapeCanonNat_of_generalHyps_groundCheck hyps hg hnat
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst root'
  have hbc : BigNatWholeProof.bigCoreProgram fr.levels.fir l.lowered.cert l.bigNatPlan = true := by
    rw [← hNoFirPass]; exact hyps.bigCore
  have hexpOk : exportParamsOk fr.levels.fir l.lowered.cert = true := by
    rw [← hNoFirPass]; exact hyps.exportParams
  have hlow' : lowerProgramWithBigNat fr.levels.fir l.lowered.cert l.resolvedSched true profileRows =
      .ok (l.lowered, l.bigNatPlan) := by
    rw [← hNoFirPass]; exact hlow
  obtain ⟨hwit, hkey, hsame⟩ :=
    big_accepted_grounded_nat.{w} hacc hrd hcanonRel hf hbc hexpOk hlow' l.prepared
      hyps.typedWorld hyps.kernelPrimWorld hexp0 hbig hg hroot hlen acc hrom hshape
  exact ⟨root, hroot, hwit, hkey, hsame⟩

/-- Concrete `Ix.Kernel.VSet.{u}` bridge from `evaluateGeneralCertifiedChecks` + `groundCheckFront`
to `BigNatClaim.big_accepted_grounded_nat_VSet`. -/
theorem generalCertified_big_accepted_grounded_nat_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {limits : Ix.Kernel.Admission.Limits}
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {target : Ixon.Address} {abi : Correct.Abi}
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hacc : Src.KernelFront.accept fr.input.env limits = .ok fr.input.kernel.acc)
    (hrd : Src.KernelFront.Reading.build fr.input.kernel.acc fr.input.program = .ok fr.input.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance fr.cfg fr.input fr.cert.table fr.cert.relevance = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hNoFirPass : l.firWork = fr.levels.fir)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (l.lowered, l.bigNatPlan))
    (hbig : l.lowered.exportIsBigNat[0]? = some true)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hlen : as.length = abi.arity)
    (acc : AcceptedInRom l.prepared 0 rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result) :
    ∃ root : Src.CId,
      fr.levels.src.roots.head? = some (target, root) ∧
      GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE r.toNat) := by
  have hyps := generalCertifiedChecks_implies_hyps l fr as.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨g0, _, hexp0, _⟩ := hyps.rootExport
  obtain ⟨root, hroot, hg⟩ := groundCheckFront_spec hgc
  obtain ⟨root', hroot', hshape⟩ := checkShapeCanonNat_of_generalHyps_groundCheck hyps hg hnat
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst root'
  have hbc : BigNatWholeProof.bigCoreProgram fr.levels.fir l.lowered.cert l.bigNatPlan = true := by
    rw [← hNoFirPass]; exact hyps.bigCore
  have hexpOk : exportParamsOk fr.levels.fir l.lowered.cert = true := by
    rw [← hNoFirPass]; exact hyps.exportParams
  have hlow' : lowerProgramWithBigNat fr.levels.fir l.lowered.cert l.resolvedSched true profileRows =
      .ok (l.lowered, l.bigNatPlan) := by
    rw [← hNoFirPass]; exact hlow
  obtain ⟨hwit, hsm⟩ :=
    big_accepted_grounded_nat_VSet hΩ hacc hrd hcanonRel hf hbc hexpOk hlow' l.prepared
      hyps.typedWorld hyps.kernelPrimWorld hexp0 hbig hg hroot hlen acc hrom hshape
  exact ⟨root, hroot, hwit, hsm⟩

/-- Direct bridge from `evaluateGeneralCertifiedChecks` + `groundCheckFront` to exact
arbitrary-precision `Nat` equality `r.toNat = n` via `BigNatClaim.big_accepted_grounded_nat_defEq_eq`. -/
theorem generalCertified_big_accepted_grounded_nat_defEq_eq (V : Type w) [Ix.Kernel.SetTheory V]
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    {rom : Aiur.ROM G} {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hNoFirPass : l.firWork = fr.levels.fir)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (l.lowered, l.bigNatPlan))
    (hbig : l.lowered.exportIsBigNat[0]? = some true)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG fr.input.kernel.acc.env = true)
    (hlen : as.length = abi.arity)
    (acc : AcceptedInRom l.prepared 0 rom (as.map Value.field) result)
    (hrom : r.RepresentsRom rom result)
    {n : Nat} {t₁ t₂ : Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer fr.input.kernel.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer fr.input.kernel.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq fr.input.kernel.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
        ((as.map ZMod.val).map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n)) :
    r.toNat = n := by
  have hyps := generalCertifiedChecks_implies_hyps l fr as.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨g0, _, hexp0, _⟩ := hyps.rootExport
  obtain ⟨root0, hroot0, hg⟩ := groundCheckFront_spec hgc
  obtain ⟨root', hroot', hshape⟩ := checkShapeCanonNat_of_generalHyps_groundCheck hyps hg hnat
  have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst hrr
  have hbc : BigNatWholeProof.bigCoreProgram fr.levels.fir l.lowered.cert l.bigNatPlan = true := by
    rw [← hNoFirPass]; exact hyps.bigCore
  have hexpOk : exportParamsOk fr.levels.fir l.lowered.cert = true := by
    rw [← hNoFirPass]; exact hyps.exportParams
  have hlow' : lowerProgramWithBigNat fr.levels.fir l.lowered.cert l.resolvedSched true profileRows =
      .ok (l.lowered, l.bigNatPlan) := by
    rw [← hNoFirPass]; exact hlow
  exact big_accepted_grounded_nat_defEq_eq V hf hbc hexpOk hlow' l.prepared
    hyps.typedWorld hyps.kernelPrimWorld hexp0 hbig hg hroot hrec hlen acc hrom hshape hi₁ hi₂ hde

/-- **Full `FirChain` driver-level grounded arbitrary-precision `BigNat` soundness (`B-4` + `B-3`):**
composes `evaluateGeneralCertifiedChecks` + `groundCheckFront` across the complete `FirChain` +
`BigNatChainBridge` pipeline to conclude `GroundedFrontWitness`, target key agreement, and
`IxCC.Correct.SameDenotation` at arbitrary-precision `Grounding.litE r.toNat` (with ZERO
`FrontTableRefines`, `hshape`, or `hroot` assumptions). -/
theorem generalCertified_big_accepted_grounded_nat_firChain {limits : Ix.Kernel.Admission.Limits}
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {lpRaw : LoweredProgram} {bindings : List (Fir.FunId × String)}
    {id : String → Except String Nat}
    {target : Ixon.Address} {abi : Correct.Abi}
    {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hacc : Src.KernelFront.accept fr.input.env limits = .ok fr.input.kernel.acc)
    (hrd : Src.KernelFront.Reading.build fr.input.kernel.acc fr.input.program = .ok fr.input.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance fr.cfg fr.input fr.cert.table fr.cert.relevance = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hRaw : l.loweredRaw? = some lpRaw)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (lpRaw, l.bigNatPlan))
    (hbig : lpRaw.exportIsBigNat[0]? = some true)
    (hBindIds : bindings.map Prod.fst = l.boundFunIds)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hlen : as.length = abi.arity)
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan l.prepared.environment.source.world
        g chip bindSlope bindSlack)
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              romValDepthBound (decodedTraceROM compiled rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin)
    (hrom : r.RepresentsRom (decodedTraceROM compiled rom) result) :
    ∃ rootC : Src.CId,
      fr.levels.src.roots.head? = some (target, rootC) ∧
      GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd rootC) ∧
      Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE r.toNat) := by
  have hyps := generalCertifiedChecks_implies_hyps l fr as.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨root0, hroot0, hg⟩ := groundCheckFront_spec hgc
  obtain ⟨rootC, res, hroot, hres, hkey, hparams, hG, hResOk⟩ := groundCheck_spec hg
  obtain ⟨root', hroot', hshape⟩ := checkShapeCanonNat_of_generalHyps_groundCheck hyps hg hnat
  have hrr : root' = rootC := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst root'
  rcases res with _ | D
  · have harity : (as.map ZMod.val).length = Correct.arityOf fr.levels.src rootC := by
      rw [List.length_map, hlen]
      simp [Correct.Abi.arity, hparams]
    have hcov : fr.levels.Covered fr.cert (0, as.map ZMod.val) :=
      .inl (exactDeclared_of_arity hroot harity)
    obtain ⟨kSrc, val, hrun, hobs⟩ :=
      generalCertified_big_accepted_nat_firChain hgate hf hRaw hlow hbig hBindIds compiled
        physical certified bits groupPlan activated selected hname valid signed rooted outside
        hrows checked arguments decoded hBound hfuel hrom hcov
    obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hrun
    have hrootIdx : fr.levels.src.roots[0]? = some (target, rootC) := by
      rw [← List.head?_eq_getElem?]; exact hroot
    obtain ⟨n, rfl⟩ := canonNat_of_checkShapeCanonNat hrootIdx
      (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) hsrc
    have hlitObs : Sem.Lang.obs (S := CheckedProgram)
        ((Lam.Erase.Input.ofProgram fr.levels.src fr.levels.checked, Src.Value.lit n) :
          Sem.Lang.Val CheckedProgram) = some (.nat n) := rfl
    rw [hlitObs] at hobs
    have hnr : n = r.toNat := by cases hobs; rfl
    subst hnr
    rw [← harity] at hG
    refine ⟨rootC, hroot, groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey, ?_⟩
    intro V _ M φ ρ
    exact hG.same M hsrc ⟨r.toNat, rfl⟩ φ ρ
  · obtain ⟨_, hEq, -⟩ := hResOk
    rw [hnat] at hEq
    cases hEq

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of
`generalCertified_big_accepted_grounded_nat_firChain`. -/
theorem generalCertified_big_accepted_grounded_nat_firChain_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {limits : Ix.Kernel.Admission.Limits}
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {lpRaw : LoweredProgram} {bindings : List (Fir.FunId × String)}
    {id : String → Except String Nat}
    {target : Ixon.Address} {abi : Correct.Abi}
    {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hacc : Src.KernelFront.accept fr.input.env limits = .ok fr.input.kernel.acc)
    (hrd : Src.KernelFront.Reading.build fr.input.kernel.acc fr.input.program = .ok fr.input.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance fr.cfg fr.input fr.cert.table fr.cert.relevance = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hRaw : l.loweredRaw? = some lpRaw)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (lpRaw, l.bigNatPlan))
    (hbig : lpRaw.exportIsBigNat[0]? = some true)
    (hBindIds : bindings.map Prod.fst = l.boundFunIds)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hlen : as.length = abi.arity)
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan l.prepared.environment.source.world
        g chip bindSlope bindSlack)
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              romValDepthBound (decodedTraceROM compiled rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin)
    (hrom : r.RepresentsRom (decodedTraceROM compiled rom) result) :
    ∃ rootC : Src.CId,
      fr.levels.src.roots.head? = some (target, rootC) ∧
      GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
      StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
        (Grounding.litE r.toNat) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨rootC, hroot, hwit, -, hsame⟩ :=
    generalCertified_big_accepted_grounded_nat_firChain.{u + 1} hgate hacc hrd hcanonRel hf hRaw
      hlow hbig hBindIds hgc hnat hlen compiled physical certified bits groupPlan activated
      selected hname valid signed rooted outside hrows checked arguments decoded hBound hfuel hrom
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨rootC, hroot, hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-- **Full `FirChain` driver-level grounded unboxed field-`Nat` soundness (`B-4` + `B-3`):**
connects `evaluateGeneralCertifiedChecks` + `groundCheckFront` for unboxed field-`Nat` returns
(`retR.isFieldNat = true`, output `.field y`) directly to `GroundedFrontWitness` and
`IxCC.Correct.SameDenotation` at `Grounding.litE y.val`. -/
theorem generalCertified_fieldNat_accepted_grounded_nat_firChain
    {limits : Ix.Kernel.Admission.Limits}
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {lpRaw : LoweredProgram} {bindings : List (Fir.FunId × String)}
    {id : String → Except String Nat}
    {retR : Rep} {target : Ixon.Address} {abi : Correct.Abi}
    {as : List G} {y : G}
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hacc : Src.KernelFront.accept fr.input.env limits = .ok fr.input.kernel.acc)
    (hrd : Src.KernelFront.Reading.build fr.input.kernel.acc fr.input.program = .ok fr.input.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance fr.cfg fr.input fr.cert.table fr.cert.relevance = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hRaw : l.loweredRaw? = some lpRaw)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (lpRaw, l.bigNatPlan))
    (hnotBig : lpRaw.exportIsBigNat.getD 0 false = false)
    (hret : lpRaw.exportReps[0]? = some retR)
    (hfn : retR.isFieldNat = true)
    (hBindIds : bindings.map Prod.fst = l.boundFunIds)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hlen : as.length = abi.arity)
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan l.prepared.environment.source.world
        g chip bindSlope bindSlack)
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              romValDepthBound (decodedTraceROM compiled rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin) :
    y.val < natLimit ∧
      ∃ rootC : Src.CId,
        fr.levels.src.roots.head? = some (target, rootC) ∧
        GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
        Correct.keyOf fr.input.kernel.acc target = some (Correct.keyMap fr.input.kernel.rd rootC) ∧
        Correct.SameDenotation.{w} fr.input.kernel.acc.env
          (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd rootC) [])
            ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
          (Grounding.litE y.val) := by
  have hyps := generalCertifiedChecks_implies_hyps l fr as.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨_, _, hg⟩ := groundCheckFront_spec hgc
  obtain ⟨rootC, res, hroot, hres, hkey, hparams, hG, hResOk⟩ := groundCheck_spec hg
  obtain ⟨root', hroot', hshape⟩ := checkShapeCanonNat_of_generalHyps_groundCheck hyps hg hnat
  have hrr : root' = rootC := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
  subst root'
  rcases res with _ | D
  · have harity : (as.map ZMod.val).length = Correct.arityOf fr.levels.src rootC := by
      rw [List.length_map, hlen]
      simp [Correct.Abi.arity, hparams]
    have hcov : fr.levels.Covered fr.cert (0, as.map ZMod.val) :=
      .inl (exactDeclared_of_arity hroot harity)
    obtain ⟨hlt, kSrc, val, hrun, hobs⟩ :=
      generalCertified_fieldNat_accepted_firChain hgate hf hRaw hlow hnotBig hret hfn hBindIds
        compiled physical certified bits groupPlan activated selected hname valid signed rooted
        outside hrows checked arguments decoded hBound hfuel hcov
    obtain ⟨v, hsrc, rfl⟩ := Correct.srcRun_ok hroot hrun
    have hrootIdx : fr.levels.src.roots[0]? = some (target, rootC) := by
      rw [← List.head?_eq_getElem?]; exact hroot
    obtain ⟨n, rfl⟩ := canonNat_of_checkShapeCanonNat hrootIdx
      (ns := as.map ZMod.val) (by rw [List.length_map]; exact hshape) hsrc
    have hlitObs : Sem.Lang.obs (S := CheckedProgram)
        ((Lam.Erase.Input.ofProgram fr.levels.src fr.levels.checked, Src.Value.lit n) :
          Sem.Lang.Val CheckedProgram) = some (.nat n) := rfl
    rw [hlitObs] at hobs
    have hny : n = y.val := by cases hobs; rfl
    subst hny
    rw [← harity] at hG
    refine ⟨hlt, rootC, hroot, groundedFrontWitness_of_checks hacc hrd hcanonRel hf, hkey, ?_⟩
    intro V _ M φ ρ
    exact hG.same M hsrc ⟨y.val, rfl⟩ φ ρ
  · obtain ⟨_, hEq, -⟩ := hResOk
    rw [hnat] at hEq
    cases hEq

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of
`generalCertified_fieldNat_accepted_grounded_nat_firChain`. -/
theorem generalCertified_fieldNat_accepted_grounded_nat_firChain_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {limits : Ix.Kernel.Admission.Limits}
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {lpRaw : LoweredProgram} {bindings : List (Fir.FunId × String)}
    {id : String → Except String Nat}
    {retR : Rep} {target : Ixon.Address} {abi : Correct.Abi}
    {as : List G} {y : G}
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hacc : Src.KernelFront.accept fr.input.env limits = .ok fr.input.kernel.acc)
    (hrd : Src.KernelFront.Reading.build fr.input.kernel.acc fr.input.program = .ok fr.input.kernel.rd)
    (hcanonRel : Recheck.checkCanonicalRelevance fr.cfg fr.input fr.cert.table fr.cert.relevance = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hRaw : l.loweredRaw? = some lpRaw)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (lpRaw, l.bigNatPlan))
    (hnotBig : lpRaw.exportIsBigNat.getD 0 false = false)
    (hret : lpRaw.exportReps[0]? = some retR)
    (hfn : retR.isFieldNat = true)
    (hBindIds : bindings.map Prod.fst = l.boundFunIds)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hlen : as.length = abi.arity)
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan l.prepared.environment.source.world
        g chip bindSlope bindSlack)
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              romValDepthBound (decodedTraceROM compiled rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin) :
    y.val < natLimit ∧
      ∃ rootC : Src.CId,
        fr.levels.src.roots.head? = some (target, rootC) ∧
        GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
        StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
          (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd rootC) [])
            ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
          (Grounding.litE y.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hlt, rootC, hroot, hwit, -, hsame⟩ :=
    generalCertified_fieldNat_accepted_grounded_nat_firChain.{u + 1} hgate hacc hrd hcanonRel hf
      hRaw hlow hnotBig hret hfn hBindIds hgc hnat hlen compiled physical certified bits groupPlan
      activated selected hname valid signed rooted outside hrows checked arguments decoded hBound
      hfuel
  obtain ⟨sm⟩ := acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨hlt, rootC, hroot, hwit, sm, fun φ ρ => hsame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-- **Byte-level `Driver.frontGrounded` + `evaluateGeneralCertifiedChecks` + `groundCheckFront`
end-to-end `VSet.{u}` theorem (`B-3` + `B-4`):**
starts directly from raw `.ixe` closure bytes and equations JSON passed to `Driver.frontGrounded`,
discharging `KernelFront.accept`, `defaultModeCheck`, `Reading.build`, `checkCanonicalRelevance`,
`Recheck.runFir`, `Src.Table.validateGrounded`, and every gate hypothesis automatically! -/
theorem generalCertified_frontGrounded_big_accepted_nat_firChain_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {opts : Driver.FrontOptions} {fr : Driver.Front}
    {l : Driver.TypedLinked} {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {lpRaw : LoweredProgram} {bindings : List (Fir.FunId × String)}
    {id : String → Except String Nat}
    {target : Ixon.Address} {abi : Correct.Abi}
    {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hfr : Driver.frontGrounded bytes equations roots noInlineAddrs limits opts = .ok fr)
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hRaw : l.loweredRaw? = some lpRaw)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (lpRaw, l.bigNatPlan))
    (hbig : lpRaw.exportIsBigNat[0]? = some true)
    (hBindIds : bindings.map Prod.fst = l.boundFunIds)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hlen : as.length = abi.arity)
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan l.prepared.environment.source.world
        g chip bindSlope bindSlack)
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              romValDepthBound (decodedTraceROM compiled rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin)
    (hrom : r.RepresentsRom (decodedTraceROM compiled rom) result) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck fr.input.kernel.acc = .ok () ∧
      ∃ rootC : Src.CId,
        fr.levels.src.roots.head? = some (target, rootC) ∧
        GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
        StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
          (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd rootC) [])
            ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
          (Grounding.litE r.toNat) := by
  obtain ⟨hdec, hacc, hmode, hrd, -, hcanonRel, hf, -, -, -, -, -⟩ := Driver.frontGrounded_spec hfr
  exact ⟨hdec, hmode,
    generalCertified_big_accepted_grounded_nat_firChain_VSet hΩ hgate hacc hrd hcanonRel hf hRaw
      hlow hbig hBindIds hgc hnat hlen compiled physical certified bits groupPlan activated
      selected hname valid signed rooted outside hrows checked arguments decoded hBound hfuel hrom⟩

/-- **Byte-level `Driver.frontAutoGrounded` + `evaluateGeneralCertifiedChecks` + `groundCheckFront`
end-to-end `VSet.{u}` theorem (`B-3` + `B-4`).** -/
theorem generalCertified_frontAutoGrounded_big_accepted_nat_firChain_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List Ixon.Address}
    {opts : Driver.FrontOptions} {fr : Driver.Front}
    {l : Driver.TypedLinked} {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {lpRaw : LoweredProgram} {bindings : List (Fir.FunId × String)}
    {id : String → Except String Nat}
    {target : Ixon.Address} {abi : Correct.Abi}
    {as : List G} {result : Aiur.Value G} {r : BigNatResult}
    (hfr : Driver.frontAutoGrounded bytes roots limits noInlineAddrs opts = .ok fr)
    (hgate : (evaluateGeneralCertifiedChecks l fr as.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hRaw : l.loweredRaw? = some lpRaw)
    (hlow : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched true profileRows = .ok (lpRaw, l.bigNatPlan))
    (hbig : lpRaw.exportIsBigNat[0]? = some true)
    (hBindIds : bindings.map Prod.fst = l.boundFunIds)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hlen : as.length = abi.arity)
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection l.program l.prepared.environment.assembly.instances}
    (selected : l.prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified (entryName 0))
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan l.prepared.environment.source.world
        g chip bindSlope bindSlack)
    (hfuel :
      (bindSlope + 1) * groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              romValDepthBound (decodedTraceROM compiled rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin)
    (hrom : r.RepresentsRom (decodedTraceROM compiled rom) result) :
    Ixon.V3.decodeAnonymousEnv bytes opts.maxIxeBytes opts.maxIxeEntries opts.maxObjectBytes =
        .ok fr.input.env ∧
      Src.KernelFront.defaultModeCheck { fr.input.kernel.acc with eqns := Recheck.modeCheckEqns fr.input.hints } = .ok () ∧
      ∃ rootC : Src.CId,
        fr.levels.src.roots.head? = some (target, rootC) ∧
        GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
        StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
          (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd rootC) [])
            ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
          (Grounding.litE r.toNat) := by
  obtain ⟨hdec, hacc, hmode, hrd, -, hcanonRel, hf, -, -, -, -, -⟩ := Driver.frontAutoGrounded_spec hfr
  exact ⟨hdec, hmode,
    generalCertified_big_accepted_grounded_nat_firChain_VSet hΩ hgate hacc hrd hcanonRel hf hRaw
      hlow hbig hBindIds hgc hnat hlen compiled physical certified bits groupPlan activated
      selected hname valid signed rooted outside hrows checked arguments decoded hBound hfuel hrom⟩

/-! ## 5. Forward Completeness Bridges to `SourceForward.ix_to_aiur_forward_sq1_to_sq5` (`B-4`) -/

/-- **Driver-level Sq1 → Sq5 forward completeness (`B-4`):**
connects `(evaluateGeneralCertifiedChecks l fr ns.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true`
and `CertifiedBuild.groundCheckFront fr = .ok (target, abi)` (`abi.result = .nat`) directly to
`SourceForward.ix_to_aiur_forward_sq1_to_sq5` over Goldilocks (`l.prepared.environment.source`),
automatically discharging `fieldCompatible64_goldilocks`, `groundCheck`, `exportParamsOk`, and
`l.fuelErase.plan.get? g = none` from the gate! -/
theorem generalCertified_forward_sq1_to_sq5 (V : Type w) [Ix.Kernel.SetTheory V]
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {g : Fir.FunId} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    {ns : List Nat} {n : Nat} {t₁ t₂ : Grounding.KExpr}
    {lpOrig : LoweredProgram} {sOrig : Generic.Source G}
    (hgate : (evaluateGeneralCertifiedChecks l fr ns.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hexp : fr.levels.fir.exports[0]? = some g)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG fr.input.kernel.acc.env = true)
    (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat fr.levels.src root (ns.map Src.Value.lit))
    (hi₁ : Ix.Kernel.Rules.Infer fr.input.kernel.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer fr.input.kernel.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq fr.input.kernel.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    (hc : FirChainExact fr.levels.fir l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf)
    (hclock : Fir.evalCall fr.levels.fir fuelEraseMin g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    (fw : BigNatForwardWorld l.firWork l.lowered.cert l.resolvedSched lpOrig l.bigNatPlan
      sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom l.firWork l.lowered.cert l.bigNatPlan)
    (hstd : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched = .ok (lpOrig, l.bigNatPlan))
    (hne : l.bigNatPlan.isEmpty = false)
    (hns : ∀ m ∈ ns, m < natLimit)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    (hLinked : l.lowered.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig l.lowered sOrig l.prepared.environment.source l.boundFunIds)
    (hBound : ∀ nm ∈ boundQualifiedNames l.boundFunIds,
      BoundFnFwdSpec sOrig.world l.prepared.environment.source.world nm) :
    ∃ d w h',
      lpOrig.exportReps[0]? = some (retBigRep l.firWork l.lowered.cert l.bigNatPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep l.firWork l.lowered.cert l.bigNatPlan g == .bigNat) ∧
      Backward.EvalFnN l.prepared.environment.source.world d (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : G)) [] w h' ∧
      EvalFn l.prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : G)) [] w h' ∧
      BTVR l.firWork l.lowered.cert l.bigNatPlan (bigFast l.firWork l.lowered.cert) h'
        (retBigRep l.firWork l.lowered.cert l.bigNatPlan g) (.lit (.nat n)) w := by
  have hyps := generalCertifiedChecks_implies_hyps l fr ns.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨_, _, hg⟩ := groundCheckFront_spec hgc
  obtain ⟨g', hexp', _, _, hplan'⟩ := generalHyps_root_export_and_plan hyps
  rw [hexp, Option.some.injEq] at hexp'
  subst hexp'
  exact ix_to_aiur_forward_sq1_to_sq5 V fieldCompatible64_goldilocks hf hexp hg hnat hroot hrec
    hlen hterm hi₁ hi₂ hde hc hplan' hclock fw dom hstd hne hyps.exportParams hns
    hLinked hComp hKern hBytes hCodec hCont hCompat hBound

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `generalCertified_forward_sq1_to_sq5`. -/
theorem generalCertified_forward_sq1_to_sq5_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {g : Fir.FunId} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    {ns : List Nat} {n : Nat} {t₁ t₂ : Grounding.KExpr}
    {lpOrig : LoweredProgram} {sOrig : Generic.Source G}
    (hgate : (evaluateGeneralCertifiedChecks l fr ns.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hexp : fr.levels.fir.exports[0]? = some g)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG fr.input.kernel.acc.env = true)
    (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat fr.levels.src root (ns.map Src.Value.lit))
    (hi₁ : Ix.Kernel.Rules.Infer fr.input.kernel.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer fr.input.kernel.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq fr.input.kernel.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    (hc : FirChainExact fr.levels.fir l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf)
    (hclock : Fir.evalCall fr.levels.fir fuelEraseMin g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    (fw : BigNatForwardWorld l.firWork l.lowered.cert l.resolvedSched lpOrig l.bigNatPlan
      sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom l.firWork l.lowered.cert l.bigNatPlan)
    (hstd : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched = .ok (lpOrig, l.bigNatPlan))
    (hne : l.bigNatPlan.isEmpty = false)
    (hns : ∀ m ∈ ns, m < natLimit)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    (hLinked : l.lowered.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig l.lowered sOrig l.prepared.environment.source l.boundFunIds)
    (hBound : ∀ nm ∈ boundQualifiedNames l.boundFunIds,
      BoundFnFwdSpec sOrig.world l.prepared.environment.source.world nm) :
    ∃ d w h',
      lpOrig.exportReps[0]? = some (retBigRep l.firWork l.lowered.cert l.bigNatPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep l.firWork l.lowered.cert l.bigNatPlan g == .bigNat) ∧
      Backward.EvalFnN l.prepared.environment.source.world d (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : G)) [] w h' ∧
      EvalFn l.prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : G)) [] w h' ∧
      BTVR l.firWork l.lowered.cert l.bigNatPlan (bigFast l.firWork l.lowered.cert) h'
        (retBigRep l.firWork l.lowered.cert l.bigNatPlan g) (.lit (.nat n)) w := by
  have hyps := generalCertifiedChecks_implies_hyps l fr ns.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨_, _, hg⟩ := groundCheckFront_spec hgc
  obtain ⟨g', hexp', _, _, hplan'⟩ := generalHyps_root_export_and_plan hyps
  rw [hexp, Option.some.injEq] at hexp'
  subst hexp'
  exact ix_to_aiur_forward_sq1_to_sq5_VSet hΩ fieldCompatible64_goldilocks hf hexp hg hnat hroot
    hrec hlen hterm hi₁ hi₂ hde hc hplan' hclock fw dom hstd hne hyps.exportParams hns
    hLinked hComp hKern hBytes hCodec hCont hCompat hBound

/-- **Unbounded-clock driver-level Sq1 → Sq5 forward completeness (`B-4`, zero `hclock`):**
connects `evaluateGeneralCertifiedChecks` + `groundCheckFront` to
`SourceForward.ix_to_aiur_forward_sq1_to_sq5_unbounded_VSet` under trap-only fuel erasure. -/
theorem generalCertified_forward_sq1_to_sq5_unbounded_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {g : Fir.FunId} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    {ns : List Nat} {n : Nat} {t₁ t₂ : Grounding.KExpr}
    {lpOrig : LoweredProgram} {sOrig : Generic.Source G}
    (hgate : (evaluateGeneralCertifiedChecks l fr ns.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hexp : fr.levels.fir.exports[0]? = some g)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG fr.input.kernel.acc.env = true)
    (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat fr.levels.src root (ns.map Src.Value.lit))
    (hi₁ : Ix.Kernel.Rules.Infer fr.input.kernel.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer fr.input.kernel.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq fr.input.kernel.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    (hc : FirChainExact fr.levels.fir l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf)
    (htrap : l.fuelErase.program = fr.levels.fir ∨
      FuelErase.eraseProgramTrapOnly? fr.levels.fir l.fuelErase.plan fuelEraseMin =
        some l.fuelErase.program)
    (fw : BigNatForwardWorld l.firWork l.lowered.cert l.resolvedSched lpOrig l.bigNatPlan
      sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom l.firWork l.lowered.cert l.bigNatPlan)
    (hstd : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched = .ok (lpOrig, l.bigNatPlan))
    (hne : l.bigNatPlan.isEmpty = false)
    (hns : ∀ m ∈ ns, m < natLimit)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    (hLinked : l.lowered.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ l.boundFunIds, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig l.lowered sOrig l.prepared.environment.source l.boundFunIds)
    (hBound : ∀ nm ∈ boundQualifiedNames l.boundFunIds,
      BoundFnFwdSpec sOrig.world l.prepared.environment.source.world nm) :
    ∃ d w h',
      lpOrig.exportReps[0]? = some (retBigRep l.firWork l.lowered.cert l.bigNatPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep l.firWork l.lowered.cert l.bigNatPlan g == .bigNat) ∧
      Backward.EvalFnN l.prepared.environment.source.world d (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : G)) [] w h' ∧
      EvalFn l.prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : G)) [] w h' ∧
      BTVR l.firWork l.lowered.cert l.bigNatPlan (bigFast l.firWork l.lowered.cert) h'
        (retBigRep l.firWork l.lowered.cert l.bigNatPlan g) (.lit (.nat n)) w := by
  have hyps := generalCertifiedChecks_implies_hyps l fr ns.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨_, _, hg⟩ := groundCheckFront_spec hgc
  obtain ⟨g', hexp', _, _, hplan'⟩ := generalHyps_root_export_and_plan hyps
  rw [hexp, Option.some.injEq] at hexp'
  subst hexp'
  exact ix_to_aiur_forward_sq1_to_sq5_unbounded_VSet hΩ fieldCompatible64_goldilocks hf hexp hg
    hnat hroot hrec hlen hterm hi₁ hi₂ hde hc htrap hplan' fw dom hstd hne hyps.exportParams hns
    hLinked hComp hKern hBytes hCodec hCont hCompat hBound

/-- **Decidable `LinkPasses.checkRunSub` driver-level Sq1 → Sq5 forward completeness (`B-4`):**
connects `evaluateGeneralCertifiedChecks` + `groundCheckFront` + `checkRunSub lpOrig l.lowered l.boundFunIds = true`
to `SourceForward.ix_to_aiur_forward_sq1_to_sq5_checkRunSub`. -/
theorem generalCertified_forward_sq1_to_sq5_checkRunSub (V : Type w) [Ix.Kernel.SetTheory V]
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    {g : Fir.FunId} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    {ns : List Nat} {n : Nat} {t₁ t₂ : Grounding.KExpr}
    {lpOrig : LoweredProgram} {sOrig : Generic.Source G}
    (hgate : (evaluateGeneralCertifiedChecks l fr ns.length fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hf : Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hexp : fr.levels.fir.exports[0]? = some g)
    (hgc : groundCheckFront fr = .ok (target, abi))
    (hnat : abi.result = .nat)
    (hroot : fr.levels.src.roots.head? = some (target, root))
    (hrec : Grounding.natRecBG fr.input.kernel.acc.env = true)
    (hlen : ns.length = abi.arity)
    (hterm : Grounding.ReturnsNat fr.levels.src root (ns.map Src.Value.lit))
    (hi₁ : Ix.Kernel.Rules.Infer fr.input.kernel.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer fr.input.kernel.acc.env .full 0 (Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq fr.input.kernel.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap fr.input.kernel.rd root) [])
        (ns.map fun m => (Grounding.litE m : Grounding.KExpr)))
      (Grounding.litE n))
    (hc : FirChainExact fr.levels.fir l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf)
    (hclock : Fir.evalCall fr.levels.fir fuelEraseMin g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    (fw : BigNatForwardWorld l.firWork l.lowered.cert l.resolvedSched lpOrig l.bigNatPlan
      sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom l.firWork l.lowered.cert l.bigNatPlan)
    (hstd : lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched = .ok (lpOrig, l.bigNatPlan))
    (hne : l.bigNatPlan.isEmpty = false)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hChk : checkRunSub lpOrig l.lowered l.boundFunIds = true)
    (hCompat : LinkedSourceCompat lpOrig l.lowered sOrig l.prepared.environment.source l.boundFunIds)
    (hBound : ∀ nm ∈ boundQualifiedNames l.boundFunIds,
      BoundFnFwdSpec sOrig.world l.prepared.environment.source.world nm) :
    ∃ d w h',
      lpOrig.exportReps[0]? = some (retBigRep l.firWork l.lowered.cert l.bigNatPlan g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep l.firWork l.lowered.cert l.bigNatPlan g == .bigNat) ∧
      Backward.EvalFnN l.prepared.environment.source.world d (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : G)) [] w h' ∧
      EvalFn l.prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : G)) [] w h' ∧
      BTVR l.firWork l.lowered.cert l.bigNatPlan (bigFast l.firWork l.lowered.cert) h'
        (retBigRep l.firWork l.lowered.cert l.bigNatPlan g) (.lit (.nat n)) w := by
  have hyps := generalCertifiedChecks_implies_hyps l fr ns.length fuelEraseMin inlineFuseEnabled hgate
  obtain ⟨_, _, hg⟩ := groundCheckFront_spec hgc
  obtain ⟨g', hexp', _, _, hplan'⟩ := generalHyps_root_export_and_plan hyps
  rw [hexp, Option.some.injEq] at hexp'
  subst hexp'
  exact ix_to_aiur_forward_sq1_to_sq5_checkRunSub V fieldCompatible64_goldilocks hf hexp hg hnat
    hroot hrec hlen hterm hi₁ hi₂ hde hc hplan' hclock fw dom hstd hne hyps.exportParams hns
    hChk hCompat hBound

/-! ## 6. Axiom Footprint Pins -/

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.firView_eq_groundCompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms firView_eq_groundCompose

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.checkShapeCanonNat_of_generalHyps_groundCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkShapeCanonNat_of_generalHyps_groundCheck

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_big_accepted_nat

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_nat_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_big_accepted_nat_exists

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_nat_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_big_accepted_nat_firChain

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_fieldNat_accepted_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_fieldNat_accepted_firChain

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_grounded_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_big_accepted_grounded_nat

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_grounded_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_big_accepted_grounded_nat_VSet

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_grounded_nat_defEq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_big_accepted_grounded_nat_defEq_eq

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_grounded_nat_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_big_accepted_grounded_nat_firChain

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_big_accepted_grounded_nat_firChain_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_big_accepted_grounded_nat_firChain_VSet

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_fieldNat_accepted_grounded_nat_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_fieldNat_accepted_grounded_nat_firChain

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_fieldNat_accepted_grounded_nat_firChain_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_fieldNat_accepted_grounded_nat_firChain_VSet

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_frontGrounded_big_accepted_nat_firChain_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_frontGrounded_big_accepted_nat_firChain_VSet

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_frontAutoGrounded_big_accepted_nat_firChain_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_frontAutoGrounded_big_accepted_nat_firChain_VSet

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_forward_sq1_to_sq5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_forward_sq1_to_sq5

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_forward_sq1_to_sq5_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_forward_sq1_to_sq5_VSet

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_forward_sq1_to_sq5_unbounded_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_forward_sq1_to_sq5_unbounded_VSet

/-- info: 'IxCC.AiurBackend.GeneralDriverSound.generalCertified_forward_sq1_to_sq5_checkRunSub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_forward_sq1_to_sq5_checkRunSub

end IxCC.AiurBackend.GeneralDriverSound
