import Ix.Cert.MultiStark.IxVMKey
import Ix.Cert.MultiStark.KeyOfPlan
import Aiur.Trace.Export

set_option autoImplicit false

/-! # Replaying the certified compilation for a tiled verification key

The grouping planner supplies candidate groups. The activation and structural depth checks
validate its result on the physical circuits, including the decreasing measures of recursive
functions that omit depth words. -/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey (buildIdOf exportSelection singletonC2Profitable)

/-- The certified-build fields of `Tiling2ExportBase`, for `source` compiled at `entries`. -/
structure Tiling2BaseCore (source : Generic.Source Fp) (entries : List String) where
  specialized : Generic.Specialized source entries
  compiled : GenericArtifact specialized
  prepared : Physical.Prepared compiled.artifact
  cfg : Depth.Config
  depthCertified : Physical.Prepared.DepthCertified compiled prepared cfg
  id : String → Except String Nat
  plan : Grouping.Plan (Depth.system cfg prepared.system) id
  activated : plan.WellFormedActivation
  hbits : cfg.bits ≤ 24

/-- An untrusted grouping planner over the depth system of a compilation of `prepared`: any
callable numbering and any plan (`Grouping.Plan` carries its `PlanCertificate`). -/
abbrev Tiling2Planner {program : Modules.Program Fp} (prepared : Modules.Prepared program) : Type :=
  (art : ModulesArtifact prepared) → (physical : Physical.Prepared art.circuit.artifact) →
    (cfg : Depth.Config) →
    Except String (Σ id : String → Except String Nat,
      Grouping.Plan (Depth.system cfg physical.system) id)

/-- The plan without groups, with the given callable numbering, every depth chip single;
`checkPlanCertificate` decides its certificate. -/
def singlesPlanner {program : Modules.Program Fp} (prepared : Modules.Prepared program)
    (id : String → Except String Nat) : Tiling2Planner prepared := fun _ physical cfg =>
  let system := Depth.system cfg physical.system
  if hPlan : checkPlanCertificate system system.chips ([] : List (Grouping.Packed Fp id)) = true
  then .ok ⟨id, ⟨system.chips, [], checkPlanCertificate_sound hPlan⟩⟩
  else .error "singlesPlanner: checkPlanCertificate failed"

/-- The driver's plan: callables numbered by the depth bytecode of the execution export
(`exportExecutionFromInlined`, `Trace.depthBytecode`), groups chosen by `exportSelection` from the
named `groups`, compiled by `Grouping.compile` with `accept` and the artifact's degree
bound, one-chip groups kept only when `singletonC2Profitable`, the rest single. -/
def exportPlanner {program : Modules.Program Fp} (prepared : Modules.Prepared program)
    (groups : List (String × List String)) (accept : Grouping.Layout Fp → Bool) :
    Tiling2Planner prepared := fun art physical cfg => do
  let ex ← prepared.exportExecutionFromInlined art.circuit.inlined.program
    art.circuit.inlined.valid.1
  let id : String → Except String Nat := buildIdOf (Trace.depthBytecode cfg ex.bytecode)
  let system := Depth.system cfg physical.system
  let selected := exportSelection system physical.representative art.circuit.artifact.entries groups
  let packedOpt ← selected.mapM fun (name, chips) => do
    let res ← Grouping.compile name id chips
        (maxDegree := art.circuit.artifact.config.maxDegree)
    if !accept res.layout then return none
    match chips, res with
    | [c], res =>
      if singletonC2Profitable c res.layout then
        return some (⟨[c], res⟩ : Grouping.Packed Fp id)
      else
        return none
    | cs, res => return some (⟨cs, res⟩ : Grouping.Packed Fp id)
  let plan ← Grouping.preparePlan system id (packedOpt.filterMap fun p => p)
  return ⟨id, plan⟩

/-- **The certified-build half with an untrusted plan**: compile `prepared` with
`Trace.compileAndReplayParCertified` (per-chip degree budgets when `perChipDegreeBudget`),
deduplicate, plan the depth pass, take the callable numbering and grouping plan from `planner`,
and fail closed unless the exporter's structural depth-plan check pass. -/
def buildTiling2CoreWith {program : Modules.Program Fp} (prepared : Modules.Prepared program)
    (config : Optimized.Config) (perChipDegreeBudget : Bool) (logBlowup : Nat)
    (planner : Tiling2Planner prepared) :
    Except String (Tiling2BaseCore prepared.environment.source prepared.entries) := do
  let (art, _, _) ← Trace.compileAndReplayParCertified prepared config perChipDegreeBudget
    logBlowup DegreeBudget.v6ExtDegree false
  let physical ← Physical.prepare art.circuit.artifact
  let (cfg, measures) ← Trace.depthConfig Aiur.Library.U32.Goldilocks.modulus art.circuit.inlined.program physical
  let ⟨id, plan⟩ ← planner art physical cfg
  if hDepth : physical.checkDepthPlan art.circuit.inlined.program cfg measures plan = true then
    have safety := Physical.Prepared.checkDepthPlan_sound hDepth
    return {
      specialized := art.specialized
      compiled := art.circuit
      prepared := physical
      cfg
      depthCertified := safety.1
      id
      plan
      activated := safety.2.2
      hbits := safety.2.1 }
  else
    throw "buildTiling2Core: Physical.Prepared.checkDepthPlan failed"

/-- What `buildTiling2CoreWith` builds from: the artifact `Trace.compileAndReplayParCertified`
computes, its `Physical.prepare` deduplication and the depth configuration of
`Trace.depthConfig`. -/
theorem buildTiling2CoreWith_spec {program : Modules.Program Fp}
    {prepared : Modules.Prepared program} {config : Optimized.Config}
    {perChipDegreeBudget : Bool} {logBlowup : Nat} {planner : Tiling2Planner prepared}
    {core : Tiling2BaseCore prepared.environment.source prepared.entries}
    (hb : buildTiling2CoreWith prepared config perChipDegreeBudget logBlowup planner = .ok core) :
    (∃ art replays degree,
      Trace.compileAndReplayParCertified prepared config perChipDegreeBudget logBlowup
          DegreeBudget.v6ExtDegree false = .ok (art, replays, degree) ∧
      core.specialized = art.specialized ∧ HEq core.compiled art.circuit) ∧
      Physical.prepare core.compiled.artifact = .ok core.prepared ∧
      (∃ measures, Trace.depthConfig Aiur.Library.U32.Goldilocks.modulus core.compiled.inlined.program core.prepared =
        .ok (core.cfg, measures)) := by
  unfold buildTiling2CoreWith at hb
  simp only [bind, Except.bind] at hb
  split at hb
  · cases hb
  rename_i res hres
  obtain ⟨art, replays, degree⟩ := res
  dsimp only at hb
  split at hb
  · cases hb
  rename_i physical hphys
  split at hb
  · cases hb
  rename_i dc hdc
  obtain ⟨cfg, measures⟩ := dc
  dsimp only at hb
  split at hb
  · cases hb
  rename_i pl _
  obtain ⟨id, plan⟩ := pl
  dsimp only at hb
  repeat (split at hb <;> (try (cases hb; done)))
  cases hb
  exact ⟨⟨art, replays, degree, hres, rfl, HEq.rfl⟩, hphys, ⟨measures, hdc⟩⟩

end Ix.Cert.ProgramBridge
