import Ix.Cert.MultiStark.KeyOfPlan
import IxVM_A.CompiledCert

/-! # The IxVM verifying key computed from a compiled certificate

`buildExported groups` builds a `CompiledCert` of `IxVM_A.source` at `IxVM_A.entry` whose grouping
plan is the exporter's (`Trace.exportTraceSection`): the groups `exportSelection` chooses, each
compiled with the artifact's degree bound, one-chip groups kept only when
`singletonC2Profitable`, and the remaining chips single (`Grouping.preparePlan`). As
`CompiledCert.build`, it compiles the source with `compileOptimized`, numbers callables by the
depth bytecode of the execution export, and fails closed unless `checkPlanCertificate` and
`Physical.Prepared.checkDepthPlan` pass.

`formalKeyOfCert cert ex` is the verifying key of the batch backend for `cert.plan`
(`keyOfPlan`), where `ex` is the execution export of `IxVM_A.source` at `IxVM_A.entry`, with the
callable numbering of the depth bytecode `Trace.depthBytecode cert.cfg ex.bytecode`
(`certBytecode`). It fails closed unless `IxVM_A.entry` has number `entryIndex`.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.Execution Aiur.Optimized Aiur.Optimized.Grouping Aiur.MultiStarkSpec
open CertiFri.P3.Wire (Key)

/-- The callable number of `IxVM_A.entry` in the pinned IxVM key. -/
def entryIndex : Nat := 0

/-- The callable numbering a certificate groups by: positions among the callables of `bc`,
failing for an unknown name. -/
def buildIdOf (bc : Bytecode IxVM_A.F) (name : String) : Except String Nat :=
  if (callableNamesOf bc).contains name then pure ((callableNamesOf bc).idxOf name)
  else throw s!"unknown grouped callable {name}"

/-- **A certificate of `IxVM_A.source` with the exporter's grouping plan**, failing closed unless
the plan certificate and the depth plan checks pass. -/
def buildExported (groups : List (String × List String) := IxVM_A.functionGroups) :
    Except String (Σ id : String → Except String Nat, IxVM_A.CompiledCert id) := do
  let exported ← IxVM_A.source.exportExecution [IxVM_A.entry]
  let specialized ← Generic.specialize IxVM_A.source [IxVM_A.entry]
  let compiled ← specialized.compileOptimized {}
  let prepared ← Physical.prepare compiled.artifact
  let (cfg, measures) ← Trace.depthConfig IxVM_A.modulus compiled.inlined.program prepared
  let bytecode := Trace.depthBytecode cfg exported.bytecode
  let system := Depth.system cfg prepared.system
  let id : String → Except String Nat := buildIdOf bytecode
  let selected := exportSelection system prepared.representative compiled.artifact.entries groups
  let packedOpt ← selected.mapM fun (name, chips) => do
    let res ← Grouping.compile name id chips (maxDegree := compiled.artifact.config.maxDegree)
    match chips, res with
    | [c], res =>
      if singletonC2Profitable c res.layout then
        return some (⟨[c], res⟩ : Grouping.Packed IxVM_A.F id)
      else
        return none
    | cs, res => return some (⟨cs, res⟩ : Grouping.Packed IxVM_A.F id)
  let plan ← Grouping.preparePlan system id (packedOpt.filterMap fun p => p)
  if hPlan : checkPlanCertificate system plan.singles plan.groups = true then
    if hDepth : prepared.checkDepthPlan compiled.inlined.program cfg measures
        (⟨plan.singles, plan.groups, checkPlanCertificate_sound hPlan⟩ :
          Grouping.Plan system id) = true then
      return ⟨id, {
        specialized, compiled, prepared, cfg, measures
        singles := plan.singles
        groups := plan.groups
        planCertChecked := hPlan
        depthPlanChecked := hDepth
        artifactPin := { programDigest := IxVM_A.programDigest, planVersion := Trace.planVersion }
        digestMatch := rfl
        versionMatch := rfl
      }⟩
    else
      throw "buildExported: Physical.Prepared.checkDepthPlan failed"
  else
    throw "buildExported: checkPlanCertificate failed"

/-- The bytecode a certificate numbers callables by: the depth bytecode of the execution
export `ex`. -/
def certBytecode {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id)
    (ex : Execution.Export IxVM_A.F) : Bytecode IxVM_A.F :=
  Trace.depthBytecode cert.cfg ex.bytecode

/-- **The IxVM verifying key of a compiled certificate**, failing closed unless `IxVM_A.entry` has
callable number `entryIndex`, `keyOfPlan` succeeds, and the key commits to fixed traces. -/
def formalKeyOfCert {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id)
    (ex : Execution.Export IxVM_A.F) : Except String Key :=
  let bc := certBytecode cert ex
  if callableIndexOf bc IxVM_A.entry = entryIndex then
    match keyOfPlan bc (callableIndexOf bc) cert.plan with
    | .ok key =>
      if key.preprocessedCommit.isSome then .ok key
      else .error "the IxVM key commits to no fixed traces"
    | .error e => .error e
  else .error s!"IxVM_A.entry is not callable {entryIndex}"

/-- What `formalKeyOfCert` checks: the entry number, the key `keyOfPlan` computes, and its
commitment to fixed traces. -/
theorem formalKeyOfCert_ok {id : String → Except String Nat} {cert : IxVM_A.CompiledCert id}
    {ex : Execution.Export IxVM_A.F} {key : Key} (hk : formalKeyOfCert cert ex = .ok key) :
    callableIndexOf (certBytecode cert ex) IxVM_A.entry = entryIndex ∧
      keyOfPlan (certBytecode cert ex) (callableIndexOf (certBytecode cert ex)) cert.plan =
        .ok key ∧
      key.preprocessedCommit.isSome = true := by
  unfold formalKeyOfCert at hk
  dsimp only at hk
  split at hk
  · rename_i hentry
    split at hk
    · rename_i k hkp
      split at hk
      · rename_i hc
        cases hk
        exact ⟨hentry, hkp, hc⟩
      · cases hk
    · cases hk
  · cases hk

/-- The circuit inputs `formalKeyOfCert` keys (`planInputs`). -/
def certInputs {id : String → Except String Nat} (cert : IxVM_A.CompiledCert id)
    (ex : Execution.Export IxVM_A.F) : Except String (List (CircuitInput IxVM_A.F)) :=
  let bc := certBytecode cert ex
  planInputs bc (callableIndexOf bc) cert.plan

end Ix.Cert.MultiStark.FormalKey
