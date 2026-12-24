import Aiur.Modules.Frontend
import IxCCAiur.ArtifactReplay

namespace IxCC.AiurBackend.CompiledCert.Examples

open Aiur Optimized
open IxCC.AiurBackend.Claim (G)

private def source : Modules.Program Nat := aiur⟦
module ReplayTest {
  fn add_one(x: Field) -> Field { x + 1 }
  fn double(x: Field) -> Field { x + x }
  fn check(x: Field) -> Field { add_one(x) + double(x) }
}
⟧

private def runReplay : Except String Bool := do
  let prepared ← Modules.prepare (source.toField G) ["ReplayTest::check"]
  let compiled ← prepared.compileOptimized
  let artifact := compiled.circuit.artifact
  let physical ← Physical.prepare artifact
  let code := compiled.circuit.inlined.program
  let raw ← prepared.exportExecutionFromInlined code compiled.circuit.inlined.valid.1
  let modulus := Library.U32.Goldilocks.modulus
  let (cfg, ms, bytecode) ← Trace.exportBytecode modulus code artifact physical raw
  let names := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  let resolve (name : String) : Except String Nat :=
    match names.idxOf? name with
    | some n => .ok n
    | none => .error "missing callable"
  let plan ← Grouping.preparePlan (Depth.system cfg physical.system) resolve []
  let (execution, trace) ← Trace.exportPreparedPlan modulus ZMod.val code artifact physical raw
  let original ← Artifact.package execution modulus ZMod.val (some trace)
  let check := matchesCheckedPlan compiled physical cfg ms
  let last := original.size - 1
  let corrupt := original.set! last (original[last]! ^^^ 1)
  unless check plan original && !check plan corrupt && !check plan (original.push 0) do
    throw "package equality failed"
  let system := Depth.system cfg physical.system
  let candidates := system.chips.filter fun chip => !artifact.entries.contains chip.name
  let a :: b :: _ := candidates | throw "two nonentry chips required"
  let members := [a, b]
  let packed ← Grouping.compile "arithmetic" resolve members (maxDegree := artifact.config.maxDegree)
  let grouped ← Grouping.preparePlan system resolve [⟨members, packed⟩]
  let (groupedCode, groupedTrace) ← Trace.exportPreparedPlan modulus ZMod.val code artifact physical raw
    [("arithmetic", members.map (·.name))]
  let groupedBytes ← Artifact.package groupedCode modulus ZMod.val (some groupedTrace)
  unless check grouped groupedBytes && !check grouped original && !check plan groupedBytes do
    throw "grouping not distinguished"
  let wrongPlan ← Grouping.preparePlan system (fun _ => .ok 5) []
  return !(matchesCheckedPlan compiled physical cfg ms wrongPlan original)

#guard runReplay.toOption == some true

end IxCC.AiurBackend.CompiledCert.Examples
