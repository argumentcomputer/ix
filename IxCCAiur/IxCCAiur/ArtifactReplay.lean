import Aiur.Trace.Export
import IxCCAiur.CompiledCert

/-!
# Binding a reusable package to its compilation certificate

The checker reconstructs the selected program from its checked inlining and specialization,
replays population plans against the stored layouts, and serializes the very same grouped
physical circuits that the certificate uses. A matching hash by itself only identifies
the supplied bytes.
-/

namespace IxCC.AiurBackend.CompiledCert

open Aiur Aiur.Optimized
open Claim (G)

/-- Reconstruct the executable bytecode and full trace section from a checked optimized
module and its actual certified grouping and depth plan. -/
def encodeCheckedPlan {program : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared program}
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (cfg : Depth.Config) (measures : Depth.Structural.Plan) {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id) : Except String ByteArray := do
  let code := compiled.circuit.inlined.program
  let raw ← prepared.exportExecutionFromInlined code compiled.circuit.inlined.valid.1
  let modulus := Aiur.Library.U32.Goldilocks.modulus
  let (derived, structural, bytecode) ← Trace.exportBytecode modulus code compiled.circuit.artifact physical raw
  unless derived == cfg && structural == measures do throw "artifact depth metadata differs"
  let names := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  unless names.zipIdx.all (fun (nm, pos) => id nm == .ok pos) do
    throw "artifact callable IDs differ"
  let trace ← Trace.exportSelectedTrace .narrow modulus ZMod.val code compiled.circuit.artifact
    physical raw.bytecode cfg measures bytecode plan
  Artifact.package { raw with bytecode } modulus ZMod.val (some trace)

/-- Accept a supplied package only when canonical reconstruction succeeds and agrees
byte-for-byte with the file, including its depth and grouping metadata. -/
def matchesCheckedPlan {program : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared program}
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (cfg : Depth.Config) (measures : Depth.Structural.Plan) {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id) (bytes : ByteArray) : Bool :=
  match encodeCheckedPlan compiled physical cfg measures plan with
  | .ok expected => expected.data == bytes.data
  | .error _ => false

theorem matchesCheckedPlan_iff {program : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared program}
    (compiled : ModulesArtifact prepared) (physical : Physical.Prepared compiled.circuit.artifact)
    (cfg : Depth.Config) (measures : Depth.Structural.Plan) {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id) (bytes : ByteArray) :
    matchesCheckedPlan compiled physical cfg measures plan bytes = true ↔
      encodeCheckedPlan compiled physical cfg measures plan = .ok bytes := by
  unfold matchesCheckedPlan
  cases e : encodeCheckedPlan compiled physical cfg measures plan with
  | error _ => simp
  | ok expected => cases expected; cases bytes; simp

/-- Compare a reusable typed certificate's bytes against its own optimized program and
certified plan. Arbitrary byte strings cannot pass by supplying their own digest. -/
def TypedCert.checkProgramBytes {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {entryIdx : Nat} (c : TypedCert (P := P) (shapeCert := cert) (sched := sched)
      (lp := lp) prepared entryIdx) : Bool :=
  c.artifactKind == .program &&
    matchesCheckedPlan c.compiled c.physical c.dcfg c.measures c.plan c.artifactBytes

theorem TypedCert.checkProgramBytes_iff {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {entryIdx : Nat} (c : TypedCert (P := P) (shapeCert := cert) (sched := sched)
      (lp := lp) prepared entryIdx) :
    c.checkProgramBytes = true ↔ c.artifactKind = .program ∧
      encodeCheckedPlan c.compiled c.physical c.dcfg c.measures c.plan = .ok c.artifactBytes := by
  simp [checkProgramBytes, matchesCheckedPlan_iff]

/-- info: 'IxCC.AiurBackend.CompiledCert.TypedCert.checkProgramBytes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedCert.checkProgramBytes_iff

end IxCC.AiurBackend.CompiledCert
