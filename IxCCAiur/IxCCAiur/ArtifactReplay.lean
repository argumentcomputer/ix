import Aiur.Trace.Export
import IxCCAiur.CompiledCert
import IxCCAiur.CompressionIntrinsics

/-!
# Binding a reusable package to its compilation certificate (`S8-05`)

The checker reconstructs the selected program from its checked inlining and specialization,
replays population plans against the stored layouts, and serializes the very same grouped
physical circuits that the certificate uses (`encodeCheckedPlan`, `matchesCheckedPlan` in
`IxCCAiur.CompiledCert`).

Since `S8-05`, `CompiledCert.Cert`, `CompiledCert.TypedCert`, and `CompiledCert.AliasedTypedCert`
each carry `artifactBytesValid`, guaranteeing structurally that any `.program` certificate's
`artifactBytes` equals `encodeCheckedPlan` (and hence `Aiur.Artifact.package`), so
`checkProgramBytes = true` follows directly as a theorem (`*_checkProgramBytes_of_program`).
-/

namespace IxCC.AiurBackend.CompiledCert

open Aiur Aiur.Optimized
open Claim (G)

/-- Compare a reusable untyped certificate's bytes against its own optimized program and
certified plan. Arbitrary byte strings cannot pass by supplying their own digest. -/
def Cert.checkProgramBytes {P : Fir.Program} {prog : Aiur.Generic.Program Nat}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {entryIdx : Nat} (c : Cert (P := P) (prog := prog) prepared entryIdx) : Bool :=
  c.artifactKind == .program &&
    matchesCheckedPlan c.compiled c.physical c.dcfg c.measures c.plan c.artifactBytes

theorem Cert.checkProgramBytes_iff {P : Fir.Program} {prog : Aiur.Generic.Program Nat}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {entryIdx : Nat} (c : Cert (P := P) (prog := prog) prepared entryIdx) :
    c.checkProgramBytes = true ↔ c.artifactKind = .program ∧
      encodeCheckedPlan c.compiled c.physical c.dcfg c.measures c.plan = .ok c.artifactBytes := by
  simp [checkProgramBytes, matchesCheckedPlan_iff]

/-- `S8-05`: every reusable `.program` `Cert` unconditionally passes `checkProgramBytes`. -/
theorem Cert.checkProgramBytes_of_program {P : Fir.Program} {prog : Aiur.Generic.Program Nat}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {entryIdx : Nat} (c : Cert (P := P) (prog := prog) prepared entryIdx)
    (hkind : c.artifactKind = .program) :
    c.checkProgramBytes = true :=
  (c.checkProgramBytes_iff).mpr ⟨hkind, (c.artifactBytes_eq_package hkind).1⟩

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

/-- `S8-05`: every reusable `.program` `TypedCert` unconditionally passes `checkProgramBytes`. -/
theorem TypedCert.checkProgramBytes_of_program {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {entryIdx : Nat} (c : TypedCert (P := P) (shapeCert := cert) (sched := sched)
      (lp := lp) prepared entryIdx)
    (hkind : c.artifactKind = .program) :
    c.checkProgramBytes = true :=
  (c.checkProgramBytes_iff).mpr ⟨hkind, (c.artifactBytes_eq_package hkind).1⟩

/-- Compare a reusable aliased typed certificate's bytes against its own optimized program and
certified plan. -/
def AliasedTypedCert.checkProgramBytes {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {entryIdx : Nat} (c : AliasedTypedCert (P := P) (shapeCert := cert) (sched := sched)
      (lp := lp) prepared entryIdx) : Bool :=
  c.artifactKind == .program &&
    matchesCheckedPlan c.compiled c.physical c.dcfg c.measures c.plan c.artifactBytes

theorem AliasedTypedCert.checkProgramBytes_iff {P : Fir.Program} {cert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : TypedLower.LoweredProgram}
    {moduleProg : Aiur.Modules.Program G} {prepared : Aiur.Modules.Prepared moduleProg}
    {entryIdx : Nat} (c : AliasedTypedCert (P := P) (shapeCert := cert) (sched := sched)
      (lp := lp) prepared entryIdx) :
    c.checkProgramBytes = true ↔ c.artifactKind = .program ∧
      encodeCheckedPlan c.compiled c.physical c.dcfg c.measures c.plan = .ok c.artifactBytes := by
  simp [checkProgramBytes, matchesCheckedPlan_iff]

/-- `S8-05`: every reusable `.program` `AliasedTypedCert` unconditionally passes
`checkProgramBytes`. -/
theorem AliasedTypedCert.checkProgramBytes_of_program {P : Fir.Program}
    {cert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {moduleProg : Aiur.Modules.Program G}
    {prepared : Aiur.Modules.Prepared moduleProg} {entryIdx : Nat}
    (c : AliasedTypedCert (P := P) (shapeCert := cert) (sched := sched)
      (lp := lp) prepared entryIdx)
    (hkind : c.artifactKind = .program) :
    c.checkProgramBytes = true :=
  (c.checkProgramBytes_iff).mpr ⟨hkind, (c.artifactBytes_eq_package hkind).1⟩

/-- info: 'IxCC.AiurBackend.CompiledCert.Cert.checkProgramBytes_of_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cert.checkProgramBytes_of_program

/-- info: 'IxCC.AiurBackend.CompiledCert.TypedCert.checkProgramBytes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedCert.checkProgramBytes_iff

/-- info: 'IxCC.AiurBackend.CompiledCert.TypedCert.checkProgramBytes_of_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TypedCert.checkProgramBytes_of_program

/-- info: 'IxCC.AiurBackend.CompiledCert.AliasedTypedCert.checkProgramBytes_of_program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AliasedTypedCert.checkProgramBytes_of_program

end IxCC.AiurBackend.CompiledCert
