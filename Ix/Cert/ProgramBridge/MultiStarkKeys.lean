import Ix.Cert.ProgramBridge.RootCheck
import Ix.Cert.MultiStarkSource.Source
import MultiStark.FunctionGroups
import MultiStark.Package

set_option autoImplicit false

/-! # The certified compilations and keys of the aggregation program and the recursive verifier

The sources are the prepared programs `MultiStarkSource.Aggregate.source` and
`MultiStarkSource.Recursion.source`, the entries `MultiStark.aggregateEntry` and
`MultiStark.recursionEntry`, and the function groups `MultiStark.functionGroups`, as
`MultiStark.compilePackage` compiles them. `ProgramKeys.build` builds the certificate
(`buildExportedOf`), the execution export and the key (`formalKeyOfCertOf`) at the pinned entry
index: the key the link theorems of `Ix.Cert.ProgramBridge.MultiStarkPrograms` are about. This
module holds definitions only, so runners can evaluate them compiled.
-/

namespace Ix.Cert.ProgramBridge

open Aiur
open Ix.Cert.MultiStark (Fp)
open CertiFri.P3.Wire (Key)

/-- The aggregation program's source. -/
abbrev aggrSource : Aiur.Generic.Source Fp := MultiStarkSource.Aggregate.source
/-- The aggregation program's entry, `MultiStark::ix_aggr`. -/
abbrev aggrEntry : String := MultiStark.aggregateEntry
/-- The callable number of the aggregation entry in the pinned key (`tools/formal-aiur.keys`). -/
def aggrEntryIndex : ℕ := 0

/-- The recursive verifier's source. -/
abbrev recursionSource : Aiur.Generic.Source Fp := MultiStarkSource.Recursion.source
/-- The recursive verifier's entry, `MultiStark::verify_multi_stark_proof`. -/
abbrev recursionEntry : String := MultiStark.recursionEntry
/-- The callable number of the recursive verifier's entry. -/
def recursionEntryIndex : ℕ := 0

/-- A program the link theorems are instantiated at: its source, entry, entry index and the
widths of its field-tuple parameters. -/
structure ProgramSpec where
  source : Aiur.Generic.Source Fp
  entry : String
  entryIndex : ℕ
  widths : List ℕ

/-- The aggregation program. -/
def aggrSpec : ProgramSpec := ⟨aggrSource, aggrEntry, aggrEntryIndex, [8, 8]⟩
/-- The recursive verifier. -/
def recursionSpec : ProgramSpec := ⟨recursionSource, recursionEntry, recursionEntryIndex, [8, 8]⟩

/-- **The certificate, the execution export and the key of a program**, with the circuit names
of the key. -/
def ProgramSpec.build (s : ProgramSpec) :
    Except String ((Σ id : String → Except String Nat, CompiledCertOf s.source s.entry id) ×
      Aiur.Execution.Export Fp × Array String × Key) := do
  let built ← buildExportedOf s.source s.entry MultiStark.functionGroups
  let ex ← s.source.exportExecution [s.entry]
  let inputs ← certInputsOf built.2 ex
  let key ← formalKeyOfCertOf built.2 ex s.entryIndex
  pure (built, ex, (inputs.map (·.name)).toArray, key)

end Ix.Cert.ProgramBridge
