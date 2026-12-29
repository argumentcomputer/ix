import IxDE.IxonData.Schema
import IxDE.IxonData.Elab
import IxDE.IxonData.Compile
import IxDE.IxonData.Print
import IxDE.IxonData.Schemas

/-!
# `IxDE.IxonData` — Ergonomic Pure-Data `.ixon` Profile

Top-level entry points for parsing, schema-directed bidirectional elaboration,
canonical `IxON v6` compilation + `64 B` `B2M16` content addressing, binary
decoding, and schema-aware roundtrip pretty-printing.

Zero JSON anywhere in `IxDE/**`; standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxonData

/-- Parse, bidirectionally elaborate against `env` (using optional `schema T` header
or `expected?`), and compile to canonical closed `IxON v6` + `64 B` `B2M16` `Address`. -/
def compileSource (env : SchemaEnv) (src : String) (expected? : Option DataType := none) :
    Except IxonDataError (DataType × DataVal × CompiledData) := do
  let (ty, val) ← parseAndElab env src expected?
  let compiled ← compileData env ty val
  return (ty, val, compiled)

/-- Decode canonical binary `IxON v6` (`CompiledData`) back to `(DataVal, ergonomic .ixon text)`. -/
def decodeAndPrint (env : SchemaEnv) (ty : DataType) (compiled : CompiledData)
    (cfg : PrintConfig := {}) : Except IxonDataError (DataVal × String) := do
  let val ← decodeCompiled env ty compiled
  let text := printDocument env ty val cfg
  return (val, text)

end IxDE.IxonData
