import Ix.Cert.MultiStark.FormalKey
import Aiur.Execution.Bytecode

/-! # The lowering data of a bytecode program

What the batch backend reads from a program's execution bytecode besides its circuits: the
key parameters of a batch backend (`batchKeyParams`), the callable numbering (functions, then
maps), the fixed-map metadata (`tables.rs`), the ROM widths (`rom.rs`, `Rom::new`) and the fixed
tables.
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.Execution Aiur.MultiStarkSpec
open CertiFri.P3.Wire (KeyParams)

/-- The key parameters of a batch backend: blowup `4`, `128` queries, `20` query proof-of-work
bits, binary folding to a constant final polynomial, root Merkle caps
(`aiur::trace::stark::Parameters::DEFAULT`), and stage-1 pinning, which a batch backend with
segmented memory turns on (`build_system_with_policy`, `pinned = segmented_memory`). -/
def batchKeyParams : KeyParams where
  logBlowup := 2
  capHeight := 0
  logFinalPolyLen := 0
  maxLogArity := 1
  numQueries := 128
  commitPowBits := 0
  queryPowBits := 20
  stage1Pinning := true

/-- The callables of a bytecode program in numbering order: functions, then maps
(`TracePlan::callables`). -/
def callableNamesOf {F : Type} (bc : Bytecode F) : List String :=
  bc.functions.map (·.name) ++ bc.maps.map (·.name)

/-- The callable number of a name: its first position among the callables, or the number of
callables for an unknown name, which no circuit uses. -/
def callableIndexOf {F : Type} (bc : Bytecode F) (name : String) : Nat :=
  (callableNamesOf bc).idxOf name

/-- The fixed-map metadata of a bytecode program (`tables.rs`): callable `functions + k` for the
`k`-th map, and the input and output widths of its tables. -/
def fixedMapsOf {F : Type} (bc : Bytecode F) : Except String (List FixedMapMeta) :=
  let fnCount := bc.functions.length
  bc.maps.zipIdx.mapM fun (m, mi) => do
    let some inTable := bc.tables[m.input]? | throw s!"map {m.name}: no input table"
    let some outTable := bc.tables[m.output]? | throw s!"map {m.name}: no output table"
    let some inRow := inTable.rows.head? | throw s!"map {m.name}: empty fixed table"
    let some outRow := outTable.rows.head? | throw s!"map {m.name}: empty fixed table"
    pure { name := m.name
           callableId := fnCount + mi
           inputTableId := m.input
           outputTableId := m.output
           inputTableName := inTable.name
           rowCount := inTable.rows.length
           inputWidth := inRow.length
           outputWidth := outRow.length }

/-- The ROM widths of a bytecode program (`Rom::new`): the distinct widths of its stored and
loaded types, ascending, or none if no circuit reads memory. -/
def romWidthsOf {F : Type} (bc : Bytecode F) (usesMemory : Bool) : List Nat :=
  if !usesMemory then []
  else
    let widths := bc.functions.flatMap fun f => f.code.toList.filterMap fun
      | .store _ value _ => some value.length
      | .load _ _ dest => some dest.length
      | _ => none
    (widths.mergeSort (· ≤ ·)).eraseDups

/-- The fixed data of a bytecode program, its field elements as naturals by `encode`. -/
def fixedSourceOf {F : Type} (encode : F → Nat) (bc : Bytecode F) : FixedTables.Source where
  tables := bc.tables.toArray.map fun t => t.rows.toArray.map fun r => (r.map encode).toArray
  maps := bc.maps.toArray.map fun m => (m.input, m.output)

end Ix.Cert.MultiStark.FormalKey
