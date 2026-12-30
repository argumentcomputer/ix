import Ix.Cert.MultiStark.FormalKey
import Aiur.Execution.Bytecode
import Aiur.MultiStarkBridge
import Std.Data.HashSet

/-! # The lowering data of a bytecode program

What the batch backend reads from a program's execution bytecode besides its circuits: the
key parameters of a batch backend (`batchKeyParams`), the callable numbering (functions, then
maps), the fixed-map metadata (`tables.rs`), the ROM widths (`rom.rs`, `Rom::new`) and the fixed
tables; the claims check of the fixed tables against a system (`Source.claimsCoveredB`), and the
view of a bytecode program over a field as one over the naturals (`natView`).
-/

namespace Ix.Cert.MultiStark.FormalKey

open Aiur Aiur.Execution Aiur.MultiStarkSpec
open Cryptix.CertiFRI.P3.Wire (KeyParams)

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

/-- The call tuple of map `mi` on row `src` of its tables: callable `fnCount + mi`, the input
row, then the output row. -/
def _root_.Ix.Cert.MultiStark.FixedTables.Source.claimTuple (s : FixedTables.Source)
    (fnCount mi src : Nat) : List Fp :=
  ((callTag : Nat) : Fp) :: ((fnCount + mi : Nat) : Fp) ::
    ((s.row (s.maps.getD mi (0, 0)).1 src).toList ++
      (s.row (s.maps.getD mi (0, 0)).2 src).toList).map (fun n : Nat => (n : Fp))

/-- **The claims check**: every call tuple of every map, on every row of its input table, is an
encoded map claim of `source`, looked up in a hash set of the encoded claims. -/
def _root_.Ix.Cert.MultiStark.FixedTables.Source.claimsCoveredB (s : FixedTables.Source)
    (fnCount : Nat) (source : Aiur.Circuit.System Fp) (callableId : String → Nat) : Bool :=
  let claims : Std.HashSet (List Fp) :=
    Std.HashSet.ofList (source.mapClaims.map (Aiur.Tiling.Bridge.encode callableId))
  (List.range s.maps.size).all fun mi =>
    (List.range (s.rowCount (s.maps.getD mi (0, 0)).1)).all fun src =>
      claims.contains (s.claimTuple fnCount mi src)

/-- A bytecode program over the naturals with the fixed data of `bc`, its table values read
through `enc`; the function bodies are dropped. -/
def natView {F : Type} (enc : F → Nat) (bc : Aiur.Execution.Bytecode F) :
    Aiur.Execution.Bytecode Nat where
  functions := bc.functions.map fun f =>
    { name := f.name, params := f.params, result := f.result, registers := f.registers,
      code := #[] }
  enums := bc.enums
  tables := bc.tables.map fun t =>
    { name := t.name, type := t.type, rows := t.rows.map (·.map enc) }
  maps := bc.maps
  entries := bc.entries

end Ix.Cert.MultiStark.FormalKey
