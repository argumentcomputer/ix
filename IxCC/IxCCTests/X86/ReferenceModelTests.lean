import IxCC.X86.Table.Rows
import Lean.Data.Json

/-! Agreement of the reference-model metadata (`docs/x86-reference-model.json`) with the
instruction table (`IxCC.X86.Op.rows`). The metadata's `table_summary` must state the table's
row counts and mnemonic constructors, and every mnemonic the table emits must either be mapped by
a `coverage` entry (a reviewed Sail/LNSym entry point) or be listed in
`table_summary.unmapped_mnemonics`, never both; the mapped and unmapped row counts must be the
table's. A table row added without updating the metadata fails here.

The metadata is read when this module elaborates, from the package root (where Lake runs Lean),
so the check reruns whenever the table changes; an edit to the JSON alone is checked at the next
rebuild of this module. -/

namespace IxCCTests.X86.ReferenceModelTests

open IxCC.X86 Lean

/-- The constructor name of a mnemonic, without its condition (`jcc`, `setcc`, `cmovcc`). -/
def mnName (m : Mnemonic) : String :=
  match ((toString (repr m)).splitOn " ").head? with
  | some s => (s.splitOn ".").getLastD s
  | none => ""

def dedup (l : List String) : List String :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def sameSet (a b : List String) : Bool :=
  a.all b.contains && b.all a.contains

/-- Rows of the table whose mnemonic constructor is in `names`. -/
def rowsOf (names : List String) : Nat :=
  (Op.rows.filter fun o => names.contains (mnName o.mn)).length

def tableNames : List String := dedup (Op.rows.map (mnName ·.mn))

#guard tableNames.all (· != "")

#guard (Op.rows.filter (·.control)).length == 27

/-- Every disagreement between the metadata and the table. -/
def disagreements (j : Json) : Except String (List String) := do
  let summary ← j.getObjVal? "table_summary"
  let nat (k : String) : Except String Nat := summary.getObjValAs? Nat k
  let strs (k : String) : Except String (List String) := summary.getObjValAs? (List String) k
  let coverage ← j.getObjValAs? (Array Json) "coverage"
  let mut covered : List String := []
  let mut coveredRows := 0
  for e in coverage do
    covered := covered ++ (← e.getObjValAs? (List String) "mnemonics")
    coveredRows := coveredRows + (← e.getObjValAs? Nat "rows")
  covered := dedup covered
  let unmapped ← strs "unmapped_mnemonics"
  let control := Op.rows.filter (·.control)
  let nonControl := Op.rows.filter (!·.control)
  let mut bad : List String := []
  let want (ok : Bool) (what : String) (bad : List String) : List String :=
    if ok then bad else bad ++ [what]
  bad := want ((← nat "total_op_rows") == Op.rows.length)
    s!"total_op_rows: the table has {Op.rows.length}" bad
  bad := want ((← nat "control_rows") == control.length)
    s!"control_rows: the table has {control.length}" bad
  bad := want ((← nat "standalone_non_control_rows") == nonControl.length)
    s!"standalone_non_control_rows: the table has {nonControl.length}" bad
  bad := want ((← nat "mnemonic_constructors") == tableNames.length)
    s!"mnemonic_constructors: the table has {tableNames.length}" bad
  let nonControlNames := dedup (nonControl.map (mnName ·.mn))
  bad := want ((← nat "non_control_mnemonic_constructors") == nonControlNames.length)
    s!"non_control_mnemonic_constructors: the table has {nonControlNames.length}" bad
  bad := want (sameSet (← strs "mnemonics") tableNames)
    s!"mnemonics: the table's are {tableNames}" bad
  bad := want (covered.all tableNames.contains)
    s!"coverage names mnemonics the table lacks: {covered.filter (!tableNames.contains ·)}" bad
  bad := want (unmapped.all tableNames.contains)
    s!"unmapped_mnemonics names mnemonics the table lacks: {unmapped.filter (!tableNames.contains ·)}" bad
  bad := want (unmapped.all (!covered.contains ·))
    s!"mnemonics both mapped and unmapped: {unmapped.filter covered.contains}" bad
  bad := want (tableNames.all fun n => covered.contains n || unmapped.contains n)
    s!"mnemonics with no reference mapping, not listed as unmapped: \
      {tableNames.filter fun n => !covered.contains n && !unmapped.contains n}" bad
  bad := want (coveredRows == rowsOf covered && (← nat "mapped_rows") == coveredRows)
    s!"mapped rows: coverage sums {coveredRows}, the table has {rowsOf covered}" bad
  bad := want ((← nat "unmapped_rows") == rowsOf unmapped)
    s!"unmapped_rows: the table has {rowsOf unmapped}" bad
  return bad

#eval show IO Unit from do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "docs/x86-reference-model.json"))
  match disagreements j with
  | .error e => throw (IO.userError s!"docs/x86-reference-model.json: {e}")
  | .ok [] => pure ()
  | .ok bad => throw (IO.userError s!"docs/x86-reference-model.json disagrees with Op.rows: {bad}")

end IxCCTests.X86.ReferenceModelTests
