import Ix.Cert.MultiStark.FixedTablesLowering
import Aiur.Tiling.Ixa

/-! # The Lean mirror of Aiur's fixed tables against Rust's (`fixed-tables`)

`Ix.Cert.MultiStark.FixedTables` computes the fixed traces of a compiled Aiur program as
`aiur::trace::stark::tables::fixed_tables` does. Rust writes its fixed tables as text
(`crates/aiur/src/trace/stark/tests/fixed_tables.rs`); this entry compares them cell by cell:

* `crates/aiur/tests/fixtures/fixed-tables.{ixa,txt}`: maps sharing an input table, two row
  counts padded to powers of two, a unit table of one row and a map of empty tables;
* `crates/aiur/tests/fixtures/fixed-tables-key.{ixa,txt,vk}`: a program with one fixed table and
  its batch verifying key, on which the key consumer's check runs: the template system accepts
  the fixed traces (`fixedTraceOk`) and the key's commitment is their root (`fixedRoot`).

Every program is also checked to have the table shape `Source.shapeOk` decides, the hypothesis
under which `Ix.Cert.MultiStark.FixedTablesLowering` relates the fixed tables to the lowered
fixed-table circuits.

`IX_FIXED_TABLES_REAL=<package.ixa>:<tables.txt>:<key.vk>[,…]` compares the tables of other
programs (Rust's dumps: `AIUR_DUMP_FIXED_TABLES` in the Rust test) and runs the whole check of the
key consumer on their keys.
-/

namespace Tests.Ix.FixedTables

open Ix.Cert.MultiStark Ix.Cert.MultiStark.FixedTables CertiFri CertiFri.P3

def fixtureDir : System.FilePath := "crates/aiur/tests/fixtures"

/-- Rust's dump: per table its height, width and rows. -/
def parseDump (s : String) : Except String (Array (Nat × Nat × Array (Array Nat))) := do
  let lines := (s.splitOn "\n").toArray
  unless lines[0]? == some "aiur-fixed-tables/1" do throw "not an aiur-fixed-tables/1 dump"
  let some count := lines[1]?.bind String.toNat? | throw "missing table count"
  let nums (l : String) : Except String (Array Nat) :=
    ((l.splitOn " ").filter (· != "")).toArray.mapM fun w =>
      match w.toNat? with | some n => pure n | none => throw s!"not a number: {w}"
  let mut i := 2
  let mut out := #[]
  for _ in [0:count] do
    let hw ← nums (lines.getD i "")
    let #[h, w] := hw | throw s!"line {i}: expected height and width"
    i := i + 1
    let mut rows := #[]
    if h != 0 then
      for _ in [0:h] do
        rows := rows.push (← nums (lines.getD i ""))
        i := i + 1
    out := out.push (h, w, rows)
  return out

/-- The source of a compiled package. -/
def sourceOf (bytes : ByteArray) : Except String Source := do
  let pkg ← Aiur.Tiling.Ixa.decodePackage (F := Nat) Goldilocks.order bytes
  return Source.ofBytecode pkg.program.bytecode

/-- The fixed tables of a compiled package. -/
def tablesOf (bytes : ByteArray) : Except String (Array Table) := do
  let pkg ← Aiur.Tiling.Ixa.decodePackage (F := Nat) Goldilocks.order bytes
  return (Source.ofBytecode pkg.program.bytecode).fixedTables

/-- The cells where the mirror and Rust's dump differ, at most `limit` of them. -/
def differences (mine : Array Table) (rust : Array (Nat × Nat × Array (Array Nat)))
    (limit : Nat := 10) : Array String := Id.run do
  let mut out := #[]
  if mine.size != rust.size then
    out := out.push s!"{mine.size} tables, Rust has {rust.size}"
  for k in [0:min mine.size rust.size] do
    let t := mine[k]!
    let (h, w, rows) := rust[k]!
    if t.height != h || t.width != w || t.rows.size != rows.size then
      out := out.push s!"table {k}: {t.height}×{t.width} with {t.rows.size} rows, Rust {h}×{w} \
        with {rows.size} rows"
    else
      for r in [0:rows.size] do
        let mineRow := t.rows[r]!.map Goldilocks.toNat
        if mineRow != rows[r]! && out.size < limit then
          out := out.push s!"table {k} row {r}: {mineRow}, Rust {rows[r]!}"
  return out

/-- The words of a digest. -/
def words (d : Digest) : List UInt32 := [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

/-- Compare the mirror with the dump; with a key, run the shape check of the fixed traces and,
when `root` is set, the whole check of the key consumer. -/
def checkProgram (label : String) (package dump : System.FilePath) (key? : Option System.FilePath)
    (root : Bool) : IO (Array String) := do
  let t0 ← IO.monoMsNow
  let tables ← IO.ofExcept (tablesOf (← IO.FS.readBinFile package))
  let rust ← IO.ofExcept (parseDump (← IO.FS.readFile dump))
  let mut failures := (differences tables rust).map (s!"{label}: " ++ ·)
  let source ← IO.ofExcept (sourceOf (← IO.FS.readBinFile package))
  let shape := source.shapeOk
  IO.println s!"[fixed-tables] {label}: shapeOk {shape}"
  unless shape do
    failures := failures.push s!"{label}: a map's tables have rows of the wrong width (shapeOk)"
  IO.println s!"[fixed-tables] {label}: {tables.size} tables \
    {tables.map fun t => (t.height, t.width)}, compared with Rust in {(← IO.monoMsNow) - t0} ms"
  if let some keyPath := key? then
    let some key := CertiFri.P3.Wire.decodeKey (← IO.FS.readBinFile keyPath)
      | return failures.push s!"{label}: the key does not decode"
    let some sys := (Pinned.templateKey key).toPinnedSystem
      | return failures.push s!"{label}: the key's template has no pinned system"
    let T := fixedTrace sys tables
    let shape := Exec.Stark.fixedTraceOk sys T
    IO.println s!"[fixed-tables] {label}: fixedTraceOk {shape}"
    unless shape do failures := failures.push s!"{label}: fixedTraceOk rejects the fixed traces"
    if root then
      let t1 ← IO.monoMsNow
      let r ← IO.lazyPure fun _ => FixedKeygen.fixedRoot sys T
      let ms := (← IO.monoMsNow) - t1
      let commit := (key.preprocessedCommit.getD #[]).toList.map words
      IO.println s!"[fixed-tables] {label}: fixedRoot {words r} in {ms} ms; the key commits to \
        {commit}"
      unless fixedCheck key T do
        failures := failures.push s!"{label}: the key does not commit to the root of the traces"
  return failures

def run : IO UInt32 := do
  let mut failures ← checkProgram "fixed-tables" (fixtureDir / "fixed-tables.ixa")
    (fixtureDir / "fixed-tables.txt") none false
  failures := failures ++ (← checkProgram "fixed-tables-key" (fixtureDir / "fixed-tables-key.ixa")
    (fixtureDir / "fixed-tables-key.txt") (some (fixtureDir / "fixed-tables-key.vk")) true)
  let real := (← IO.getEnv "IX_FIXED_TABLES_REAL").getD ""
  for spec in (real.splitOn ",").filter (· != "") do
    let [pkg, dump, key] := spec.splitOn ":"
      | IO.eprintln "[fixed-tables] IX_FIXED_TABLES_REAL: expected package:tables:key"; return 1
    failures := failures ++ (← checkProgram pkg pkg dump (some key) true)
  for f in failures do IO.eprintln s!"[fixed-tables] {f}"
  return if failures.isEmpty then 0 else 1

end Tests.Ix.FixedTables
