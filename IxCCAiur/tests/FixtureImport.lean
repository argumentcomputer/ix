import Ix.LeanExport

/-! # Reading upstream `con-leche` end-to-end fixtures with `Ix.LeanExport`

Every `*.ndjson` file under `$E1_FIXTURE_DIR`, a checkout of upstream con-leche's `tests/e2e/`,
is read with `Ix.LeanExport.importFile` (with the variable unset, nothing is read). The file
prints, per file, whether it loads, with the constant count or the refusal, and a summary of
the refusals grouped by their message with line-specific details removed. Nothing is compiled
or checked.

```
E1_FIXTURE_DIR=<con-leche>/tests/e2e lake -d IxCCAiur env lean IxCCAiur/tests/FixtureImport.lean
```
-/

namespace E1Import

/-- A refusal message with the path, line number and numbers removed, for grouping. -/
def refusalClass (msg : String) : String :=
  let afterPath := match msg.splitOn ".ndjson" with
    | _ :: rest => ".ndjson".intercalate rest
    | [] => msg
  let noDigits := String.ofList (afterPath.toList.map fun c => if c.isDigit then '#' else c)
  (noDigits.take 90).toString

def run : IO Unit := do
  let some dir ← IO.getEnv "E1_FIXTURE_DIR"
    | IO.println "E1_FIXTURE_DIR is not set: nothing read"
  let files := (← System.FilePath.readDir dir).filter (·.fileName.endsWith ".ndjson")
  let files := files.qsort (·.fileName < ·.fileName)
  let mut ok := 0
  let mut classes : Std.HashMap String (Nat × String) := {}
  let mut lines : Array String := #[]
  for f in files do
    try
      let im ← Ix.LeanExport.importFile f.path
      ok := ok + 1
      lines := lines.push s!"load   {f.fileName} ({im.constants.size} constants)"
    catch e =>
      let msg := toString e
      let c := refusalClass msg
      let (n, ex) := classes.getD c (0, f.fileName)
      classes := classes.insert c (n + 1, ex)
      lines := lines.push s!"refuse {f.fileName}: {(msg.replace "\n" " ").take 160}"
  if (← IO.getEnv "E1_IMPORT_VERBOSE") == some "1" then
    for l in lines do IO.println l
  IO.println s!"files {files.size}, load {ok}, refuse {files.size - ok}"
  IO.println "| refusal (digits as #) | files | example |"
  IO.println "| --- | --- | --- |"
  for (c, (n, ex)) in classes.toList.mergeSort (fun a b => a.2.1 ≥ b.2.1) do
    IO.println s!"| {c} | {n} | {ex} |"

end E1Import

#eval E1Import.run
