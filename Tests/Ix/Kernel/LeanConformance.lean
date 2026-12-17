import Lean
import Std
import Ix.LeanExport

/-!
# Lean's own kernel on con-leche's end-to-end fixtures (report-only)

Upstream con-leche ships its end-to-end fixtures as `lean4export` NDJSON
streams (`tests/e2e/*.ndjson`). For each plain `.ndjson` file this runner
measures two things and compares them with a pinned table:

1. whether `Ix.LeanExport.importFile`, the repository's strict reader, loads
   it, and if not, the class of its refusal;
2. the verdict of the running Lean's kernel on the loaded constants, obtained
   with `Lean.Kernel.Environment.replay` into an empty kernel environment.
   `replay` sends every declaration to the kernel and checks that the
   stream's constructors and recursors are identical to the ones the kernel
   generates for the stream's inductives.

Each fixture runs in its own child process under a wall-clock limit, because
some fixtures were written to make checkers loop or exhaust resources. A
child that exceeds the limit is recorded as `timeout`; one that dies (a
panic, which children turn into an abort with `LEAN_ABORT_ON_PANIC=1`, or a
stack overflow) as `crash`; a kernel error that reports exhausted resources
(deep recursion, memory) as `limit` rather than `reject`. Children run with
`LEAN_NAT_MAX_SIZE` unset, so the kernel's default numeral size bound
applies. `timeout` depends on the machine's speed and load, and `limit` on
the stack size, so those rows are the least stable ones.

The pinned table `Tests/Fixtures/con-leche-e2e/lean-v4.34.1-verdicts.tsv` is
for con-leche commit `e3f386afa3429c9cae6e8f1280710eb23a120683` and
Lean v4.34.1. It also pins each fixture's git blob hash (computed with
`git hash-object --no-filters`), so a different fixture set is reported, and
carries upstream's expected exit code from `tests/e2e-expected.txt`
(0 accept, 1 reject, 2 decline, 3 error; `-` when the file has no row of its
own, as for fixtures used only in `--compare` runs).

The battery is report-only: every difference from the pinned table is
printed and the exit code is 0. Only infrastructure failures (a child that
cannot be spawned, an unreadable pinned table or fixture directory, a failed
hash) exit non-zero. Without a fixture directory the runner prints that it
was skipped and exits 0.

## Running

The fixture directory is the `tests/e2e` directory of a con-leche tree at
the pinned commit, given as the first argument or in `CON_LECHE_E2E`:

```
git -C <con-leche> archive e3f386afa tests/e2e tests/e2e-expected.txt | tar -x -C <dir>
lake env lean --run Tests/Ix/Kernel/LeanConformance.lean <dir>/tests/e2e
```

Options:
- `--pins <tsv>`: the pinned table (default: the path above, from the
  repository root);
- `--out <tsv>`: where to write the measured table (default: a fresh
  temporary file, whose path is printed);
- `--write <tsv>`: write the measured table in the pinned format instead of
  comparing, reading upstream's expected codes from `--expected <file>`
  (default: `e2e-expected.txt` next to the fixture directory);
- `--jobs <n>`: children run at once (default 16);
- `--timeout <s>`: wall-clock limit per child in seconds (default 60);
- `--child <file>`: measure one fixture and print one line
  `CONFORMANCE<TAB>load<TAB>verdict<TAB>message<TAB>detail`; this is what the
  driver spawns.

The pinned table is regenerated with

```
lake env lean --run Tests/Ix/Kernel/LeanConformance.lean <dir>/tests/e2e \
  --write Tests/Fixtures/con-leche-e2e/lean-v4.34.1-verdicts.tsv
```
-/

namespace Tests.Ix.Kernel.LeanConformance

open Lean

/-- The con-leche commit the pinned table describes. -/
def upstreamCommit : String := "e3f386afa3429c9cae6e8f1280710eb23a120683"

def defaultPins : System.FilePath := "Tests/Fixtures/con-leche-e2e/lean-v4.34.1-verdicts.tsv"

def fixtureEnvVar : String := "CON_LECHE_E2E"

def resultTag : String := "CONFORMANCE"

/-- Printed by a child once the stream has loaded, before the replay, so a
child that dies in the kernel is still known to have loaded. -/
def loadedTag : String := "LOADED"

open Elab Term in
/-- The path of this source file as it was given to `lean`, so the driver
can run itself again with `lean --run`. -/
elab "this_file%" : term => return mkStrLit (← getFileName)

def thisFile : String := this_file%

/-! ## Cells -/

/-- A TSV cell: tabs, line breaks and other control characters become
spaces and every other character outside printable ASCII becomes `?`, so no
escape sequence or bidirectional override in a fixture reaches the table or
the terminal; the value is trimmed and cut to `max` characters, and an empty
value becomes `-`. -/
def cell (s : String) (max : Nat := 160) : String :=
  let s := String.ofList (s.toList.map fun c =>
    if c.toNat < 0x20 || c.toNat == 0x7f then ' ' else if c.toNat > 0x7e then '?' else c)
  let s := (s.trimAscii.toString.take max).toString
  if s.isEmpty then "-" else s

/-- Digits become `#`, so a message class does not depend on indices,
counts or line numbers. -/
def undigit (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isDigit then '#' else c)

/-- Text between matching `'…'` or `` `…` `` quotes is dropped: those hold
the names of the fixture's declarations. -/
def unquote (s : String) : String :=
  go s.toList none []
where
  go : List Char → Option Char → List Char → String
    | [], _, acc => String.ofList acc.reverse
    | c :: cs, none, acc =>
      if c == '\'' || c == '`' then go cs (some c) acc else go cs none (c :: acc)
    | c :: cs, some q, acc => if c == q then go cs none acc else go cs (some q) acc

/-- `unquote`, with the spaces it leaves around a dropped name collapsed. -/
def dropNames (s : String) : String :=
  let words := (unquote s).splitOn " " |>.filter (!·.isEmpty)
  ((" ".intercalate words).replace " ," ",").replace " :" ":"

def firstLine (s : String) : String :=
  ((s.splitOn "\n").find? (!·.trimAscii.isEmpty)).getD ""

/-! ## The reader's refusals -/

/-- The class of a refusal by `Ix.LeanExport.importFile`, from its message
with the `path:line: ` prefix removed. -/
def loadClass (msg : String) : String :=
  if msg.startsWith "export format " then "format"
  else if msg.startsWith "exporter " || msg.startsWith "meta" || msg.startsWith "first record"
      || msg.contains "must be meta" || msg.contains "meta record" then "meta"
  else if msg.contains "out of sequence" then "index-order"
  else if msg.contains "is not defined yet" then "index-undefined"
  else if msg.contains "expected the fields" || msg.contains "expected one field" then "fields"
  else if msg.contains "is declared twice" then "duplicate"
  else if msg.contains "unknown kind" || msg.contains "unknown value"
      || msg.contains "unknown record" then "unknown-tag"
  else if msg.contains "metadata value" || msg.contains "mdata key" then "mdata"
  else if msg.contains "natVal" then "nat-literal"
  else if msg == "empty export" then "empty"
  else if msg.contains "no such file" || msg.contains "permission denied" then "unreadable"
  else "malformed"

/-- The reader's message without its `path:line: ` or `path: ` prefix. -/
def stripPath (path : String) (msg : String) : String :=
  if msg.startsWith (path ++ ":") then
    let rest := (msg.drop (path.length + 1)).toString.toList
    match rest.dropWhile Char.isDigit with
    | ':' :: ' ' :: tail =>
      if (rest.takeWhile Char.isDigit).isEmpty then msg else String.ofList tail
    | ' ' :: tail => String.ofList tail
    | _ => msg
  else msg

/-- The message column of a refusal: its first line, quoted names dropped,
digits removed, and for an unknown tag or value the value itself dropped. -/
def refusalMessage (msg : String) : String :=
  let line := firstLine msg
  let tags := ["unknown value", "unknown kind", "unknown record"]
  let line := match tags.find? (fun p => line.contains p) with
    | some p => (line.splitOn p).headD "" ++ p
    | none => line
  cell (undigit (dropNames line)) 100

/-! ## The kernel's verdict -/

/-- The message of a replay failure without the `while replaying declaration
'…':` frames that wrap it. -/
partial def innerMessage (msg : String) : String :=
  let msg := msg.trimAsciiStart.toString
  if msg.startsWith "while replaying declaration " then
    match msg.splitOn ":\n" with
    | _ :: rest@(_ :: _) => innerMessage (":\n".intercalate rest)
    | _ => msg
  else msg

/-- The class of a replay failure: the first line of the innermost message,
quoted names dropped, digits removed. For the checks `replay` itself makes,
the constant's name is dropped as well. -/
def messageClass (msg : String) : String :=
  let line := firstLine (innerMessage msg)
  let fixed := ["Invalid constructor", "Invalid recursor", "No such constructor",
    "No such recursor"]
  match fixed.find? (fun p => line.startsWith p) with
  | some p => p
  | none =>
    let line := if line.startsWith "(kernel) " then (line.drop 9).toString else line
    cell (undigit (dropNames line)) 100

/-- Resource exhaustion inside the kernel, reported as `limit` rather than
as a verdict on the input. -/
def isLimit (cls : String) : Bool :=
  cls.startsWith "deep recursion" || cls.contains "memory exceeded"
    || cls.contains "maximum recursion depth" || cls.contains "heartbeats"

/-- Measure one fixture and print the result line. -/
def child (path : System.FilePath) : IO UInt32 := do
  let out ← IO.getStdout
  let emit (load verdict message detail : String) : IO Unit := do
    out.putStrLn s!"{resultTag}\t{load}\t{verdict}\t{cell message}\t{cell detail 300}"
    out.flush
  let imported ← try
      pure (Except.ok (← Ix.LeanExport.importFile path))
    catch e => pure (Except.error (toString e))
  match imported with
  | .error e =>
    let msg := stripPath path.toString e
    emit (loadClass msg) "n/a" (refusalMessage msg) msg
    return 0
  | .ok imp =>
    out.putStrLn loadedTag
    out.flush
    let env ← mkEmptyEnvironment
    let consts : Std.HashMap Name ConstantInfo :=
      imp.constants.foldl (fun m (n, ci) => m.insert n ci) {}
    let result ← try
        discard <| env.toKernelEnv.replay consts
        pure none
      catch e => pure (some (toString e))
    match result with
    | none => emit "load" "accept" "-" s!"{imp.constants.size} constants"
    | some e =>
      let cls := messageClass e
      emit "load" (if isLimit cls then "limit" else "reject") cls (firstLine (innerMessage e))
    return 0

/-! ## Rows and tables -/

/-- One fixture's row. `blob` is the git blob hash of the file; `load` is
`load` or the refusal class; `verdict` is `accept`, `reject`, `limit`,
`timeout`, `crash`, or `n/a` when the stream did not load; `upstream` is
upstream's expected exit code or `-`. -/
structure Row where
  name : String
  blob : String
  load : String
  verdict : String
  message : String
  upstream : String
  detail : String := "-"
  ms : Nat := 0
  deriving Inhabited

def Row.pinned (r : Row) : String :=
  "\t".intercalate [r.name, r.blob, r.load, r.verdict, r.message, r.upstream]

def Row.measured (r : Row) : String :=
  "\t".intercalate [r.name, r.blob, r.load, r.verdict, r.message, r.upstream, toString r.ms,
    r.detail]

def pinnedColumns : String := "name\tblob\tload\tverdict\tmessage\tupstream"

def throwInfra (msg : String) : IO α := throw (IO.userError msg)

/-- Read a pinned table: `#` lines are comments, every other non-empty line
has the six pinned columns. -/
def readPins (path : System.FilePath) : IO (Array String × Std.HashMap String Row) := do
  let text ← try IO.FS.readFile path
    catch e => throwInfra s!"cannot read the pinned table {path}: {e}"
  let mut header := #[]
  let mut rows : Std.HashMap String Row := {}
  let mut n := 0
  for line in text.splitOn "\n" do
    n := n + 1
    if line.isEmpty then continue
    if line.startsWith "#" then header := header.push line; continue
    match line.splitOn "\t" with
    | [name, blob, load, verdict, message, upstream] =>
      if rows.contains name then throwInfra s!"{path}:{n}: {name} is pinned twice"
      rows := rows.insert name { name, blob, load, verdict, message, upstream }
    | _ => throwInfra s!"{path}:{n}: expected the columns {pinnedColumns}"
  return (header, rows)

/-- Upstream's expected exit codes: lines `<code> <fixture>`; `--compare`
lines and comments are skipped. -/
def readExpected (path : System.FilePath) : IO (Std.HashMap String String) := do
  let text ← try IO.FS.readFile path
    catch e => throwInfra s!"cannot read upstream's expectations {path}: {e}"
  let mut m : Std.HashMap String String := {}
  for line in text.splitOn "\n" do
    if line.startsWith "#" then continue
    match line.splitOn " " |>.filter (!·.isEmpty) with
    | [code, name] =>
      if name.startsWith "--" then continue
      if let some c := m[name]? then
        if c != code then throwInfra s!"{path}: {name} has expected codes {c} and {code}"
      m := m.insert name code
    | _ => continue
  return m

/-- Git blob hashes of `files`, in order. -/
def blobHashes (files : Array System.FilePath) : IO (Array String) := do
  if files.isEmpty then return #[]
  let args := #["hash-object", "--no-filters", "--"] ++ files.map (·.toString)
  let out ← try IO.Process.output { cmd := "git", args := args }
    catch e => throwInfra s!"cannot run git hash-object: {e}"
  unless out.exitCode == 0 do throwInfra s!"git hash-object failed: {out.stderr}"
  let hashes := (out.stdout.splitOn "\n").filter (!·.isEmpty) |>.toArray
  unless hashes.size == files.size do
    throwInfra s!"git hash-object printed {hashes.size} hashes for {files.size} files"
  return hashes

/-! ## The driver -/

abbrev ChildCfg : IO.Process.StdioConfig := { stdin := .null, stdout := .piped, stderr := .piped }

structure Running where
  idx : Nat
  proc : IO.Process.Child ChildCfg
  out : Task (Except IO.Error ByteArray)
  err : Task (Except IO.Error ByteArray)
  start : Nat
  timedOut : Bool := false

/-- How a child ended. -/
structure Outcome where
  exitCode : UInt32
  timedOut : Bool
  stdout : String
  stderr : String
  ms : Nat
  deriving Inhabited

def decode (r : Except IO.Error ByteArray) : String :=
  match r with
  | .ok b => (String.fromUTF8? b).getD "<output is not UTF-8>"
  | .error e => s!"<unreadable: {e}>"

/-- The command line that runs this file's `main` again: `lean --run` when
the runner is interpreted, the executable itself when it is compiled. -/
def selfCommand : IO (String × Array String) := do
  let app ← IO.appPath
  if app.fileStem == some "lean" then return (app.toString, #["--run", thisFile])
  return (app.toString, #[])

/-- Run `--child` on every file, `jobs` at a time, killing a child after
`timeoutMs`. -/
def runChildren (files : Array System.FilePath) (jobs timeoutMs : Nat) :
    IO (Array Outcome) := do
  let (cmd, pre) ← selfCommand
  let mut results : Array Outcome := Array.replicate files.size default
  let mut running : Array Running := #[]
  let mut next := 0
  let mut done := 0
  while done < files.size do
    while running.size < jobs && next < files.size do
      let args := pre ++ #["--child", files[next]!.toString]
      let spawnArgs : IO.Process.SpawnArgs := {
        cmd := cmd, args := args, stdin := .null, stdout := .piped, stderr := .piped,
        env := #[("LEAN_ABORT_ON_PANIC", some "1"), ("LEAN_NAT_MAX_SIZE", none)] }
      let proc : IO.Process.Child ChildCfg ← try IO.Process.spawn spawnArgs
        catch e => throwInfra s!"cannot spawn {cmd}: {e}"
      let out ← IO.asTask proc.stdout.readBinToEnd .dedicated
      let err ← IO.asTask proc.stderr.readBinToEnd .dedicated
      running := running.push { idx := next, proc, out, err, start := ← IO.monoMsNow }
      next := next + 1
    let now ← IO.monoMsNow
    let mut still : Array Running := #[]
    for r in running do
      match ← r.proc.tryWait with
      | some code =>
        let ms := now - r.start
        results := results.set! r.idx
          { exitCode := code, timedOut := r.timedOut, ms,
            stdout := decode (← IO.wait r.out), stderr := decode (← IO.wait r.err) }
        done := done + 1
      | none =>
        if !r.timedOut && now - r.start > timeoutMs then
          r.proc.kill
          still := still.push { r with timedOut := true, start := now - timeoutMs }
        else if r.timedOut && now - r.start > timeoutMs + 10000 then
          discard <| IO.Process.output { cmd := "kill", args := #["-KILL", toString r.proc.pid] }
          still := still.push r
        else still := still.push r
    running := still
    IO.sleep 20
  return results

/-- A row from a child's outcome. -/
def rowOf (name blob upstream : String) (o : Outcome) : Row :=
  let lines := o.stdout.splitOn "\n"
  let loaded := lines.contains loadedTag
  let result := lines.find? (·.startsWith (resultTag ++ "\t"))
  match result, o.timedOut with
  | some line, false =>
    match line.splitOn "\t" with
    | [_, load, verdict, message, detail] =>
      { name, blob, upstream, load, verdict, message, detail, ms := o.ms }
    | _ => { name, blob, upstream, load := "crash", verdict := "crash",
             message := "unreadable result line", detail := cell line 300, ms := o.ms }
  | _, true =>
    { name, blob, upstream, load := if loaded then "load" else "timeout",
      verdict := if loaded then "timeout" else "n/a", message := "-", ms := o.ms }
  | none, false =>
    let err := firstLine o.stderr
    { name, blob, upstream, load := if loaded then "load" else "crash", verdict := "crash",
      message := cell (undigit (dropNames err)) 100,
      detail := cell s!"exit {o.exitCode}: {err}" 300, ms := o.ms }

/-! ## The summary -/

def countBy (rows : Array Row) (key : Row → String) : Array (String × Nat) :=
  let m : Std.HashMap String Nat := rows.foldl (fun m r => m.alter (key r) fun
    | some n => some (n + 1) | none => some 1) {}
  m.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)

def printCounts (title : String) (counts : Array (String × Nat)) : IO Unit := do
  IO.println title
  for (k, n) in counts do IO.println s!"  {n}\t{k}"

def verdictOrder : List String := ["accept", "reject", "limit", "timeout", "crash"]
def upstreamOrder : List String := ["0", "1", "2", "3", "-"]

def summarize (rows : Array Row) : IO Unit := do
  IO.println s!"fixtures: {rows.size}"
  printCounts "load class:" (countBy rows (·.load))
  let loaded := rows.filter (·.load == "load")
  printCounts s!"Lean {Lean.versionString} verdict on the {loaded.size} loaded:"
    (countBy loaded (·.verdict))
  printCounts "rejection classes:" (countBy (loaded.filter (·.verdict == "reject")) (·.message))
  IO.println "cross-tab, loaded fixtures (rows: Lean verdict; columns: upstream's expected code):"
  IO.println s!"  verdict\t{"\t".intercalate upstreamOrder}"
  for v in verdictOrder do
    let cells := upstreamOrder.map fun u =>
      toString (loaded.filter fun r => r.verdict == v && r.upstream == u).size
    IO.println s!"  {v}\t{"\t".intercalate cells}"
  IO.println "cross-tab, refused fixtures (rows: load class; columns: upstream's expected code):"
  for (cls, _) in countBy (rows.filter (·.load != "load")) (·.load) do
    let cells := upstreamOrder.map fun u =>
      toString (rows.filter fun r => r.load == cls && r.upstream == u).size
    IO.println s!"  {cls}\t{"\t".intercalate cells}"
  let acceptVsReject := loaded.filter fun r => r.verdict == "accept" && r.upstream == "1"
  IO.println s!"Lean accepts, upstream expects reject (1): {acceptVsReject.size}"
  for r in acceptVsReject do IO.println s!"  {r.name}"
  let rejectVsAccept := loaded.filter fun r => r.verdict == "reject" && r.upstream == "0"
  IO.println s!"Lean rejects, upstream expects accept (0): {rejectVsAccept.size}"
  for r in rejectVsAccept do IO.println s!"  {r.name}\t{r.message}"

/-- Print every difference between the measured rows and the pinned ones. -/
def compare (rows : Array Row) (header : Array String) (pins : Std.HashMap String Row) :
    IO Nat := do
  let mut diffs := 0
  let leanLine := s!"# lean: {Lean.versionString} {Lean.githash}"
  unless header.contains leanLine do
    IO.println s!"note: the pinned table was not written by this Lean ({leanLine.drop 2})"
  for r in rows do
    match pins[r.name]? with
    | none =>
      diffs := diffs + 1
      IO.println s!"DIFF {r.name}: not in the pinned table"
    | some p =>
      for (field, got, want) in [("blob", r.blob, p.blob), ("load", r.load, p.load),
          ("verdict", r.verdict, p.verdict), ("message", r.message, p.message)] do
        if got != want then
          diffs := diffs + 1
          IO.println s!"DIFF {r.name}: {field} {got}, pinned {want}"
  let names : Std.HashSet String := rows.foldl (fun s r => s.insert r.name) {}
  for (n, _) in pins.toArray.qsort (·.1 < ·.1) do
    unless names.contains n do
      diffs := diffs + 1
      IO.println s!"DIFF {n}: pinned, but not in the fixture directory"
  return diffs

/-! ## Entry point -/

structure Options where
  dir : Option System.FilePath := none
  pins : System.FilePath := defaultPins
  out : Option System.FilePath := none
  write : Option System.FilePath := none
  expected : Option System.FilePath := none
  jobs : Nat := 16
  timeoutS : Nat := 60

def parseNat (flag v : String) : IO Nat :=
  match v.toNat? with
  | some n => if n == 0 then throwInfra s!"{flag}: must be positive" else pure n
  | none => throwInfra s!"{flag}: not a number: {v}"

partial def parseArgs : List String → Options → IO Options
  | [], o => pure o
  | "--pins" :: v :: rest, o => parseArgs rest { o with pins := v }
  | "--out" :: v :: rest, o => parseArgs rest { o with out := some v }
  | "--write" :: v :: rest, o => parseArgs rest { o with write := some v }
  | "--expected" :: v :: rest, o => parseArgs rest { o with expected := some v }
  | "--jobs" :: v :: rest, o => do parseArgs rest { o with jobs := ← parseNat "--jobs" v }
  | "--timeout" :: v :: rest, o => do parseArgs rest { o with timeoutS := ← parseNat "--timeout" v }
  | a :: rest, o =>
    if a.startsWith "--" then throwInfra s!"unknown option {a}"
    else if o.dir.isSome then throwInfra s!"a second fixture directory: {a}"
    else parseArgs rest { o with dir := some a }

def fixtures (dir : System.FilePath) : IO (Array System.FilePath) := do
  unless ← dir.isDir do throwInfra s!"not a directory: {dir}"
  let entries ← dir.readDir
  let files := entries.filter fun e => e.fileName.endsWith ".ndjson"
  return (files.map (·.path)).qsort (·.toString < ·.toString)

def driver (o : Options) (dir : System.FilePath) : IO UInt32 := do
  let files ← fixtures dir
  let hashes ← blobHashes files
  let (pinHeader, pins) ← if o.write.isSome then pure (#[], {}) else readPins o.pins
  let expected ← match o.write, o.expected with
    | _, some e => readExpected e
    | some _, none => readExpected (dir / ".." / "e2e-expected.txt")
    | none, none => pure {}
  let start ← IO.monoMsNow
  let outcomes ← runChildren files o.jobs (o.timeoutS * 1000)
  let wall := (← IO.monoMsNow) - start
  let rows := (files.zip (hashes.zip outcomes)).map fun (f, h, oc) =>
    let name := f.fileName.getD f.toString
    let upstream := if o.write.isSome || o.expected.isSome then expected.getD name "-"
      else (pins[name]?.map (·.upstream)).getD "-"
    rowOf name h upstream oc
  let outPath ← match o.out with
    | some p => pure p
    | none => do
      let (h, p) ← IO.FS.createTempFile
      h.flush
      pure p
  IO.FS.writeFile outPath ("\n".intercalate
    ((s!"{pinnedColumns}\tms\tdetail" :: (rows.map Row.measured).toList)) ++ "\n")
  IO.println s!"measured table: {outPath}"
  let seconds := s!"{wall / 1000}.{(toString (wall % 1000 + 1000)).drop 1}"
  IO.println s!"wall time: {seconds} s for {files.size} children, {o.jobs} at a time, \
    limit {o.timeoutS} s"
  summarize rows
  match o.write with
  | some w =>
    let header := [
      s!"# Lean {Lean.versionString}'s kernel on con-leche's end-to-end fixtures.",
      s!"# upstream: con-leche {upstreamCommit} tests/e2e/*.ndjson",
      s!"# lean: {Lean.versionString} {Lean.githash}",
      s!"# reader: Ix.LeanExport.importFile; verdict: Lean.Kernel.Environment.replay into \
        an empty environment, limit {o.timeoutS} s per fixture",
      "# upstream column: expected exit code in con-leche tests/e2e-expected.txt \
        (0 accept, 1 reject, 2 decline, 3 error; - no row)",
      "# regenerate: lake env lean --run Tests/Ix/Kernel/LeanConformance.lean \
        <con-leche>/tests/e2e --write Tests/Fixtures/con-leche-e2e/lean-v4.34.1-verdicts.tsv",
      s!"# {pinnedColumns}"]
    IO.FS.writeFile w ("\n".intercalate (header ++ (rows.map Row.pinned).toList) ++ "\n")
    IO.println s!"wrote the pinned table {w}"
  | none =>
    let diffs ← compare rows pinHeader pins
    IO.println s!"differences from the pinned table: {diffs} (report-only)"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--child", f] => child f
  | _ =>
    let o ← parseArgs args {}
    let dir : Option System.FilePath ← match o.dir with
      | some d => pure (some d)
      | none => do
        match ← IO.getEnv fixtureEnvVar with
        | some d => pure (if d.isEmpty then none else some ⟨d⟩)
        | none => pure none
    match dir with
    | none =>
      IO.println s!"LeanConformance: skipped: no fixture directory (give con-leche's \
        tests/e2e as the first argument or in {fixtureEnvVar})"
      return 0
    | some d => driver o d

end Tests.Ix.Kernel.LeanConformance

def main (args : List String) : IO UInt32 := Tests.Ix.Kernel.LeanConformance.main args
