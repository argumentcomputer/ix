import Runner.Build
import Runner.Measure
import Runner.Provenance
import Runner.Stats

/-! # `bench-peers`: IxCC against peer compilers on the K1–K5 ladder

The comparison of `../comparisons/README.md`. Every row compiles the same
computation, the fixture's Lean `entry` ([fixtures](../fixtures/README.md)):

| Row | Source | Build |
| --- | --- | --- |
| `ixcc` | the fixture's closure, frozen by `freeze` | `ixcc compile` (certificate replay, `--rc auto`) |
| `ixcc-opt` (diagnostic) | same | `ixcc compile --uncertified --opt` |
| `ixcc-bignat` (diagnostic, K4–K5) | same | `ixcc compile --uncertified --bignat` |
| `lean-clang` | the fixture's Lean file | `lean -c`, `leanc -O3 -DNDEBUG` (unhardened) |
| `clang-O2`, `clang-O3`, `gcc-O2`, `gcc-O3` | the fixture's C/C++ twin | the manifest's command at that level (unhardened) |
| `compcert` | the C twin (C only) | `ccomp -O` |
| `ocaml`, `oxcaml` | `twins/<f>/<f>.ml` | `ocamlfind ocamlopt -O3` (OCaml 5.4 flambda; OxCaml 5.4.0+ox) |
| `cakeml` | `twins/<f>/<f>.cml` | `cake --target=x64 --reg_alg=2 --gc=simple`, linked with the release's `basis_ffi.c` |

Subcommands, run from `IxCC/benchmarks/runner` inside the root development
shell and `comparisons/shell.nix` (which export the `BENCH_*` compilers):

- `freeze OUT [--ix PATH]`: each fixture's closure of `entry` with its
  equation sidecar, as `lake exe corpus rebuild` freezes a family
  (`ix compile --anon` and a named twin, names resolved with `ix addr-of`).
- `build OUT`: every selected row's process-profile program, and for K1
  its entry-profile program; `OUT/build.json` records each outcome
  (`built`, `declined`, `rejected`, `unsupported`, `failed`) with its
  commands, digests and sizes.
- `check OUT [--bench]`: every program at the test arguments (and with
  `--bench` the bench arguments) against the fixture's oracle;
  `OUT/check.json`. Only rows that pass at bench size are measured.
- `calibrate OUT`: entry-profile repetitions per row (K1).
- `measure OUT --profile process|entry`: paired, randomised blocks on one
  pinned CPU; every output is compared with `bench_expected`; samples are
  appended to `OUT/<profile>-samples.jsonl` as they are taken.
- `report OUT`: `report.md`, `report.json` and `paper-table.tex`. -/

namespace Peers

open Lean System Runner

/-! ## Paths, tools and rows -/

def fixturesRoot : FilePath := "../fixtures"
def comparisonsDir : FilePath := "../comparisons"

def env? (name : String) : IO (Option String) := do
  match ← IO.getEnv name with
  | some v => return if v.isEmpty then none else some v
  | none => return none

def needEnv (name : String) : IO String := do
  match ← env? name with
  | some v => return v
  | none => throw (IO.userError s!"{name} is not set: run inside IxCC/benchmarks/comparisons/shell.nix")

inductive Kind where
  | ixcc (flags : List String) (bignat : Bool)
  | leanClang
  | cc (gcc : Bool) (level : String)
  | compcert
  | ocaml (ox : Bool)
  | cakeml
  deriving Repr, BEq, Inhabited

structure RowDef where
  name : String
  kind : Kind
  diagnostic : Bool := false
  note : String
  deriving Inhabited

def rowDefs : List RowDef := [
  { name := "ixcc", kind := .ixcc [] false,
    note := "certified: ixcc compile with certificate replay, --rc auto" },
  { name := "ixcc-opt", kind := .ixcc ["--uncertified", "--opt"] false, diagnostic := true,
    note := "not covered by certificate replay: ixcc compile --uncertified --opt" },
  { name := "ixcc-bignat", kind := .ixcc ["--uncertified", "--bignat"] true, diagnostic := true,
    note := "not covered by certificate replay: ixcc compile --uncertified --bignat (K4-K5)" },
  { name := "lean-clang", kind := .leanClang, note := "lean -c; leanc -O3 -DNDEBUG, unhardened" },
  { name := "clang-O2", kind := .cc false "-O2", note := "the C/C++ twin, clang -O2, unhardened" },
  { name := "clang-O3", kind := .cc false "-O3", note := "the C/C++ twin, clang -O3, unhardened" },
  { name := "gcc-O2", kind := .cc true "-O2", note := "the C/C++ twin, gcc -O2, unhardened" },
  { name := "gcc-O3", kind := .cc true "-O3", note := "the C/C++ twin, gcc -O3, unhardened" },
  { name := "compcert", kind := .compcert, note := "the C twin, CompCert ccomp -O -fstruct-passing" },
  { name := "ocaml", kind := .ocaml false, note := "the OCaml twin, OCaml 5.4 flambda, ocamlopt -O3" },
  { name := "oxcaml", kind := .ocaml true, note := "the OCaml twin, OxCaml 5.4.0+ox, ocamlopt -O3" },
  { name := "cakeml", kind := .cakeml, note := "the CakeML twin, CakeML v3479 bootstrap compiler" }]

def defaultRows : List String :=
  ["ixcc", "ixcc-opt", "ixcc-bignat", "lean-clang", "clang-O2", "gcc-O2", "compcert", "ocaml", "oxcaml", "cakeml"]

def rowDef? (name : String) : Option RowDef := rowDefs.find? (·.name == name)

structure POpts where
  fixtures : Option (List String) := none
  rows : List String := defaultRows
  closures : Option FilePath := none
  ixcc : String := "../../.lake/build/bin/ixcc"
  ix : String := "../../../.lake/build/bin/ix"
  bignatLib : Option String := none
  oxcaml : Option FilePath := none
  stack : Nat := 4294967296
  region : Nat := 34359738368
  cpu : Nat := 2
  checkCpu : Nat := 63
  blocks : Nat := 10
  timeout : Nat := 900
  bench : Bool := false
  gate : Option Gate := none
  targetMs : Nat := 250
  benchLimitS : Nat := 600
  profile : String := "process"
  rawArgs : List String := []

def POpts.selects (o : POpts) (f : Fixture) : Bool := o.fixtures.all (·.contains f.name)

def closuresDir (o : POpts) (out : FilePath) : FilePath := o.closures.getD (out / "closures")

/-- The entry's result type, the text after its last arrow. -/
def resultType (f : Fixture) : String :=
  ((f.entryType.splitOn "→").getLast?.getD "").trimAscii.toString

def isK1 (f : Fixture) : Bool := f.rung == "K1"

/-- How the `ixcc` rows print the fixture's result: the standalone
executable for a `Nat`, the C harness (`comparisons/ixcc_harness.c`) with a
decoder otherwise. -/
def harnessMacro? (f : Fixture) : Option String :=
  match resultType f with
  | "Nat" => none
  | "Nat × Nat" => some "RET_PAIR"
  | "ByteArray" => some "RET_BLAKE3"
  | _ => if f.name == "binarytrees" then some "RET_BINARYTREES" else some "RET_UNSUPPORTED"

/-! ## Process helpers -/

def trim (s : String) : String := s.trimAscii.toString

def exec (cmd : String) (args : List String) (cwd : Option FilePath := none)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output { cmd, args := args.toArray, cwd, env }

def firstLines (text : String) (n : Nat := 12) : String :=
  "\n".intercalate ((text.splitOn "\n").take n)

def timed (act : IO α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let a ← act
  let t1 ← IO.monoNanosNow
  return (a, (t1 - t0).toFloat / 1e6)

def fileSize (p : FilePath) : IO (Option Nat) := do
  try return some (← p.metadata).byteSize.toNat catch _ => return none

/-- The `.text` size of an ELF file with section headers (`size -A`). -/
def textBytes (p : FilePath) : IO (Option Nat) := do
  try
    let o ← exec "size" ["-A", p.toString]
    if o.exitCode != 0 then return none
    -- `.text` and the per-function `.text.*` sections (Lean's C, `-ffunction-sections`)
    let mut total : Option Nat := none
    for line in o.stdout.splitOn "\n" do
      match (line.splitOn " ").filter (!·.isEmpty) with
      | name :: n :: _ =>
        if name == ".text" || name.startsWith ".text." then
          if let some k := n.toNat? then total := some (total.getD 0 + k)
      | _ => pure ()
    return total
  catch _ => return none

def versionLine (cmd : String) (args : List String) (env : Array (String × Option String) := #[]) :
    IO String := do
  try
    let o ← exec cmd args (env := env)
    return trim (((o.stdout ++ o.stderr).splitOn "\n").headD "")
  catch _ => return "unavailable"

/-! ## Freezing closures -/

def strField (j : Json) (k : String) : IO String := IO.ofExcept ((j.getObjValD k).getStr?)
def arrField (j : Json) (k : String) : IO (Array Json) :=
  match (j.getObjValD k).getArr? with
  | .ok a => pure a
  | .error _ => pure #[]
def readJson (p : FilePath) : IO Json := do IO.ofExcept (Json.parse (← IO.FS.readFile p))

def isHex64 (s : String) : Bool := s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Freeze one fixture's closure of `entry`, as `IxCCTests/Corpus/Build.lean`'s
`rebuildFixture` does for a corpus family without a resource profile. -/
def freezeOne (ix : String) (dir : FilePath) (f : Fixture) : IO Json := do
  let work := dir / "work" / f.name
  IO.FS.createDirAll work
  let anonIxe := dir / s!"{f.name}.ixe"
  let anonEqs := work / "anon.equations.json"
  let namedIxe := work / "named.ixe"
  let namedEqs := work / "named.equations.json"
  let cwd ← IO.FS.realPath fixturesRoot
  let common := ["compile", "--no-build", "--consts", f.entryName]
  let run1 (label : String) (args : List String) : IO (String × Float) := do
    let (o, ms) ← timed (exec ix args (cwd := some cwd))
    IO.FS.writeFile (work / s!"{label}.log") (o.stdout ++ o.stderr)
    if o.exitCode != 0 then
      throw (IO.userError s!"{f.name}: ix {label} exited {o.exitCode}:\n{firstLines o.stderr 30}")
    return (o.stdout, ms)
  let (_, anonMs) ← run1 "anon" (common ++ ["--anon", "--out", anonIxe.toString,
    "--equations-out", anonEqs.toString, f.lean])
  let (_, namedMs) ← run1 "named" (common ++ ["--out", namedIxe.toString,
    "--equations-out", namedEqs.toString, f.lean])
  let anon ← readJson anonEqs
  let named ← readJson namedEqs
  unless anon == named do
    throw (IO.userError s!"{f.name}: the anonymous and named closures' equation lists differ")
  unless (← strField named "format") == "ix/compile-equations/2" do
    throw (IO.userError s!"{f.name}: unexpected ix equations format")
  let pairs ← arrField named "equations"
  let theorems ← arrField named "theorems"
  let mut names : List String := [f.entryName]
  for p in pairs do names := names ++ [← strField p "definition", ← strField p "equation"]
  for t in theorems do names := names ++ [← strField t "subject", ← strField t "theorem"]
  names := names.eraseDups.mergeSort (· ≤ ·)
  let mut addr : List (String × String) := []
  for n in names do
    let o ← exec ix ["addr-of", "--ixe", namedIxe.toString, n] (cwd := some cwd)
    let a := trim (((o.stdout.splitOn "\n").filter (!·.trimAscii.isEmpty)).getLast?.getD "")
    unless o.exitCode == 0 && isHex64 a do
      throw (IO.userError s!"{f.name}: ix addr-of {n} printed {o.stdout}{o.stderr}")
    addr := addr ++ [(n, a)]
  let lookup (n : String) : String := ((addr.find? (·.1 == n)).map (·.2)).getD ""
  let eqRows ← pairs.mapM fun p => do
    let d ← strField p "definition"
    let e ← strField p "equation"
    return Json.mkObj [("definition", .str d), ("definition_address", .str (lookup d)),
      ("equation", .str e), ("equation_address", .str (lookup e))]
  let thmRows ← theorems.mapM fun t => do
    let s ← strField t "subject"
    let n ← strField t "theorem"
    return Json.mkObj [("kind", .str (← strField t "kind")), ("subject", .str s),
      ("subject_address", .str (lookup s)), ("theorem", .str n), ("theorem_address", .str (lookup n))]
  let failures := (named.getObjVal? "failures").toOption.getD (.arr #[])
  let sidecar := Json.mkObj ([("format", .str "ixcc/k1-equations/1"), ("source", .str f.lean),
      ("roots", .arr #[Json.mkObj [("name", .str f.entryName), ("address", .str (lookup f.entryName))]]),
      ("equations", .arr eqRows)] ++
    (if thmRows.isEmpty then [] else [("theorems", .arr thmRows)]) ++ [("failures", failures)])
  IO.FS.writeFile (dir / s!"{f.name}.equations.json") (sidecar.pretty ++ "\n")
  let ixeBytes ← IO.FS.readBinFile anonIxe
  IO.println s!"froze {f.name}: {ixeBytes.size} B, {pairs.size} equations, {thmRows.size} word theorems"
  return Json.mkObj [("fixture", .str f.name), ("source", .str f.lean),
    ("source_sha256", .str (← sha256File (cwd / f.lean))),
    ("closure_sha256", .str (← sha256File anonIxe)), ("closure_bytes", toJson ixeBytes.size),
    ("equations_sha256", .str (← sha256File (dir / s!"{f.name}.equations.json"))),
    ("named_sha256", .str (← sha256File namedIxe)),
    ("equations", toJson pairs.size), ("word_theorems", toJson thmRows.size),
    ("failures", toJson ((failures.getArr?.toOption.getD #[]).size)),
    ("anon_ms", toJson anonMs), ("named_ms", toJson namedMs)]

def cmdFreeze (manifest : Manifest) (out : FilePath) (o : POpts) : IO Unit := do
  let dir := closuresDir o out
  IO.FS.createDirAll dir
  let ix ← IO.FS.realPath (FilePath.mk o.ix)
  let mut recs : Array Json := #[]
  let mut failed : Array String := #[]
  for f in manifest.fixtures.filter o.selects do
    try recs := recs.push (← freezeOne ix.toString dir f)
    catch e =>
      IO.eprintln s!"freeze {f.name}: {e}"
      failed := failed.push f.name
  let (commit, dirty) ← gitProvenance "../../.."
  IO.FS.writeFile (dir / "closures.json") ((Json.mkObj [
    ("format", .str "ixcc/bench-peers-closures/1"),
    ("ix", .str ix.toString), ("ix_sha256", .str (← sha256File ix)),
    ("ix_version", .str (← versionLine ix.toString ["--version"])),
    ("repository", .str commit), ("dirty", toJson dirty),
    ("producer", .str "ix compile --no-build --consts entry [--anon] --out X --equations-out Y SRC; ix addr-of --ixe NAMED NAME"),
    ("closures", .arr recs), ("failed", toJson failed)]).pretty ++ "\n")
  unless failed.isEmpty do throw (IO.userError s!"could not freeze {failed.toList}")

/-! ## Build -/

structure Rec where
  fixture : String
  rung : String
  row : String
  profile : String
  status : String
  detail : String := ""
  binary : Option String := none
  prefixArgs : List String := []
  env : List (String × String) := []
  unset : List String := []
  commands : Array (List String) := #[]
  compileMs : Option Float := none
  sha256 : Option String := none
  textBytes : Option Nat := none
  fileBytes : Option Nat := none
  artifact : String := ""
  deriving Inhabited

def optJ [ToJson α] : Option α → Json
  | some a => toJson a
  | none => .null

def Rec.json (r : Rec) : Json := Json.mkObj [
  ("fixture", .str r.fixture), ("rung", .str r.rung), ("row", .str r.row), ("profile", .str r.profile),
  ("status", .str r.status), ("detail", .str r.detail), ("binary", optJ r.binary),
  ("prefix_args", toJson r.prefixArgs),
  ("env", Json.mkObj (r.env.map fun (k, v) => (k, Json.str v))), ("unset", toJson r.unset),
  ("commands", Json.arr (r.commands.map toJson)), ("compile_ms", optJ r.compileMs),
  ("sha256", optJ r.sha256), ("text_bytes", optJ r.textBytes), ("file_bytes", optJ r.fileBytes),
  ("artifact", .str r.artifact)]

def Rec.parse (j : Json) : Except String Rec := do
  let s (k : String) : Except String String := (j.getObjValD k).getStr?
  let envObj := (j.getObjValD "env").getObj?.toOption
  let env := match envObj with
    | some m => m.toList.filterMap fun (k, v) => (v.getStr?.toOption).map (k, ·)
    | none => []
  return {
    fixture := ← s "fixture", rung := ← s "rung", row := ← s "row", profile := ← s "profile",
    status := ← s "status", detail := (s "detail").toOption.getD "",
    binary := (s "binary").toOption,
    prefixArgs := ((j.getObjValD "prefix_args").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption),
    env, unset := ((j.getObjValD "unset").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption),
    artifact := (s "artifact").toOption.getD "" }

def Rec.runEnv (r : Rec) : Array (String × Option String) :=
  (r.env.map fun (k, v) => (k, some v)).toArray ++ (r.unset.map fun k => (k, none)).toArray

/-- A failure as a record instead of an exception: the row is left out. -/
def attempt (base : Rec) (act : IO Rec) : IO Rec := do
  try act catch e => return { base with status := "failed", detail := firstLines (toString e) 40 }

def finish (r : Rec) (bin : FilePath) : IO Rec := do
  unless ← bin.pathExists do
    return { r with status := "failed", detail := s!"{bin} was not written" }
  let tb ← if r.textBytes.isSome then pure r.textBytes else textBytes bin
  return { r with
    status := "built", binary := some (← IO.FS.realPath bin).toString,
    sha256 := some (← sha256File bin), fileBytes := ← fileSize bin, textBytes := tb }

/-- Run a build step, recording its command; a nonzero exit throws. -/
def step (cmds : IO.Ref (Array (List String))) (cmd : String) (args : List String)
    (cwd : Option FilePath := none) (env : Array (String × Option String) := #[]) : IO String := do
  cmds.modify (·.push (cmd :: args))
  let o ← exec cmd args cwd env
  if o.exitCode != 0 then
    throw (IO.userError s!"{cmd} exited {o.exitCode}:\n{firstLines (o.stderr ++ o.stdout) 40}")
  return o.stdout

def unhardened : Array (String × Option String) := #[("NIX_HARDENING_ENABLE", some "")]

def gmpFlags : IO (List String) := do
  let inc ← needEnv "BENCH_GMP_INCLUDE"
  let lib ← needEnv "BENCH_GMP_LIB"
  return [s!"-I{inc}", s!"-L{lib}", s!"-Wl,-rpath,{lib}"]

/-- The twin's compile command at `level` with compiler `cc`. -/
def twinArgs (f : Fixture) (level : String) (src out : FilePath) : IO (List String) := do
  let command := expand f.twin.compile [("src", src.toString), ("out", out.toString)]
  let args := command.tail!.flatMap fun w => if w == "-O2" || w == "-O3" then level :: omitFpFlags else [w]
  let args := if args.contains level then args else level :: omitFpFlags ++ args
  if args.contains "-lgmp" then
    let g ← gmpFlags
    return args.flatMap fun w => if w == "-lgmp" then g ++ [w] else [w]
  return args

def isCxx (f : Fixture) : Bool := f.twin.language != "c" && (f.twin.path.endsWith ".cpp" || f.twin.language.startsWith "c++" || f.twin.language == "cpp")

/-- Optional per-fixture runtime variables of a twin language
(`twins/<lang>/env.json`: `{"default": {...}, "<fixture>": {...}}`). -/
def twinEnv (lang : String) (f : Fixture) : IO (List (String × String)) := do
  let p := comparisonsDir / "twins" / lang / "env.json"
  unless ← p.pathExists do return []
  let j ← readJson p
  let get (k : String) : List (String × String) :=
    match (j.getObjValD k).getObj? with
    | .ok m => m.toList.filterMap fun (k, v) => (v.getStr?.toOption).map (k, ·)
    | .error _ => []
  let d := get "default"
  let s := get f.name
  return (d.filter fun (k, _) => !(s.any (·.1 == k))) ++ s

structure Ctx where
  manifest : Manifest
  out : FilePath
  o : POpts
  launch : FilePath
  runnerEntry : FilePath
  clang : String
  gcc : String
  driverObj : FilePath
  driverProcessObj : FilePath

def binOf (c : Ctx) (profile row : String) (f : Fixture) : FilePath :=
  c.out / (if profile == "entry" then "entry" else "bin") / row / f.name

def objDir (c : Ctx) (row : String) (f : Fixture) : FilePath := c.out / "obj" / row / f.name

/-- `ixcc compile` of the fixture's frozen closure: the object, and the
standalone executable for a `Nat` result or the C harness otherwise. -/
def buildIxcc (c : Ctx) (rd : RowDef) (flags : List String) (bignat : Bool) (f : Fixture) :
    IO (List Rec) := do
  let base : Rec := { fixture := f.name, rung := f.rung, row := rd.name, profile := "process", status := "" }
  if bignat && !(f.rung == "K4" || f.rung == "K5") then return []
  let dir := closuresDir c.o c.out
  let closure := dir / s!"{f.name}.ixe"
  let eqs := dir / s!"{f.name}.equations.json"
  unless ← closure.pathExists do
    return [{ base with status := "failed", detail := s!"no frozen closure {closure} (run freeze)" }]
  let od := objDir c rd.name f
  IO.FS.createDirAll od
  let obj := od / s!"{f.name}.o"
  let bin := binOf c "process" rd.name f
  IO.FS.createDirAll (bin.parent.getD c.out)
  for p in [obj, bin] do unlinkIfExists p
  let macro? := harnessMacro? f
  let libFlags := if bignat then (match c.o.bignatLib with | some l => ["--bignat-lib", l] | none => []) else []
  let exeFlags := if macro?.isNone then ["--exe", bin.toString, "--stack", toString c.o.stack,
    "--region", toString c.o.region] else []
  let args := ["compile", closure.toString, "--equations", eqs.toString, "--root", f.entryName,
    "-o", obj.toString] ++ exeFlags ++ flags ++ libFlags ++ ["--stats"]
  let (o, ms) ← timed (exec c.o.ixcc args (env := #[("IX_BIGNAT_LIB", c.o.bignatLib)]))
  IO.FS.writeFile (od / "compile.stdout") o.stdout
  IO.FS.writeFile (od / "compile.stderr") o.stderr
  let rec0 : Rec := { base with
    commands := #[c.o.ixcc :: args], compileMs := some ms,
    textBytes := ← textBytes obj }
  let status := match o.exitCode with
    | 0 => "built" | 1 => "declined" | 6 => "declined (kernel limit)" | 3 => "rejected"
    | 2 => "failed (usage)" | _ => s!"failed (exit {o.exitCode})"
  if o.exitCode != 0 then
    return [{ rec0 with status, detail := firstLines o.stderr 20 }]
  let process ← match macro? with
    | none => finish { rec0 with artifact := "standalone --exe" } bin
    | some "RET_UNSUPPORTED" =>
      pure { rec0 with status := "unsupported", detail := s!"no harness decoder for {resultType f}" }
    | some m => attempt rec0 do
      let cmds ← IO.mkRef rec0.commands
      let harness ← IO.FS.realPath (comparisonsDir / "ixcc_harness.c")
      let _ ← step cmds c.gcc (["-O2"] ++ omitFpFlags ++ [s!"-D{m}", harness.toString, obj.toString,
        "-o", bin.toString]) (env := unhardened)
      finish { rec0 with commands := ← cmds.get, artifact := s!"ixcc_harness.c -D{m}" } bin
  let mut recs := [process]
  -- K1 entry profile: the object with the runner's driver and ixcc adapter
  if isK1 f then
    let ebin := binOf c "entry" rd.name f
    IO.FS.createDirAll (ebin.parent.getD c.out)
    let erec : Rec := { rec0 with profile := "entry", artifact := "driver.c + row_ixcc.c" }
    recs := recs ++ [← attempt erec do
      let cmds ← IO.mkRef #[]
      let rowObj := od / "row_ixcc.o"
      let _ ← step cmds c.clang (ccFlags "-O2" ++ ["-c", (c.runnerEntry / "row_ixcc.c").toString,
        "-o", rowObj.toString]) (env := unhardened)
      let _ ← step cmds c.clang (ccFlags "-O2" ++ ["-o", ebin.toString, c.driverObj.toString,
        rowObj.toString, obj.toString]) (env := unhardened)
      finish { erec with commands := erec.commands ++ (← cmds.get) } ebin]
  return recs

def buildLean (c : Ctx) (rd : RowDef) (f : Fixture) : IO (List Rec) := do
  let base : Rec := {
    fixture := f.name, rung := f.rung, row := rd.name, profile := "process", status := "",
    env := f.env, artifact := "lean -c + leanc" }
  let bin := binOf c "process" rd.name f
  IO.FS.createDirAll (bin.parent.getD c.out)
  unlinkIfExists bin
  let od := objDir c rd.name f
  IO.FS.createDirAll od
  let process ← attempt base do
    let cmds ← IO.mkRef #[]
    let cfile := od / s!"{f.name}.c"
    let root ← IO.FS.realPath fixturesRoot
    let compile := expand c.manifest.leanCompile [("src", f.lean), ("c", cfile.toString), ("out", bin.toString)]
    let link := expand c.manifest.leanLink [("src", f.lean), ("c", cfile.toString), ("out", bin.toString)]
    let linkArgs := link.tail!.flatMap fun w => if w == "-O3" || w == "-O2" then w :: omitFpFlags else [w]
    let (_, ms) ← timed do
      let _ ← step cmds compile.head! compile.tail! (cwd := some root)
      let _ ← step cmds link.head! linkArgs (env := unhardened)
      pure ()
    -- the generated C's own code size: compile it alone to an object
    let cobj := od / s!"{f.name}.o"
    let objArgs := linkArgs.filter (· != "-o") |>.filter (· != bin.toString)
    let _ ← exec link.head! (objArgs.filter (· != cfile.toString) ++ ["-c", cfile.toString, "-o", cobj.toString])
      (env := unhardened)
    finish { base with commands := ← cmds.get, compileMs := some ms, textBytes := ← textBytes cobj } bin
  let mut recs := [process]
  if isK1 f then
    if let some arity := f.natArity? then
      let erec : Rec := { base with profile := "entry", artifact := "driver.c + row_lean.c (runner)" }
      recs := recs ++ [← attempt erec do
        let ro : Runner.Options := { cc := c.clang }
        let some _ ← buildEntryRow ro (← IO.FS.realPath fixturesRoot) c.out .leanClang f arity
          | throw (IO.userError "the runner built no lean-clang entry row")
        -- buildEntryRow writes OUT/entry/lean-clang/<fixture>
        finish erec (binOf c "entry" rd.name f)]
  return recs

def buildCc (c : Ctx) (rd : RowDef) (useGcc : Bool) (level : String) (f : Fixture) : IO (List Rec) := do
  let base : Rec := {
    fixture := f.name, rung := f.rung, row := rd.name, profile := "process", status := "",
    artifact := f.twin.path }
  let bin := binOf c "process" rd.name f
  IO.FS.createDirAll (bin.parent.getD c.out)
  unlinkIfExists bin
  let cxx := isCxx f
  let compiler ← if useGcc then needEnv (if cxx then "BENCH_GXX" else "BENCH_GCC")
    else needEnv (if cxx then "BENCH_CLANGXX" else "BENCH_CLANG")
  let src ← IO.FS.realPath (fixturesRoot / f.twin.path)
  let process ← attempt base do
    let cmds ← IO.mkRef #[]
    let args ← twinArgs f level src bin
    let (_, ms) ← timed (step cmds compiler args (env := unhardened))
    finish { base with commands := ← cmds.get, compileMs := some ms } bin
  let mut recs := [process]
  if isK1 f && k1Twins.contains f.name then
    let ebin := binOf c "entry" rd.name f
    IO.FS.createDirAll (ebin.parent.getD c.out)
    let od := objDir c rd.name f
    IO.FS.createDirAll od
    let erec : Rec := { base with profile := "entry", artifact := "driver.c + row_idiomatic.c" }
    recs := recs ++ [← attempt erec do
      let cmds ← IO.mkRef #[]
      let twinObj := od / "twin.o"
      let _ ← step cmds compiler ([level] ++ omitFpFlags ++ [s!"-DTWIN_SOURCE=\"{src}\"",
        s!"-DFIXTURE_{f.ident}", "-c", (c.runnerEntry / "row_idiomatic.c").toString, "-o", twinObj.toString])
        (env := unhardened)
      let _ ← step cmds c.clang (ccFlags "-O2" ++ ["-o", ebin.toString, c.driverObj.toString, twinObj.toString])
        (env := unhardened)
      finish { erec with commands := ← cmds.get, textBytes := ← textBytes twinObj } ebin]
  return recs

def buildCompcert (c : Ctx) (rd : RowDef) (f : Fixture) : IO (List Rec) := do
  let base : Rec := {
    fixture := f.name, rung := f.rung, row := rd.name, profile := "process", status := "",
    artifact := f.twin.path }
  if isCxx f then
    return [{ base with status := "unsupported", detail := "the twin is C++; CompCert compiles C only" }]
  let ccomp ← needEnv "BENCH_CCOMP"
  let bin := binOf c "process" rd.name f
  IO.FS.createDirAll (bin.parent.getD c.out)
  unlinkIfExists bin
  let src ← IO.FS.realPath (fixturesRoot / f.twin.path)
  let gmp := f.twin.compile.contains "-lgmp"
  let gflags ← if gmp then gmpFlags else pure []
  let incl := gflags.filter (·.startsWith "-I")
  let libs := gflags.filter (!·.startsWith "-I")
  let process ← attempt base do
    let cmds ← IO.mkRef #[]
    let (_, ms) ← timed (step cmds ccomp (["-O", "-fstruct-passing"] ++ incl ++ [src.toString, "-o", bin.toString] ++ libs ++
      (if gmp then ["-lgmp"] else [])))
    finish { base with commands := ← cmds.get, compileMs := some ms } bin
  let process := if process.status == "failed" && gmp then
      { process with status := "declined", detail := "CompCert does not compile this C + GMP twin:\n" ++ process.detail }
    else process
  let mut recs := [process]
  if isK1 f && k1Twins.contains f.name then
    let ebin := binOf c "entry" rd.name f
    IO.FS.createDirAll (ebin.parent.getD c.out)
    let od := objDir c rd.name f
    IO.FS.createDirAll od
    let erec : Rec := { base with profile := "entry", artifact := "driver.c (clang) + row_idiomatic.c (ccomp)" }
    recs := recs ++ [← attempt erec do
      let cmds ← IO.mkRef #[]
      let twinObj := od / "twin.o"
      let _ ← step cmds ccomp ["-O", "-fstruct-passing", s!"-DTWIN_SOURCE=\"{src}\"", s!"-DFIXTURE_{f.ident}", "-c",
        (c.runnerEntry / "row_idiomatic.c").toString, "-o", twinObj.toString]
      let _ ← step cmds c.clang (ccFlags "-O2" ++ ["-o", ebin.toString, c.driverObj.toString, twinObj.toString])
        (env := unhardened)
      finish { erec with commands := ← cmds.get, textBytes := ← textBytes twinObj } ebin]
  return recs

/-- The OCaml and OxCaml rows: the twin and, for K1, the entry harness,
copied into the build directory (ocamlopt writes its outputs beside its
sources) and compiled with the row's `ocamlfind`. -/
def buildOcaml (c : Ctx) (rd : RowDef) (ox : Bool) (f : Fixture) : IO (List Rec) := do
  let base : Rec := { fixture := f.name, rung := f.rung, row := rd.name, profile := "process", status := "" }
  let twin := comparisonsDir / "twins" / f.name / s!"{f.ident}.ml"
  unless ← twin.pathExists do
    return [{ base with status := "unsupported", detail := s!"no OCaml twin {twin}" }]
  if ox && c.o.oxcaml.isNone then
    return [{ base with status := "unsupported", detail := "no --oxcaml DIR (see comparisons/oxcaml.sh)" }]
  let (ocamlfind, env) ← if ox then do
      let dir := c.o.oxcaml.getD "."
      let sw ← IO.FS.realPath (dir / "opam" / "ox")
      let path := (← IO.getEnv "PATH").getD ""
      pure ((sw / "bin" / "ocamlfind").toString,
        #[("PATH", some s!"{sw / "bin"}:{path}"), ("OCAMLFIND_CONF", some (sw / "lib" / "findlib.conf").toString),
          ("OCAMLPATH", none), ("CAML_LD_LIBRARY_PATH", some (sw / "lib" / "stublibs").toString),
          ("OPAMROOT", some (dir / "opam").toString)])
    else do
      let opt ← needEnv "BENCH_OCAMLOPT"
      let path := (← IO.getEnv "PATH").getD ""
      let binDir := (FilePath.mk opt).parent.getD "/"
      pure (← needEnv "BENCH_OCAMLFIND", #[("PATH", some s!"{binDir}:{path}")])
  let rtEnv ← twinEnv "ocaml" f
  let src := c.out / "src" / rd.name / f.name
  IO.FS.createDirAll src
  let copy (p : FilePath) : IO FilePath := do
    let dst := src / (p.fileName.getD "x")
    IO.FS.writeFile dst (← IO.FS.readFile p)
    return dst
  let twinCopy ← copy twin
  let harness ← if isK1 f then do
      pure [← copy (comparisonsDir / "twins" / "ocaml" / "bench_clock.c"),
            ← copy (comparisonsDir / "twins" / "ocaml" / "bench_entry.ml")]
    else pure []
  let packages := if f.rung == "K5" then ["-package", "zarith", "-linkpkg"] else []
  let bin := binOf c "process" rd.name f
  IO.FS.createDirAll (bin.parent.getD c.out)
  unlinkIfExists bin
  let process ← attempt { base with env := rtEnv, artifact := twin.toString } do
    let cmds ← IO.mkRef #[]
    let args := ["ocamlopt", "-O3"] ++ packages ++ (harness.map (·.fileName.getD "")) ++
      [twinCopy.fileName.getD "", "-o", bin.toString]
    let (_, ms) ← timed (step cmds ocamlfind args (cwd := some src) (env := env))
    finish { base with env := rtEnv, artifact := twin.toString, commands := ← cmds.get, compileMs := some ms } bin
  let mut recs := [process]
  if isK1 f && process.status == "built" then
    -- the same program: `--entry REPS WARMUP ARGS` selects the harness's entry mode
    let ebin := binOf c "entry" rd.name f
    IO.FS.createDirAll (ebin.parent.getD c.out)
    IO.FS.writeBinFile ebin (← IO.FS.readBinFile bin)
    let _ ← exec "chmod" ["+x", ebin.toString]
    recs := recs ++ [← finish { process with
      profile := "entry", prefixArgs := ["--entry"],
      artifact := "bench_entry.ml --entry" } ebin]
  return recs

def buildCakeml (c : Ctx) (rd : RowDef) (f : Fixture) : IO (List Rec) := do
  let base : Rec := { fixture := f.name, rung := f.rung, row := rd.name, profile := "process", status := "" }
  let twin := comparisonsDir / "twins" / f.name / s!"{f.ident}.cml"
  unless ← twin.pathExists do
    return [{ base with status := "unsupported", detail := s!"no CakeML twin {twin}" }]
  let cake ← needEnv "BENCH_CAKE"
  let ffi ← needEnv "BENCH_CAKE_FFI"
  let rtEnv ← twinEnv "cakeml" f
  let src := c.out / "src" / rd.name / f.name
  IO.FS.createDirAll src
  let prelude := comparisonsDir / "twins" / "cakeml" / "bench_entry.cml"
  let benchFfi := comparisonsDir / "twins" / "cakeml" / "bench_ffi.c"
  let pre ← if isK1 f then do pure ((← IO.FS.readFile prelude) ++ "\n") else pure ""
  let text := pre ++ (← IO.FS.readFile twin)
  let cml := src / s!"{f.ident}.cml"
  IO.FS.writeFile cml text
  let asm := src / s!"{f.ident}.S"
  let bin := binOf c "process" rd.name f
  IO.FS.createDirAll (bin.parent.getD c.out)
  unlinkIfExists bin
  let flags := ["--target=x64", "--reg_alg=2", "--gc=simple"]
  let process ← attempt { base with env := rtEnv, artifact := twin.toString } do
    let cmds ← IO.mkRef #[]
    let (_, ms) ← timed do
      let _ ← step cmds "bash" (["-c", "\"$0\" \"$@\" < \"$CML_IN\" > \"$CML_OUT\"", cake] ++ flags)
        (env := #[("CML_IN", some cml.toString), ("CML_OUT", some asm.toString),
          ("CML_HEAP_SIZE", some "4096"), ("CML_STACK_SIZE", some "1024")])
      let extra ← if isK1 f then do pure [(← IO.FS.realPath benchFfi).toString] else pure []
      let _ ← step cmds c.gcc (["-O2", asm.toString, ffi] ++ extra ++ ["-o", bin.toString, "-lm"])
        (env := unhardened)
      pure ()
    finish { base with
      env := rtEnv, artifact := twin.toString, commands := ← cmds.get, compileMs := some ms,
      textBytes := ← textBytes bin } bin
  let mut recs := [process]
  if isK1 f && process.status == "built" then
    let ebin := binOf c "entry" rd.name f
    IO.FS.createDirAll (ebin.parent.getD c.out)
    IO.FS.writeBinFile ebin (← IO.FS.readBinFile bin)
    let _ ← exec "chmod" ["+x", ebin.toString]
    recs := recs ++ [← finish { process with
      profile := "entry", prefixArgs := ["--entry"], artifact := "bench_entry.cml --entry" } ebin]
  return recs

def buildRow (c : Ctx) (rd : RowDef) (f : Fixture) : IO (List Rec) :=
  match rd.kind with
  | .ixcc flags bignat => buildIxcc c rd flags bignat f
  | .leanClang => buildLean c rd f
  | .cc useGcc level => buildCc c rd useGcc level f
  | .compcert => buildCompcert c rd f
  | .ocaml ox => buildOcaml c rd ox f
  | .cakeml => buildCakeml c rd f

def toolVersions (o : POpts) : IO Json := do
  let get (n : String) : IO String := return (← env? n).getD "unset"
  let ox ← match o.oxcaml with
    | some d => do
      let p := d / "oxcaml.json"
      if ← p.pathExists then pure (← readJson p) else pure (.str "no oxcaml.json")
    | none => pure .null
  let ixccSha ← match ← resolveExecutablePath o.ixcc with
    | some p => sha256File p
    | none => pure "unavailable"
  return Json.mkObj [
    ("bench_versions", (Json.parse ((← env? "BENCH_VERSIONS").getD "null")).toOption.getD .null),
    ("lean", .str (← versionLine "lean" ["--version"])),
    ("gcc", .str (← versionLine (← get "BENCH_GCC") ["--version"])),
    ("clang", .str (← versionLine (← get "BENCH_CLANG") ["--version"])),
    ("ccomp", .str (← versionLine (← get "BENCH_CCOMP") ["-version"])),
    ("ocamlopt", .str (← versionLine (← get "BENCH_OCAMLOPT") ["-version"])),
    ("cake", .str (← get "BENCH_CAKE")),
    ("oxcaml", ox),
    ("ixcc", .str o.ixcc), ("ixcc_sha256", .str ixccSha),
    ("bignat_lib", optJ o.bignatLib)]

def cmdBuild (manifest : Manifest) (out : FilePath) (o : POpts) : IO Unit := do
  IO.FS.createDirAll out
  let out ← IO.FS.realPath out
  let gcc ← needEnv "BENCH_GCC"
  let clang ← needEnv "BENCH_CLANG"
  IO.FS.createDirAll (out / "tools")
  let launch := out / "tools" / "launch"
  let _ ← Runner.run gcc ["-O2", "-o", launch.toString, (← IO.FS.realPath (comparisonsDir / "launch.c")).toString]
    (env := unhardened)
  let runnerEntry ← IO.FS.realPath "entry"
  let eo := out / "entry-obj"
  IO.FS.createDirAll eo
  let driverObj := eo / "driver.o"
  let _ ← Runner.run clang (ccFlags "-O2" ++ ["-c", (runnerEntry / "driver.c").toString, "-o", driverObj.toString])
    (env := unhardened)
  let c : Ctx := {
    manifest, out, o, launch, runnerEntry, clang, gcc, driverObj,
    driverProcessObj := eo / "driver-process.o" }
  let mut recs : Array Rec := #[]
  for f in manifest.fixtures.filter o.selects do
    for name in o.rows do
      let some rd := rowDef? name | throw (IO.userError s!"unknown row {name}")
      for r in ← buildRow c rd f do
        recs := recs.push r
        let tail := if r.status == "built" then "" else s!": {(r.detail.splitOn "\n").headD ""}"
        IO.println s!"{f.name} {r.row} {r.profile}: {r.status}{tail}"
  let (commit, dirty) ← gitProvenance "../../.."
  -- keep earlier records of (fixture, row) pairs this run did not rebuild
  let path := out / "build.json"
  let earlier ← if ← path.pathExists then arrField (← readJson path) "records" else pure #[]
  let fresh := recs.map fun r => (r.fixture, r.row)
  let kept := earlier.filter fun j =>
    !fresh.contains ((j.getObjValD "fixture").getStr?.toOption.getD "", (j.getObjValD "row").getStr?.toOption.getD "")
  let rowNames := ((kept.map fun j => (j.getObjValD "row").getStr?.toOption.getD "").toList ++ o.rows).eraseDups
  let rowNames := (rowDefs.map (·.name)).filter rowNames.contains
  IO.FS.writeFile path ((Json.mkObj [
    ("format", .str "ixcc/bench-peers-build/1"),
    ("repository", .str commit), ("dirty", toJson dirty),
    ("rows", Json.arr ((rowNames.filterMap rowDef?).map fun rd => Json.mkObj [("name", .str rd.name),
      ("diagnostic", toJson rd.diagnostic), ("note", .str rd.note)]).toArray),
    ("closures", .str (closuresDir o out).toString),
    ("ixcc_layout", Json.mkObj [("stack", toJson o.stack), ("region", toJson o.region)]),
    ("cc_env", .str "NIX_HARDENING_ENABLE="), ("omit_fp_flags", toJson omitFpFlags),
    ("versions", ← toolVersions o), ("host", .str (← hostName)),
    ("records", Json.arr (kept ++ recs.map Rec.json))]).pretty ++ "\n")
  let built := (recs.filter (·.status == "built")).size
  IO.println s!"built {built} of {recs.size} (fixture, row, profile) programs ({kept.size} earlier records kept); see {path}"

def loadRecs (out : FilePath) : IO (Array Rec) := do
  let j ← readJson (out / "build.json")
  let arr ← arrField j "records"
  arr.mapM fun r => IO.ofExcept (Rec.parse r)

/-! ## Running a program -/

structure RunResult where
  exit : Int
  signal : Nat
  timeout : Bool
  wallNs : Nat
  userNs : Nat
  sysNs : Nat
  maxrssKib : Nat
  minflt : Nat
  majflt : Nat
  nvcsw : Nat
  nivcsw : Nat
  stdout : String
  stderr : String
  raw : Json

/-- One launch of `r`'s program pinned to `cpu`. -/
def launchRec (launch out : FilePath) (r : Rec) (cpu timeout : Nat) (args : List String) : IO RunResult := do
  let some bin := r.binary | throw (IO.userError s!"{r.fixture}/{r.row}: no binary")
  let tmp := out / "tmp"
  IO.FS.createDirAll tmp
  let so := tmp / s!"{r.row}.{r.fixture}.{r.profile}.stdout"
  let o ← exec launch.toString ([toString cpu, toString timeout, so.toString, bin] ++ r.prefixArgs ++ args)
    (env := r.runEnv)
  if o.exitCode != 0 then
    throw (IO.userError s!"launch {bin} exited {o.exitCode}: {o.stderr}")
  let j ← IO.ofExcept (Json.parse (trim o.stdout))
  let n (k : String) : Nat := ((j.getObjValD k).getNat?).toOption.getD 0
  let exit := ((j.getObjValD "exit").getInt?).toOption.getD (-1)
  return {
    exit, signal := n "signal", timeout := n "timeout" == 1, wallNs := n "wall_ns", userNs := n "user_ns",
    sysNs := n "sys_ns", maxrssKib := n "maxrss_kib", minflt := n "minflt", majflt := n "majflt",
    nvcsw := n "nvcsw", nivcsw := n "nivcsw", stdout := ← IO.FS.readFile so, stderr := o.stderr, raw := j }

def RunResult.failure? (x : RunResult) : Option String :=
  if x.timeout then some "timeout"
  else if x.signal != 0 then some s!"killed by signal {x.signal}"
  else if x.exit != 0 then some s!"exit {x.exit}: {firstLines x.stderr 4}"
  else none

/-- The entry protocol's line `REPS RESULT NS_PER_OP SINK HEAP`. -/
def parseEntry (s : String) : Option (Nat × String × Float × String) :=
  match (trim s).splitOn " " with
  | [reps, result, ns, sink, _] =>
    match reps.toNat?, (Json.parse ns).toOption.bind (·.getNum?.toOption) with
    | some r, some t => some (r, result, t.toFloat, sink)
    | _, _ => none
  | _ => none

/-! ## Check -/

def fixtureOf (manifest : Manifest) (name : String) : IO Fixture :=
  match manifest.fixtures.find? (·.name == name) with
  | some f => pure f
  | none => throw (IO.userError s!"no fixture {name}")

def cmdCheck (manifest : Manifest) (out : FilePath) (o : POpts) : IO Unit := do
  let out ← IO.FS.realPath out
  let launch := out / "tools" / "launch"
  let recs := (← loadRecs out).filter fun r =>
    r.status == "built" && o.rows.contains r.row && o.fixtures.all (·.contains r.fixture)
  let mut results : Array Json := #[]
  let mut failures := 0
  for r in recs do
    let f ← fixtureOf manifest r.fixture
    let expected ← IO.FS.readFile (fixturesRoot / f.expected)
    let sizes := [("test", f.testArgs, some expected)] ++
      (if o.bench then [("bench", f.benchArgs, f.benchExpected)] else [])
    for (size, args, want?) in sizes do
      let some want := want? | continue
      let args := if r.profile == "entry" then ["1", "1"] ++ args else args
      let x ← launchRec launch out r o.checkCpu (if size == "bench" then o.benchLimitS else 120) args
      let (ok, why) := match x.failure? with
        | some e => (false, e)
        | none =>
          if r.profile == "entry" then
            match parseEntry x.stdout with
            | some (_, res, _, _) => if res == trim want then (true, "") else (false, s!"result {res}, expected {trim want}")
            | none => (false, s!"malformed entry line {firstLines x.stdout 2}")
          else if trim x.stdout == trim want then (true, "")
          else (false, s!"output {firstLines x.stdout 3} differs from the oracle")
      unless ok do
        failures := failures + 1
        IO.eprintln s!"{r.fixture} {r.row} {r.profile} {size}: {why}"
      results := results.push (Json.mkObj [("fixture", .str r.fixture), ("row", .str r.row),
        ("profile", .str r.profile), ("size", .str size), ("ok", toJson ok), ("why", .str why),
        ("wall_ms", toJson (x.wallNs.toFloat / 1e6)), ("maxrss_kib", toJson x.maxrssKib)])
      IO.println s!"{r.fixture} {r.row} {r.profile} {size}: {if ok then "ok" else "FAIL"} ({fmt (x.wallNs.toFloat / 1e6) 1} ms, {x.maxrssKib} KiB)"
  -- merge with earlier results for other selections
  let path := out / "check.json"
  let earlier ← if ← path.pathExists then arrField (← readJson path) "results" else pure #[]
  let key (j : Json) : String := s!"{(j.getObjValD "fixture").getStr?.toOption.getD ""}|{(j.getObjValD "row").getStr?.toOption.getD ""}|{(j.getObjValD "profile").getStr?.toOption.getD ""}|{(j.getObjValD "size").getStr?.toOption.getD ""}"
  let fresh := results.map key
  let kept := earlier.filter fun j => !fresh.contains (key j)
  IO.FS.writeFile path ((Json.mkObj [("format", .str "ixcc/bench-peers-check/1"),
    ("results", Json.arr (kept ++ results))]).pretty ++ "\n")
  IO.println s!"checked {results.size} runs, {failures} failed"

/-- The records that passed at bench size (and at test size). -/
def measurable (out : FilePath) (o : POpts) (profile : String) : IO (Array Rec) := do
  let path := out / "check.json"
  unless ← path.pathExists do throw (IO.userError "no check.json: run check --bench first")
  let results ← arrField (← readJson path) "results"
  let passed (r : Rec) (size : String) : Bool := results.any fun j =>
    (j.getObjValD "fixture").getStr?.toOption == some r.fixture && (j.getObjValD "row").getStr?.toOption == some r.row &&
    (j.getObjValD "profile").getStr?.toOption == some r.profile && (j.getObjValD "size").getStr?.toOption == some size &&
    (j.getObjValD "ok").getBool?.toOption == some true
  return (← loadRecs out).filter fun r =>
    r.status == "built" && r.profile == profile && o.rows.contains r.row && o.fixtures.all (·.contains r.fixture) &&
    passed r "test" && passed r "bench"

/-! ## Measurement -/

def gateJson : Option Gate → Json
  | some g => Json.mkObj [("max_busy", toJson g.maxBusy), ("max_wait_s", toJson g.maxWaitS), ("attempts", toJson g.attempts)]
  | none => .null

def planJson : Option (Nat × Nat) → Json
  | some (reps, w) => Json.mkObj [("reps", toJson reps), ("warmup", toJson w)]
  | none => .null

def appendLine (h : IO.FS.Handle) (j : Json) : IO Unit := do
  h.putStrLn j.compress
  h.flush

def groupByFixture (recs : Array Rec) : List (String × List Rec) :=
  let names := (recs.map (·.fixture)).toList.eraseDups
  names.map fun n => (n, (recs.filter (·.fixture == n)).toList)

/-- Entry plans: `(fixture, row) ↦ (reps, warmup)`. -/
def planPath (out : FilePath) : FilePath := out / "entry-plan.json"

def loadPlan (out : FilePath) : IO (List (String × String × Nat × Nat)) := do
  unless ← (planPath out).pathExists do return []
  let arr ← arrField (← readJson (planPath out)) "plans"
  arr.toList.mapM fun p => IO.ofExcept do
    return (← (p.getObjValD "fixture").getStr?, ← (p.getObjValD "row").getStr?,
      ← (p.getObjValD "reps").getNat?, ← (p.getObjValD "warmup").getNat?)

def cmdCalibrate (manifest : Manifest) (out : FilePath) (o : POpts) : IO Unit := do
  let out ← IO.FS.realPath out
  let launch := out / "tools" / "launch"
  let mut plans := (← loadPlan out).toArray
  for r in ← measurable out o "entry" do
    let f ← fixtureOf manifest r.fixture
    let mut reps := 1
    let mut per := 0.0
    repeat
      let mut best := 0.0
      for i in [:3] do
        let x ← launchRec launch out r o.cpu o.timeout ([toString reps, "1"] ++ f.benchArgs)
        if let some e := x.failure? then throw (IO.userError s!"{r.fixture}/{r.row}: {e}")
        let some (_, _, ns, _) := parseEntry x.stdout
          | throw (IO.userError s!"{r.fixture}/{r.row}: malformed entry line {x.stdout}")
        if i == 0 || ns < best then best := ns
      per := best
      if per * reps.toFloat ≥ 2e7 || reps ≥ 1000000000 then break
      reps := reps * 10
    let chosen := max 1 ((o.targetMs.toFloat * 1e6 / per).ceil.toUInt64.toNat)
    plans := (plans.filter fun (fx, rw, _) => !(fx == r.fixture && rw == r.row)).push (r.fixture, r.row, chosen, max 1 (chosen / 10))
    IO.println s!"{r.fixture} {r.row}: {fmt per 1} ns per call, reps {chosen}"
  IO.FS.writeFile (planPath out) ((Json.mkObj [("format", .str "ixcc/bench-peers-entry-plan/1"),
    ("target_ms", toJson o.targetMs), ("worker_cpu", toJson o.cpu),
    ("plans", Json.arr (plans.map fun (fx, rw, reps, w) => Json.mkObj [("fixture", .str fx), ("row", .str rw),
      ("reps", toJson reps), ("warmup", toJson w)]))]).pretty ++ "\n")

def cmdMeasure (manifest : Manifest) (out : FilePath) (o : POpts) : IO Unit := do
  let out ← IO.FS.realPath out
  let launch := out / "tools" / "launch"
  let profile := o.profile
  let recs ← measurable out o profile
  if recs.isEmpty then throw (IO.userError s!"nothing to measure in the {profile} profile")
  let plans ← if profile == "entry" then loadPlan out else pure []
  let planOf (r : Rec) : Option (Nat × Nat) :=
    (plans.find? fun (f, w, _) => f == r.fixture && w == r.row).map fun (_, _, reps, w) => (reps, w)
  if profile == "entry" then
    for r in recs do
      if (planOf r).isNone then throw (IO.userError s!"{r.fixture}/{r.row}: no entry plan; run calibrate")
  let groups := groupByFixture recs
  let sibs ← siblings o.cpu
  let controller ← controllerCpu
  let session := (← IO.monoNanosNow)
  let samplesPath := out / s!"{profile}-samples.jsonl"
  let h ← IO.FS.Handle.mk samplesPath .append
  appendLine h (Json.mkObj [("kind", .str "session"), ("session", toJson session), ("profile", .str profile),
    ("environment", ← environment o.cpu), ("blocks", toJson o.blocks), ("cpu", toJson o.cpu),
    ("gate", gateJson o.gate),
    ("command", .str (" ".intercalate o.rawArgs)),
    ("rows", toJson (recs.map (·.row)).toList.eraseDups), ("fixtures", toJson (groups.map (·.1)))])
  let argsFor (r : Rec) (f : Fixture) : List String :=
    if profile == "entry" then
      match planOf r with
      | some (reps, w) => [toString reps, toString w] ++ f.benchArgs
      | none => f.benchArgs
    else f.benchArgs
  let verify (r : Rec) (f : Fixture) (x : RunResult) : IO (Option Float) := do
    if let some e := x.failure? then
      throw (IO.userError s!"{r.fixture}/{r.row}: {e}")
    let want := trim (f.benchExpected.getD "")
    if profile == "entry" then
      match parseEntry x.stdout with
      | some (_, res, ns, _) =>
        unless res == want do throw (IO.userError s!"{r.fixture}/{r.row}: result {res}, expected {want}")
        return some ns
      | none => throw (IO.userError s!"{r.fixture}/{r.row}: malformed entry line {x.stdout}")
    else
      unless trim x.stdout == want do
        throw (IO.userError s!"{r.fixture}/{r.row}: output differs from bench_expected")
      return none
  -- one untimed run per program (page cache, loader)
  for (name, rs) in groups do
    let f ← fixtureOf manifest name
    for r in rs do
      let x ← launchRec launch out r o.cpu o.timeout (argsFor r f)
      let _ ← verify r f x
    IO.println s!"warmed {name} ({rs.length} rows)"
  let mut invalid := 0
  let t0 ← IO.monoNanosNow
  for block in [:o.blocks] do
    for ((name, rs), gi) in (shuffle (block * 7919 + 17) groups).zipIdx do
      let f ← fixtureOf manifest name
      let mut attemptNo := 0
      repeat
        let waited ← match o.gate with
          | some g => waitQuiet g o.cpu sibs controller
          | none => pure 0
        let load ← readProc "/proc/loadavg"
        let c0 ← cpuTimes
        let mut results : Array (Rec × RunResult × Option Float) := #[]
        for r in shuffle (block * 1000 + gi) rs do
          let x ← launchRec launch out r o.cpu o.timeout (argsFor r f)
          let ns ← verify r f x
          results := results.push (r, x, ns)
        let (sib, others) := busyBetween o.cpu sibs controller c0 (← cpuTimes)
        let quiet := (o.gate.getD {}).quiet sib others
        let valid := o.gate.isNone || quiet || attemptNo + 1 ≥ (o.gate.getD {}).attempts
        for (r, x, ns) in results do
          appendLine h (Json.mkObj [("kind", .str "sample"), ("session", toJson session),
            ("fixture", .str r.fixture), ("rung", .str r.rung), ("row", .str r.row), ("block", toJson block),
            ("attempt", toJson attemptNo), ("valid", toJson valid), ("quiet", toJson quiet),
            ("sibling_busy", toJson sib), ("other_busy_cpus", toJson others), ("waited_s", toJson waited),
            ("loadavg", .str load), ("ns_per_call", optJ ns), ("launch", x.raw),
            ("plan", planJson (planOf r))])
        if valid then break
        invalid := invalid + 1
        attemptNo := attemptNo + 1
    let elapsed := ((← IO.monoNanosNow) - t0).toFloat / 1e9
    IO.println s!"block {block + 1}/{o.blocks} done ({fmt elapsed 0} s elapsed, {invalid} disturbed attempts so far)"
  appendLine h (Json.mkObj [("kind", .str "end"), ("session", toJson session), ("invalid_attempts", toJson invalid),
    ("environment_end", ← environment o.cpu)])
  IO.println s!"samples appended to {samplesPath}"

/-! ## Report -/

structure PSample where
  fixture : String
  rung : String
  row : String
  block : Nat
  session : Nat
  valid : Bool
  ns : Float
  rssKib : Nat
  userNs : Nat
  sysNs : Nat

def loadSamples (out : FilePath) (profile : String) : IO (Array PSample) := do
  let p := out / s!"{profile}-samples.jsonl"
  unless ← p.pathExists do return #[]
  let mut acc := #[]
  for line in (← IO.FS.readFile p).splitOn "\n" do
    if line.trimAscii.isEmpty then continue
    let j ← IO.ofExcept (Json.parse line)
    unless (j.getObjValD "kind").getStr?.toOption == some "sample" do continue
    let l := j.getObjValD "launch"
    let n (v : Json) (k : String) : Nat := ((v.getObjValD k).getNat?).toOption.getD 0
    let ns := match (j.getObjValD "ns_per_call").getNum?.toOption with
      | some x => x.toFloat
      | none => (n l "wall_ns").toFloat
    acc := acc.push {
      fixture := (j.getObjValD "fixture").getStr?.toOption.getD "",
      rung := (j.getObjValD "rung").getStr?.toOption.getD "", row := (j.getObjValD "row").getStr?.toOption.getD "",
      block := n j "block", session := n j "session", valid := (j.getObjValD "valid").getBool?.toOption.getD false,
      ns, rssKib := n l "maxrss_kib", userNs := n l "user_ns", sysNs := n l "sys_ns" }
  return acc

def fmtTime (ns : Float) : String :=
  if ns ≥ 1e9 then s!"{fmt (ns / 1e9) 3} s" else if ns ≥ 1e6 then s!"{fmt (ns / 1e6) 2} ms"
  else if ns ≥ 1e3 then s!"{fmt (ns / 1e3) 2} µs" else s!"{fmt ns 1} ns"

def rungs : List String := ["K1", "K2", "K3", "K4", "K5"]

/-- Paired per-block ratios `row / ixcc` (speedup of ixcc over the row when above 1). -/
def pairedRatios (ss : Array PSample) (fixture row base : String) : Array Float := Id.run do
  let mine := ss.filter fun s => s.valid && s.fixture == fixture && s.row == row
  let mut out := #[]
  for s in mine do
    if let some b := ss.find? fun t => t.valid && t.fixture == fixture && t.row == base && t.block == s.block && t.session == s.session then
      if b.ns > 0 then out := out.push (s.ns / b.ns)
  return out

def rungJson (rung row : String) (v : Option (Float × Float × Float)) (nHave total : Nat) : Json :=
  let num (x : Float) : Json := if v.isSome then toJson x else .null
  let (g, lo, hi) := v.getD (0, 0, 0)
  Json.mkObj [("rung", .str rung), ("row", .str row), ("geomean", num g), ("low", num lo), ("high", num hi),
    ("fixtures_with_data", toJson nHave), ("fixtures", toJson total)]

def reportProfile (manifest : Manifest) (out : FilePath) (profile : String) (base : String) :
    IO (String × Json × List (String × String × Option (Float × Float × Float) × Nat × Nat)) := do
  let ss ← loadSamples out profile
  if ss.isEmpty then return ("", .null, [])
  let rows := (ss.map (·.row)).toList.eraseDups
  let rows := (defaultRows ++ ["clang-O3", "gcc-O3"]).filter rows.contains
  let fixtures := manifest.fixtures.filter fun f => ss.any (·.fixture == f.name)
  let mut md := s!"## {profile} profile\n\nMedian {if profile == "entry" then "time per call" else "whole-process wall time"} over valid blocks; `×` is the paired per-block ratio row / `{base}` (above 1: `{base}` is faster), median with a 95% bootstrap interval.\n\n"
  md := md ++ "| Fixture | " ++ " | ".intercalate rows ++ " |\n|---|" ++ "".intercalate (rows.map fun _ => "---:|") ++ "\n"
  let mut fixtureJson : Array Json := #[]
  for f in fixtures do
    let mut cells : Array String := #[]
    let mut rowJson : Array Json := #[]
    for row in rows do
      let mine := (ss.filter fun s => s.valid && s.fixture == f.name && s.row == row)
      if mine.isEmpty then
        cells := cells.push "—"
        continue
      let med := median (mine.map (·.ns))
      let rss := median (mine.map (·.rssKib.toFloat))
      let ratios := pairedRatios ss f.name row base
      let cell := if row == base || ratios.isEmpty then fmtTime med
        else
          let (lo, hi) := bootstrap ratios
          s!"{fmtTime med} ({fmtRatio (median ratios)}× [{fmtRatio lo}, {fmtRatio hi}])"
      cells := cells.push cell
      rowJson := rowJson.push (Json.mkObj [("row", .str row), ("median_ns", toJson med), ("median_maxrss_kib", toJson rss),
        ("samples", toJson mine.size), ("ratio_to_base", if ratios.isEmpty then .null else toJson (median ratios))])
    md := md ++ s!"| {f.name} ({f.rung}) | " ++ " | ".intercalate cells.toList ++ " |\n"
    fixtureJson := fixtureJson.push (Json.mkObj [("fixture", .str f.name), ("rung", .str f.rung), ("rows", Json.arr rowJson)])
  -- per rung: geometric mean of per-fixture median ratios over the fixtures both rows have
  md := md ++ s!"\n### Geometric mean of row / `{base}` per rung\n\nOver the fixtures where both rows have valid samples (the count is given); a 95% interval from a hierarchical bootstrap over blocks.\n\n"
  md := md ++ "| Rung | " ++ " | ".intercalate (rows.filter (· != base)) ++ " |\n|---|" ++ "".intercalate ((rows.filter (· != base)).map fun _ => "---:|") ++ "\n"
  let mut table : List (String × String × Option (Float × Float × Float) × Nat × Nat) := []
  for rung in rungs do
    let inRung := fixtures.filter (·.rung == rung)
    if inRung.isEmpty then continue
    let mut cells : Array String := #[]
    for row in rows.filter (· != base) do
      let groups := inRung.map fun f => pairedRatios ss f.name row base
      let nHave := (groups.filter (!·.isEmpty)).size
      if nHave == 0 then
        cells := cells.push "—"
        table := table ++ [(rung, row, none, 0, inRung.size)]
      else
        let (g, lo, hi) := geomeanBootstrap groups
        cells := cells.push s!"{fmtRatio g}× [{fmtRatio lo}, {fmtRatio hi}] ({nHave}/{inRung.size})"
        table := table ++ [(rung, row, some (g, lo, hi), nHave, inRung.size)]
    md := md ++ s!"| {rung} | " ++ " | ".intercalate cells.toList ++ " |\n"
  let json := Json.mkObj [("profile", .str profile), ("base", .str base), ("fixtures", Json.arr fixtureJson),
    ("rungs", Json.arr (table.map fun (rung, row, v, nHave, total) => rungJson rung row v nHave total).toArray)]
  return (md, json, table)

def texRatio (v : Option (Float × Float × Float)) (nHave total : Nat) : String :=
  match v with
  | none => "---"
  | some (g, _, _) =>
    let s := if g ≥ 100 then fmt g 0 else if g ≥ 10 then fmt g 1 else fmt g 2
    s!"{s}$\\times$" ++ (if nHave < total then s!"$^\{{nHave}/{total}}$" else "")

def cmdReport (manifest : Manifest) (out : FilePath) : IO Unit := do
  let out ← IO.FS.realPath out
  let recs ← loadRecs out
  let (pmd, pjson, ptable) ← reportProfile manifest out "process" "ixcc"
  let (emd, ejson, etable) ← reportProfile manifest out "entry" "ixcc"
  -- build outcomes that are not `built`
  let mut statusMd := "## Rows not measured\n\n| Fixture | Row | Profile | Status | Detail |\n|---|---|---|---|---|\n"
  for r in recs.filter (·.status != "built") do
    statusMd := statusMd ++ s!"| {r.fixture} | {r.row} | {r.profile} | {r.status} | {((r.detail.splitOn "\n").headD "").replace "|" "\\|"} |\n"
  let sizeMd := Id.run do
    let mut s := "## Code size and compile time (process programs)\n\n| Fixture | Row | `.text` B | file B | compile ms |\n|---|---|---:|---:|---:|\n"
    for r in (recs.filter fun r => r.status == "built" && r.profile == "process") do
      s := s ++ s!"| {r.fixture} | {r.row} | {(r.textBytes.map toString).getD "—"} | {(r.fileBytes.map toString).getD "—"} | {(r.compileMs.map (fmt · 0)).getD "—"} |\n"
    return s
  let build ← readJson (out / "build.json")
  let rowsMd := Id.run do
    let mut s := "## Rows\n\n| Row | Diagnostic | Definition |\n|---|---|---|\n"
    for rd in rowDefs do s := s ++ s!"| `{rd.name}` | {if rd.diagnostic then "yes" else ""} | {rd.note} |\n"
    return s
  IO.FS.writeFile (out / "report.md") (s!"# IxCC peer comparison\n\nRepository `{(build.getObjValD "repository").getStr?.toOption.getD "?"}`; versions in `build.json`.\n\n" ++
    rowsMd ++ "\n" ++ pmd ++ "\n" ++ emd ++ "\n" ++ statusMd ++ "\n" ++ sizeMd)
  IO.FS.writeFile (out / "report.json") ((Json.mkObj [("format", .str "ixcc/bench-peers-report/1"),
    ("process", pjson), ("entry", ejson), ("build", build.getObjValD "versions")]).pretty ++ "\n")
  -- the paper's Panel A: rung geometric means of peer / ixcc (process profile; K1 from the entry profile when measured)
  let paperRows := ["ixcc", "compcert", "cakeml", "lean-clang", "ocaml", "oxcaml", "gcc-O2", "clang-O2"]
  let mut tex := "% generated by bench-peers report: rung geometric means of row / ixcc (> 1: ixcc faster)\n"
  for rung in rungs do
    let table := if rung == "K1" && !etable.isEmpty then etable else ptable
    let cells := paperRows.map fun row =>
      if row == "ixcc" then "1.00$\\times$"
      else match table.find? fun (rg, rw, _, _, _) => rg == rung && rw == row with
        | some (_, _, v, nHave, total) => texRatio v nHave total
        | none => "---"
    tex := tex ++ s!"{rung} & " ++ " & ".intercalate cells ++ " \\\\\n"
  IO.FS.writeFile (out / "paper-table.tex") tex
  IO.println s!"wrote {out / "report.md"}, report.json and paper-table.tex"

/-! ## Command line -/

def usage : String :=
  "usage: bench-peers COMMAND OUT [OPTIONS]   (run from IxCC/benchmarks/runner)\n\
   \n\
   freeze    OUT [--ix PATH] [--closures DIR] [--fixtures a,b]\n\
   build     OUT [--rows r,s] [--fixtures a,b] [--closures DIR] [--ixcc PATH] [--bignat-lib FILE]\n\
   \x20          [--oxcaml DIR] [--stack BYTES] [--region BYTES]\n\
   check     OUT [--bench] [--check-cpu N] [--bench-limit S] [--rows ..] [--fixtures ..]\n\
   calibrate OUT [--cpu N] [--target-ms T] [--rows ..] [--fixtures ..]\n\
   measure   OUT [--profile process|entry] [--cpu N] [--blocks B] [--timeout S]\n\
   \x20          [--gate MAXBUSY [--gate-wait S] [--gate-attempts A]] [--rows ..] [--fixtures ..]\n\
   report    OUT\n\
   \n\
   Rows: " ++ ", ".intercalate (rowDefs.map (·.name)) ++ " (default: " ++ ",".intercalate defaultRows ++ ")"

def boolFlags : List String := ["bench"]

def parseArgs : List String → Except String (List (String × String) × List String)
  | [] => .ok ([], [])
  | a :: rest =>
    if a.startsWith "--" then
      let name := (a.drop 2).toString
      if boolFlags.contains name then do
        let (o, p) ← parseArgs rest
        return ((name, "1") :: o, p)
      else match rest with
        | v :: rest' => do
          let (o, p) ← parseArgs rest'
          return ((name, v) :: o, p)
        | [] => .error s!"--{name} needs a value"
    else do
      let (o, p) ← parseArgs rest
      return (o, a :: p)

def main (args : List String) : IO UInt32 := do
  try
    let manifest ← Manifest.load (fixturesRoot / "manifest.json")
    let (opts, pos) ← IO.ofExcept (parseArgs args |>.mapError IO.userError)
    let (command, out) ← match pos with
      | [c, out] => pure (c, FilePath.mk out)
      | _ => throw (IO.userError usage)
    let get (n : String) : Option String := (opts.find? (·.1 == n)).map (·.2)
    let nat (n : String) (d : Nat) : IO Nat := match get n with
      | none => pure d
      | some v => match v.toNat? with
        | some x => pure x
        | none => throw (IO.userError s!"--{n} expects a number, got {v}")
    let known := ["fixtures", "rows", "closures", "ixcc", "ix", "bignat-lib", "oxcaml", "stack", "region", "cpu",
      "check-cpu", "blocks", "timeout", "bench", "gate", "gate-wait", "gate-attempts", "target-ms", "bench-limit", "profile"]
    for (n, _) in opts do
      unless known.contains n do throw (IO.userError s!"unknown option --{n}\n{usage}")
    let gateM : IO (Option Gate) := do
      if (get "gate").isNone then return none
      return some { maxBusy := ← nat "gate" 1, maxWaitS := ← nat "gate-wait" 1800,
                    attempts := ← nat "gate-attempts" 5 }
    let gate ← gateM
    let rows := (get "rows").map (·.splitOn ",") |>.getD defaultRows
    for r in rows do
      if (rowDef? r).isNone then throw (IO.userError s!"unknown row {r}\n{usage}")
    let o : POpts := {
      fixtures := (get "fixtures").map (·.splitOn ","), rows
      closures := (get "closures").map FilePath.mk
      ixcc := (get "ixcc").getD "../../.lake/build/bin/ixcc"
      ix := (get "ix").getD "../../../.lake/build/bin/ix"
      bignatLib := get "bignat-lib", oxcaml := (get "oxcaml").map FilePath.mk
      stack := ← nat "stack" 4294967296, region := ← nat "region" 34359738368
      cpu := ← nat "cpu" 2, checkCpu := ← nat "check-cpu" 63, blocks := ← nat "blocks" 10
      timeout := ← nat "timeout" 900, bench := (get "bench").isSome, gate
      targetMs := ← nat "target-ms" 250, benchLimitS := ← nat "bench-limit" 600
      profile := (get "profile").getD "process", rawArgs := args }
    match command with
    | "freeze" => cmdFreeze manifest out o
    | "build" => cmdBuild manifest out o
    | "check" => cmdCheck manifest out o
    | "calibrate" => cmdCalibrate manifest out o
    | "measure" => cmdMeasure manifest out o
    | "report" => cmdReport manifest out
    | _ => throw (IO.userError usage)
    return 0
  catch e =>
    IO.eprintln s!"bench-peers: {e}"
    return 1

end Peers

def main (args : List String) : IO UInt32 := Peers.main args
