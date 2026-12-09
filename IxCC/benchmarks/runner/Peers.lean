import Runner.Build
import Runner.Measure
import Runner.Provenance
import Runner.Stats

/-! # `bench-peers`: IxCC against peer compilers on the K1–K5 ladder

The comparison of `../comparisons/README.md`. Every row compiles the same
computation, the fixture's Lean `entry` ([fixtures](../fixtures/README.md)):

| Row | Memory policy | Build |
| --- | --- | --- |
| `ixcc-default` | compile's default (`--rc auto`, `--opt`) | `ixcc compile` with no policy, optimisation, level, ISA or certificate-format flag (only inputs, outputs, `--root`, `--stack`, `--region`); a fixture the defaults refuse is declined |
| `ixcc` | RC (auto, fallback immortal) | certified: `ixcc compile --rc auto --no-opt` (`--embed-cert` on standalone `--exe`) |
| `ixcc-off` | immortal bump (zero free) | certified: `ixcc compile --rc off --no-opt` |
| `ixcc-opt` | RC (auto, fallback immortal) | certified: `ixcc compile --rc auto --opt` (`OptReplay`) |
| `ixcc-off-opt` | immortal bump (zero free) | certified: `ixcc compile --rc off --opt` (`OptReplay`) |
| `ixcc-rc` | plain RC + cell reuse | certified: `ixcc compile --rc on --no-opt` (`ixcc/rc-cert/2`) |
| `ixcc-rc-opt` | plain RC + cell reuse | certified: `ixcc compile --rc on --opt` (`ixcc/rc-opt-cert/1`) |
| `ixcc-bignat` (diagnostic, K4–K5) | immortal bump (zero free) | `ixcc compile --rc off --bignat` (diagnostic until `lowerRepBig` refinement & C-1 pinning) |
| `ixcc-bignat-opt` (diagnostic, K4–K5) | immortal bump (zero free) | `ixcc compile --rc off --bignat --opt` (diagnostic, same reason) |
| `lean-clang` | RC + cell reuse (`libleanrt`) | `lean -c`, `leanc -O3 -DNDEBUG` (unhardened) |
| `clang-O2`, `clang-O3`, `gcc-O2`, `gcc-O3` | manual / twin-specific (`--rc-twins`) | C/C++ twin at that level (unhardened) |
| `compcert` | manual / intrusive-RC C99 (K2–K3) | `ccomp -O -fstruct-passing` (pure-C K2–K3 twins included) |
| `ocaml`, `oxcaml` | tracing GC | `ocamlfind ocamlopt -O3` (OCaml 5.4 flambda; OxCaml 5.4.0+ox) |
| `cakeml` | copying GC (`--gc=simple`) | `cake --target=x64 --reg_alg=2 --gc=simple`, linked with `basis_ffi.c` |
| `koka` | Perceus RC + FBIP | `koka -O2` (Koka 3.2.2) |
| `rustc` | safe `Rc` + unique reuse (K2–K3) / `Vec` (K4) / GMP (K5) | `rustc -C opt-level=3` (Rust 1.98.1) |

Subcommands, run from `IxCC/benchmarks/runner` inside the root development
shell and `comparisons/shell.nix` (which export the `BENCH_*` compilers):

- `freeze OUT [--ix PATH] [--suite core|extended|all|annotated]`: freezes each fixture's
  anonymous closure of `entry` with `--equations --word-equations`
  (`ix/compile-equations/2`, normalized natively by `ixcc`). `--suite annotated` selects the
  annotated variants of `comparisons/annotated-fixtures.json`, each beside its plain fixture;
  their sources import ix's mode syntax, so only `ixcc` rows build them (`--rows`).
- `build OUT`: builds every selected row's process-profile program, and for K1
  its entry-profile program; `OUT/build.json` records each outcome, memory
  policy, `--embed-cert` / `--rc-twins` / `--fair-big-div` settings, commands,
  digests, compile times and sizes, and for every `ixcc` build the certification
  level `ixcc` stated (`cert_level`) and the explicit level flag the fixture table
  gave it with the reason (`level_flag`, `level_reason`; `fixtureLevel?`). A build
  the default level does not cover is built only with such a flag; one built
  below grounded without a flag is recorded as `failed (level)`. A binary counts as certified (and is
  re-verified by `check`) only when `ixcc` printed its `certification:` line, never from the exit
  code alone. Timed compiles run without `--stats`.
- `check OUT [--bench]`: verifies standalone `--embed-cert` binaries via
  `ixcc verify-exe` at the recorded level and checks every program at test (and with `--bench`, bench)
  size against its oracle; writes `OUT/check.json`.
- `calibrate OUT`: entry-profile repetitions per row (K1).
- `measure OUT --profile process|entry`: paired, randomised blocks on one
  pinned CPU; every output is checked against `bench_expected`; samples are
  appended to `OUT/<profile>-samples.jsonl`.
- `report OUT [--base ROW]`: `report.md`, `report.json` and `paper-table.tex`
  (with peak RSS tables, `sum-loop` excluded from C/Clang/GCC geomeans, K1
  headline geomean strictly from entry profile, and K5 stratified into
  GMP-assembly peers vs verified pure bignums). -/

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
  | koka
  | rustc
  deriving Repr, BEq, Inhabited

structure RowDef where
  name : String
  kind : Kind
  diagnostic : Bool := false
  /-- Built with `ixcc compile`'s defaults only: no policy, optimisation, level, ISA or
  certificate-format flag from the row, the fixture table (`fixtureLevel?`) or the command line
  (`--ixcc-flag`). A fixture the defaults refuse is recorded as declined. -/
  flagless : Bool := false
  memoryPolicy : String
  note : String
  deriving Inhabited

def rowDefs : List RowDef := [
  { name := "ixcc-default", kind := .ixcc [] false, flagless := true,
    memoryPolicy := "compile's default (--rc auto, --opt)",
    note := "ixcc compile with no flag beyond its inputs and outputs: the out-of-the-box policy, optimiser and certification level (grounded); a fixture the defaults refuse is declined, never built at a lower level" },
  { name := "ixcc", kind := .ixcc ["--rc", "auto", "--no-opt"] false,
    memoryPolicy := "RC (auto, fallback immortal)",
    note := "certified: ixcc compile --rc auto --no-opt (explicitly passed; plain RC where accepted, immortal bump arena on decline)" },
  { name := "ixcc-off", kind := .ixcc ["--rc", "off", "--no-opt"] false,
    memoryPolicy := "immortal bump (zero free)",
    note := "certified: ixcc compile --rc off --no-opt (immortal bump-allocated region; pair with ixcc-rc and peak RSS)" },
  { name := "ixcc-opt", kind := .ixcc ["--rc", "auto", "--opt"] false,
    memoryPolicy := "RC (auto, fallback immortal)",
    note := "certified: ixcc compile --rc auto --opt (OptReplay: ixcc/opt-cert/1 or ixcc/rc-opt-cert/1)" },
  { name := "ixcc-off-opt", kind := .ixcc ["--rc", "off", "--opt"] false,
    memoryPolicy := "immortal bump (zero free)",
    note := "certified: ixcc compile --rc off --opt (OptReplay: ixcc/opt-cert/1 on immortal bump region)" },
  { name := "ixcc-rc", kind := .ixcc ["--rc", "on", "--no-opt"] false,
    memoryPolicy := "plain RC + cell reuse",
    note := "certified: ixcc compile --rc on --no-opt (ixcc/rc-cert/2; single-threaded RC with Perceus-style cell reuse)" },
  { name := "ixcc-rc-opt", kind := .ixcc ["--rc", "on", "--opt"] false,
    memoryPolicy := "plain RC + cell reuse",
    note := "certified: ixcc compile --rc on --opt (ixcc/rc-opt-cert/1; plain RC + OptReplay)" },
  { name := "ixcc-bignat", kind := .ixcc ["--rc", "off", "--bignat"] true, diagnostic := true,
    memoryPolicy := "immortal bump (zero free)",
    note := "diagnostic (K4-K5): ixcc compile --rc off --bignat (kept diagnostic until end-to-end lowerRepBig refinement and C-1 BigNat library digest pinning land)" },
  { name := "ixcc-bignat-opt", kind := .ixcc ["--rc", "off", "--bignat", "--opt"] true, diagnostic := true,
    memoryPolicy := "immortal bump (zero free)",
    note := "diagnostic (K4-K5): ixcc compile --rc off --bignat --opt (kept diagnostic until end-to-end lowerRepBig refinement and C-1 BigNat library digest pinning land)" },
  { name := "lean-clang", kind := .leanClang,
    memoryPolicy := "RC + cell reuse (libleanrt)",
    note := "lean -c; leanc -O3 -DNDEBUG, unhardened" },
  { name := "clang-O2", kind := .cc false "-O2",
    memoryPolicy := "manual / twin-specific (see --rc-twins)",
    note := "the C/C++ twin, clang -O2, unhardened" },
  { name := "clang-O3", kind := .cc false "-O3",
    memoryPolicy := "manual / twin-specific (see --rc-twins)",
    note := "the C/C++ twin, clang -O3, unhardened" },
  { name := "gcc-O2", kind := .cc true "-O2",
    memoryPolicy := "manual / twin-specific (see --rc-twins)",
    note := "the C/C++ twin, gcc -O2, unhardened" },
  { name := "gcc-O3", kind := .cc true "-O3",
    memoryPolicy := "manual / twin-specific (see --rc-twins)",
    note := "the C/C++ twin, gcc -O3, unhardened" },
  { name := "compcert", kind := .compcert,
    memoryPolicy := "manual / intrusive-RC C99 (K2-K3)",
    note := "the C twin (including pure-C99 K2-K3 twins), CompCert ccomp -O -fstruct-passing" },
  { name := "ocaml", kind := .ocaml false,
    memoryPolicy := "tracing GC (OCaml 5)",
    note := "the OCaml twin, OCaml 5.4 flambda, ocamlopt -O3" },
  { name := "oxcaml", kind := .ocaml true,
    memoryPolicy := "tracing GC (OxCaml 5)",
    note := "the OCaml twin, OxCaml 5.4.0+ox (flambda2), ocamlopt -O3" },
  { name := "cakeml", kind := .cakeml,
    memoryPolicy := "copying GC (--gc=simple)",
    note := "the CakeML twin, CakeML v3479 bootstrap compiler" },
  { name := "koka", kind := .koka,
    memoryPolicy := "Perceus RC + FBIP",
    note := "the Koka twin, Koka 3.2.2, koka -O2 (Perceus RC + FBIP)" },
  { name := "rustc", kind := .rustc,
    memoryPolicy := "safe Rc + unique reuse (K2-K3) / Vec (K4) / GMP (K5)",
    note := "the Rust twin, rustc 1.98.1, rustc -C opt-level=3" }]

def defaultRows : List String :=
  ["ixcc-default", "ixcc-rc-opt", "ixcc-rc", "ixcc-off-opt", "ixcc-bignat", "ixcc-bignat-opt",
   "lean-clang", "clang-O2", "clang-O3", "gcc-O2", "gcc-O3",
   "compcert", "ocaml", "oxcaml", "cakeml", "koka", "rustc"]

def rowDef? (name : String) : Option RowDef := rowDefs.find? (·.name == name)

def isUnstratifiedAutoRow (row : String) : Bool :=
  row == "ixcc" || row == "ixcc-opt" || row == "ixcc-default"

def isCTwinRow (row : String) : Bool :=
  row.startsWith "clang-" || row.startsWith "gcc-"

def k5GmpRows : List String :=
  ["lean-clang", "clang-O2", "clang-O3", "gcc-O2", "gcc-O3", "compcert", "ocaml", "oxcaml", "rustc"]

def k5PureBignumRows : List String :=
  ["ixcc-bignat", "ixcc-bignat-opt", "cakeml"]

/-- Relative path to the intrusive-RC C++ sibling for fixtures that provide one
(mirroring `BenchK45.rcTwinRelPath?`). Enabled by default (`--no-rc-twins` opts out). -/
def rcTwinRelPath? (f : Fixture) : Option FilePath :=
  match f.name with
  | "nqueens" => some (FilePath.mk "nqueens/nqueens_rc.cpp")
  | "const_fold" => some (FilePath.mk "const_fold/cfold_rc.cpp")
  | _ => none

/-- Pure-C99 twin under `comparisons/twins/` for fixtures whose manifest twin
is C++, enabling CompCert coverage on K2–K3. -/
def compcertCTwin? (f : Fixture) : Option FilePath :=
  match f.name with
  | "nqueens" => some (comparisonsDir / "twins" / "nqueens" / "nqueens.c")
  | "rbmap" | "rbmap_fbip" => some (comparisonsDir / "twins" / "rbmap" / "rbmap.c")
  | "const_fold" => some (comparisonsDir / "twins" / "const_fold" / "const_fold.c")
  | _ => none

structure POpts where
  fixtures : Option (List String) := none
  rows : List String := defaultRows
  suite : String := "all"
  baseRow : String := "ixcc-rc-opt"
  closures : Option FilePath := none
  ixcc : String := "../../.lake/build/bin/ixcc"
  ix : String := "../../../.lake/build/bin/ix"
  bignatLib : Option String := none
  oxcaml : Option FilePath := none
  rcTwins : Bool := true
  fairBigDiv : Bool := true
  embedCert : Bool := true
  /-- Extra `ixcc compile` flags for every ixcc row (e.g. `--isa v3`, `--shape-only`). -/
  ixccFlags : List String := []
  certMode : String := "01"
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

/-- The command line's certification-level flags. -/
def levelFlagNames : List String :=
  ["--certified", "--grounded", "--shape-only", "--strict-shape", "--uncertified", "--replay-only"]

/-- **The fixtures `ixcc compile`'s default level (grounded) does not cover**, on an `ixcc` row
with `--rc` flags `rowFlags`: the explicit level flag the row builds them with, and why. The
default never lowers the level by itself, so without an entry here such a build is declined
(and recorded as declined), never built at a weaker level unnoticed. -/
def fixtureLevel? (f : Fixture) (rowFlags : List String) : Option (String × String) :=
  match f.name with
  | "rbmap_checkpoint" => some ("--replay-only",
      "the shape check refuses entry's own body in its first pruning round (shape.root)")
  | "binarytrees" => some ("--replay-only",
      "UInt32 fields in the result: the readback has no word leaf (shape.root)")
  | "blake3" => some ("--replay-only",
      "ByteArray result: the readback has no bytes leaf (shape.root)")
  | _ =>
    if resultType f == "Nat × Nat" && (rowFlags.zip rowFlags.tail).contains ("--rc", "off") then
      some ("--replay-only",
        "a pair result on the zero-RC route: its shape check types Nat and enumeration roots only (shape.root)")
    else none

/-- The certification level a build's status line states (`certification: LEVEL (…)`), the
level the binary was certified at; `none` when `ixcc` printed no status line. -/
def certLevelOf (stdout : String) : Option String :=
  (stdout.splitOn "\n").findSome? fun l =>
    if l.startsWith "certification: " then
      some ((((l.splitOn " (").headD "").splitOn "certification: ").getLastD "")
    else none

/-- The `verify-exe` level flag that accepts a file certified at `level` (`certLevelOf`): the
verifier defaults to grounded and never accepts less without a flag. -/
def verifyLevelFlags (level : Option String) : List String :=
  match level with
  | some l => if l.startsWith "replay-only" then ["--replay-only"]
    else if l.startsWith "shaped" then ["--shape-only"] else []
  | none => []

/-! ## Manifest loading (core + optional extended fixtures) -/

/-- The fixtures of an `ixcc/benchmark-extra-fixtures/1` file, none when it is absent. -/
def loadFixtureFile (path : FilePath) : IO (Array Fixture) := do
  unless ← path.pathExists do return #[]
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  IO.ofExcept do
    let arr ← (← json.getObjVal? "fixtures").getArr?
    arr.mapM Fixture.parse

/-- The suffix naming an annotated variant `<plain>-annot` of fixture `<plain>`. -/
def annotSuffix : String := "-annot"

/-- `--suite annotated`: the annotated variants (`comparisons/annotated-fixtures.json`), each
preceded by its plain fixture, looked up in the core manifest, `extra-fixtures.json` and
`extra-fixtures-rust-parity.json`. -/
def annotatedSuite (core : Array Fixture) (extra : Array Fixture) : IO (Array Fixture) := do
  let parity ← loadFixtureFile (comparisonsDir / "extra-fixtures-rust-parity.json")
  let annotated ← loadFixtureFile (comparisonsDir / "annotated-fixtures.json")
  let plain := core ++ extra ++ parity
  annotated.foldlM (init := #[]) fun acc a => do
    let base := (a.name.dropSuffix annotSuffix).toString
    match plain.find? (·.name == base) with
    | some p => pure (acc.push p |>.push a)
    | none => throw (IO.userError s!"annotated fixture {a.name}: no plain fixture {base}")

def loadManifest (suite : String) : IO Manifest := do
  let core ← Manifest.load (fixturesRoot / "manifest.json")
  let extraFixtures ←
    if suite == "core" then pure #[]
    else loadFixtureFile (comparisonsDir / "extra-fixtures.json")
  match suite with
  | "core" => pure core
  | "extended" => pure { core with fixtures := extraFixtures }
  | "all" => pure { core with fixtures := core.fixtures ++ extraFixtures }
  | "annotated" => pure { core with fixtures := ← annotatedSuite core.fixtures extraFixtures }
  | other => throw (IO.userError s!"unknown --suite '{other}' (expected core|extended|all|annotated)")

/-! ## Process helpers -/

def trim (s : String) : String := s.trimAscii.toString

def hasSubstr (haystack needle : String) : Bool :=
  needle.isEmpty || (haystack.splitOn needle).length > 1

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

/-- Freeze one fixture's named closure of `entry` together with its
`ix/compile-equations/2` sidecar (including `--equations --word-equations` so
`UInt32`/`UInt64` ops in `binarytrees`, `blake3`, `array-qsort`, `fannkuch`,
and `nsieve` do not fall back to reference bodies). Note that `--equations-out`
requires the named `.ixe` metadata table (cannot be combined with `--anon`).
`ixcc compile` (`Cli.lean:1090`) natively normalizes `ix/compile-equations/2`
without a per-name `ix addr-of` loop. -/
def freezeOne (ix : String) (dir : FilePath) (f : Fixture) : IO Json := do
  let work := dir / "work" / f.name
  IO.FS.createDirAll work
  let anonIxe := dir / s!"{f.name}.ixe"
  let eqsPath := dir / s!"{f.name}.equations.json"
  let cwd ← IO.FS.realPath fixturesRoot
  -- ix elaborates a source against the Lake workspace it runs in; an annotated source imports
  -- ix's own mode syntax, so it is copied out and compiled from the repository root.
  let (runDir, srcArg) ← if f.variant == "annotated" then do
      let copy := (← IO.FS.realPath work) / s!"{f.name}.lean"
      IO.FS.writeFile copy (← IO.FS.readFile (cwd / f.lean))
      pure (← IO.FS.realPath (cwd / ".." / ".." / ".."), copy.toString)
    else pure (cwd, f.lean)
  let anonIxe ← if anonIxe.isAbsolute then pure anonIxe
    else pure ((← IO.FS.realPath dir) / s!"{f.name}.ixe")
  let eqsPath ← if eqsPath.isAbsolute then pure eqsPath
    else pure ((← IO.FS.realPath dir) / s!"{f.name}.equations.json")
  let args := ["compile", "--no-build", "--consts", f.entryName,
    "--equations", "--word-equations",
    "--out", anonIxe.toString, "--equations-out", eqsPath.toString, srcArg]
  -- `LEAN_PATH` (set by `lake exe`) would override the search path of the workspace ix runs in.
  let env := if f.variant == "annotated" then #[("LEAN_PATH", none)] else #[]
  let (o, anonMs) ← timed (exec ix args (cwd := some runDir) (env := env))
  IO.FS.writeFile (work / "anon.log") (o.stdout ++ o.stderr)
  if o.exitCode != 0 then
    throw (IO.userError s!"{f.name}: ix compile exited {o.exitCode}:\n{firstLines o.stderr 30}")
  let eqJson ← readJson eqsPath
  let fmt ← strField eqJson "format"
  unless fmt == "ix/compile-equations/2" do
    throw (IO.userError s!"{f.name}: unexpected ix equations format '{fmt}' (expected ix/compile-equations/2)")
  let pairs ← arrField eqJson "equations"
  let theorems ← arrField eqJson "theorems"
  let failures := (eqJson.getObjVal? "failures").toOption.getD (.arr #[])
  let ixeBytes ← IO.FS.readBinFile anonIxe
  IO.println s!"froze {f.name}: {ixeBytes.size} B, {pairs.size} equations, {theorems.size} word theorems"
  return Json.mkObj [("fixture", .str f.name), ("source", .str f.lean),
    ("source_sha256", .str (← sha256File (cwd / f.lean))),
    ("closure_sha256", .str (← sha256File anonIxe)), ("closure_bytes", toJson ixeBytes.size),
    ("equations_sha256", .str (← sha256File eqsPath)),
    ("equations_format", .str fmt),
    ("equations", toJson pairs.size), ("word_theorems", toJson theorems.size),
    ("failures", toJson ((failures.getArr?.toOption.getD #[]).size)),
    ("anon_ms", toJson anonMs)]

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
    ("format", .str "ixcc/bench-peers-closures/2"),
    ("ix", .str ix.toString), ("ix_sha256", .str (← sha256File ix)),
    ("ix_version", .str (← versionLine ix.toString ["--version"])),
    ("repository", .str commit), ("dirty", toJson dirty),
    ("producer", .str "ix compile --no-build --consts entry --equations --word-equations --out X.ixe --equations-out X.equations.json SRC"),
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
  embedCert : Bool := false
  certPath : Option String := none
  closurePath : Option String := none
  equationsPath : Option String := none
  objSha256 : Option String := none
  /-- The certification level `ixcc` stated for this build (`certLevelOf`). -/
  certLevel : Option String := none
  /-- The explicit level flag the build was given (`fixtureLevel?`), and why. -/
  levelFlag : Option String := none
  levelReason : Option String := none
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
  ("embed_cert", toJson r.embedCert), ("cert_path", optJ r.certPath),
  ("closure_path", optJ r.closurePath), ("equations_path", optJ r.equationsPath),
  ("obj_sha256", optJ r.objSha256), ("artifact", .str r.artifact),
  ("cert_level", optJ r.certLevel), ("level_flag", optJ r.levelFlag),
  ("level_reason", optJ r.levelReason)]

def Rec.parse (j : Json) : Except String Rec := do
  let s (k : String) : Except String String := (j.getObjValD k).getStr?
  let envObj := (j.getObjValD "env").getObj?.toOption
  let env := match envObj with
    | some m => m.toList.filterMap fun (k, v) => (v.getStr?.toOption).map (k, ·)
    | none => []
  let numOpt (k : String) : Option Nat := (j.getObjValD k).getNat?.toOption
  let fltOpt (k : String) : Option Float := ((j.getObjValD k).getNum?.toOption).map (·.toFloat)
  return {
    fixture := ← s "fixture", rung := ← s "rung", row := ← s "row", profile := ← s "profile",
    status := ← s "status", detail := (s "detail").toOption.getD "",
    binary := (s "binary").toOption,
    prefixArgs := ((j.getObjValD "prefix_args").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption),
    env, unset := ((j.getObjValD "unset").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption),
    compileMs := fltOpt "compile_ms",
    sha256 := (s "sha256").toOption,
    textBytes := numOpt "text_bytes",
    fileBytes := numOpt "file_bytes",
    embedCert := (j.getObjValD "embed_cert").getBool?.toOption.getD false,
    certPath := (s "cert_path").toOption,
    closurePath := (s "closure_path").toOption,
    equationsPath := (s "equations_path").toOption,
    objSha256 := (s "obj_sha256").toOption,
    artifact := (s "artifact").toOption.getD "",
    certLevel := (s "cert_level").toOption,
    levelFlag := (s "level_flag").toOption,
    levelReason := (s "level_reason").toOption }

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

def isCxx (f : Fixture) : Bool :=
  f.twin.language != "c" && (f.twin.path.endsWith ".cpp" || f.twin.language.startsWith "c++" || f.twin.language == "cpp")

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
standalone executable (with `--embed-cert` on certified non-diagnostic rows) for
a `Nat` result or the C harness (`comparisons/ixcc_harness.c`) otherwise.
When `<name>.equations.json` is absent, omits `--equations` so `ixcc` runs
sidecar-free `ingressAuto`. -/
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
  let certFile := od / s!"{f.name}.cert.json"
  let bin := binOf c "process" rd.name f
  IO.FS.createDirAll (bin.parent.getD c.out)
  for p in [obj, certFile, bin] do unlinkIfExists p
  let macro? := harnessMacro? f
  let eqExists ← eqs.pathExists
  let eqFlags := if eqExists then ["--equations", eqs.toString] else []
  let libFlags := if bignat then (match c.o.bignatLib with | some l => ["--bignat-lib", l] | none => []) else []
  let extraFlags := if rd.flagless then [] else c.o.ixccFlags
  let level? := if rd.flagless || (flags ++ extraFlags).any levelFlagNames.contains then none
    else fixtureLevel? f flags
  let levelFlags := (level?.map fun (flag, _) => [flag]).getD []
  let wantEmbed := macro?.isNone && !rd.diagnostic && c.o.embedCert
  let wantEmitCert := macro?.isSome && macro? != some "RET_UNSUPPORTED" && !rd.diagnostic && c.o.embedCert
  let mkArgs (embed emitCert : Bool) : List String :=
    let exeFlags :=
      if macro?.isNone then
        ["--exe", bin.toString, "--stack", toString c.o.stack, "--region", toString c.o.region] ++
        (if rd.flagless then []
         else if embed then ["--embed-cert", "--cert-mode", c.o.certMode]
         else if c.o.embedCert then [] else ["--no-embed-cert"])
      else if emitCert then
        ["--emit-cert", certFile.toString]
      else []
    ["compile", closure.toString] ++ eqFlags ++ ["--root", f.entryName, "-o", obj.toString] ++
      exeFlags ++ flags ++ extraFlags ++ levelFlags ++ libFlags
  let runCompile (embed emitCert : Bool) := do
    let args := mkArgs embed emitCert
    let (o, ms) ← timed (exec c.o.ixcc args (env := #[("IX_BIGNAT_LIB", c.o.bignatLib)]))
    return (o, ms, args)
  let (o1, ms1, args1) ← runCompile wantEmbed wantEmitCert
  -- Graceful fallback if an older ixcc binary rejects `--embed-cert` / `--cert-mode` / `--emit-cert` (exit 2)
  let (o, ms, args, didEmbed, didEmitCert) ←
    if (wantEmbed || wantEmitCert) && o1.exitCode == 2 &&
        (hasSubstr o1.stderr "embed-cert" || hasSubstr o1.stderr "cert-mode" || hasSubstr o1.stderr "emit-cert") then
      let (o2, ms2, args2) ← runCompile false false
      pure (o2, ms2, args2, false, false)
    else
      let certified := o1.exitCode == 0 && (certLevelOf o1.stdout).isSome
      pure (o1, ms1, args1, wantEmbed && certified, wantEmitCert && certified)
  IO.FS.writeFile (od / "compile.stdout") o.stdout
  IO.FS.writeFile (od / "compile.stderr") o.stderr
  let closureReal ← try pure (some (← IO.FS.realPath closure).toString) catch _ => pure none
  let eqsReal ← if eqExists then (try pure (some (← IO.FS.realPath eqs).toString) catch _ => pure none) else pure none
  let certReal ← if didEmitCert && (← certFile.pathExists) then
      try pure (some (← IO.FS.realPath certFile).toString) catch _ => pure none
    else pure none
  let objSha ← if o.exitCode == 0 && (← obj.pathExists) then
      try pure (some (← sha256File obj)) catch _ => pure none
    else pure none
  let rec0 : Rec := { base with
    commands := #[c.o.ixcc :: args], compileMs := some ms,
    textBytes := ← textBytes obj, embedCert := didEmbed,
    certPath := certReal, closurePath := closureReal, equationsPath := eqsReal, objSha256 := objSha,
    certLevel := if o.exitCode == 0 then certLevelOf o.stdout else none,
    levelFlag := level?.map (·.1), levelReason := level?.map (·.2) }
  let status := match o.exitCode with
    | 0 => "built" | 1 => "declined" | 6 => "declined (kernel limit)" | 3 => "rejected"
    | 2 => "failed (usage)" | _ => s!"failed (exit {o.exitCode})"
  if o.exitCode != 0 then
    return [{ rec0 with status, detail := firstLines o.stderr 20, embedCert := false, certPath := none }]
  let explicitLevel := level?.isSome || (flags ++ extraFlags).any levelFlagNames.contains
  if o.exitCode == 0 && !explicitLevel && !(rec0.certLevel.any (·.startsWith "grounded")) then
    let built := rec0.certLevel.getD "an unstated level"
    let detail := s!"built at {built} without a level flag; the default must be grounded"
    return [{ rec0 with status := "failed (level)", embedCert := false, certPath := none, detail }]
  let process ← match macro? with
    | none =>
      let art := if didEmbed then s!"standalone --exe --embed-cert (mode {c.o.certMode})" else "standalone --exe"
      finish { rec0 with artifact := art } bin
    | some "RET_UNSUPPORTED" =>
      pure { rec0 with status := "unsupported", detail := s!"no harness decoder for {resultType f}", embedCert := false, certPath := none }
    | some m => attempt rec0 do
      let cmds ← IO.mkRef rec0.commands
      let harness ← IO.FS.realPath (comparisonsDir / "ixcc_harness.c")
      let _ ← step cmds c.gcc (["-O2"] ++ omitFpFlags ++ [s!"-D{m}", harness.toString, obj.toString,
        "-o", bin.toString]) (env := unhardened)
      let art := if certReal.isSome then s!"ixcc_harness.c -D{m} (+ --emit-cert)" else s!"ixcc_harness.c -D{m}"
      finish { rec0 with commands := ← cmds.get, artifact := art, embedCert := false } bin
  let mut recs := [process]
  -- K1 entry profile: the object with the runner's driver and ixcc adapter
  if isK1 f then
    let ebin := binOf c "entry" rd.name f
    IO.FS.createDirAll (ebin.parent.getD c.out)
    let erec : Rec := { rec0 with profile := "entry", artifact := "driver.c + row_ixcc.c", embedCert := false }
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
    -- the generated C's own code size (excludes libleanrt): compile it alone to an object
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
  -- Honor `--rc-twins` (intrusive-RC recycling C++ twins for nqueens & const_fold)
  -- and `--fair-big-div` (2-call mpz_tdiv_q + mpz_tdiv_r twin for big-div).
  let (srcPath, artifactLabel) ←
    if c.o.rcTwins then
      match rcTwinRelPath? f with
      | some rel => pure (fixturesRoot / rel, s!"{rel} (--rc-twins)")
      | none =>
        if c.o.fairBigDiv && f.name == "big-div" then
          pure (comparisonsDir / "twins" / "big-div" / "big_div_fair.c", "twins/big-div/big_div_fair.c (--fair-big-div)")
        else pure (fixturesRoot / f.twin.path, f.twin.path)
    else if c.o.fairBigDiv && f.name == "big-div" then
      pure (comparisonsDir / "twins" / "big-div" / "big_div_fair.c", "twins/big-div/big_div_fair.c (--fair-big-div)")
    else pure (fixturesRoot / f.twin.path, f.twin.path)
  let base : Rec := {
    fixture := f.name, rung := f.rung, row := rd.name, profile := "process", status := "",
    artifact := artifactLabel }
  let bin := binOf c "process" rd.name f
  IO.FS.createDirAll (bin.parent.getD c.out)
  unlinkIfExists bin
  let cxx := isCxx f || srcPath.toString.endsWith ".cpp"
  let compiler ← if useGcc then needEnv (if cxx then "BENCH_GXX" else "BENCH_GCC")
    else needEnv (if cxx then "BENCH_CLANGXX" else "BENCH_CLANG")
  let src ← IO.FS.realPath srcPath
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
  -- Use pure-C99 twin under comparisons/twins/ when the manifest twin is C++
  -- (enabling CompCert coverage on K2-K3: nqueens, rbmap, rbmap_fbip, const_fold).
  let (srcPath?, artifactLabel) ←
    if c.o.fairBigDiv && f.name == "big-div" then
      pure (some (comparisonsDir / "twins" / "big-div" / "big_div_fair.c"), "twins/big-div/big_div_fair.c (--fair-big-div)")
    else if isCxx f then
      match compcertCTwin? f with
      | some p =>
        if ← p.pathExists then pure (some p, p.toString)
        else pure (none, f.twin.path)
      | none => pure (none, f.twin.path)
    else
      pure (some (fixturesRoot / f.twin.path), f.twin.path)
  let base : Rec := {
    fixture := f.name, rung := f.rung, row := rd.name, profile := "process", status := "",
    artifact := artifactLabel }
  let some srcPath := srcPath?
    | return [{ base with status := "unsupported", detail := "the twin is C++; CompCert compiles C only" }]
  let ccomp ← needEnv "BENCH_CCOMP"
  let bin := binOf c "process" rd.name f
  IO.FS.createDirAll (bin.parent.getD c.out)
  unlinkIfExists bin
  let src ← IO.FS.realPath srcPath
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

/-- The Koka 3.2.2 row: compiles `twins/<fixture>/<ident>.kk` with `koka -O2`
(Perceus reference counting + FBIP) into an isolated build directory. -/
def buildKoka (c : Ctx) (rd : RowDef) (f : Fixture) : IO (List Rec) := do
  let base : Rec := { fixture := f.name, rung := f.rung, row := rd.name, profile := "process", status := "" }
  let twin := comparisonsDir / "twins" / f.name / s!"{f.ident}.kk"
  unless ← twin.pathExists do
    return [{ base with status := "unsupported", detail := s!"no Koka twin {twin}" }]
  let koka ← needEnv "BENCH_KOKA"
  let rtEnv ← twinEnv "koka" f
  let od := objDir c rd.name f
  IO.FS.createDirAll od
  let bin := binOf c "process" rd.name f
  IO.FS.createDirAll (bin.parent.getD c.out)
  unlinkIfExists bin
  let twinAbs ← IO.FS.realPath twin
  let process ← attempt { base with env := rtEnv, artifact := twin.toString } do
    let cmds ← IO.mkRef #[]
    let args := ["-O2", s!"--outputdir={od}", "-o", bin.toString, twinAbs.toString]
    let (_, ms) ← timed (step cmds koka args (env := unhardened))
    let _ ← exec "chmod" ["+x", bin.toString]
    finish { base with
      env := rtEnv, artifact := twin.toString, commands := ← cmds.get, compileMs := some ms,
      textBytes := ← textBytes bin } bin
  return [process]

/-- The Rust (`rustc`) row: compiles `twins/<fixture>/<ident>.rs` with
`rustc -C opt-level=3` (linking `libgmp` for K5). For K1, the binary embeds
`twins/rust/bench_entry.rs` so `--entry REPS WARMUP ARGS` selects entry mode,
matching OCaml and CakeML. -/
def buildRustc (c : Ctx) (rd : RowDef) (f : Fixture) : IO (List Rec) := do
  let base : Rec := { fixture := f.name, rung := f.rung, row := rd.name, profile := "process", status := "" }
  let twin := comparisonsDir / "twins" / f.name / s!"{f.ident}.rs"
  unless ← twin.pathExists do
    return [{ base with status := "unsupported", detail := s!"no Rust twin {twin}" }]
  let rustc := (← env? "BENCH_RUSTC").getD "rustc"
  let rtEnv ← twinEnv "rust" f
  let bin := binOf c "process" rd.name f
  IO.FS.createDirAll (bin.parent.getD c.out)
  unlinkIfExists bin
  let twinAbs ← IO.FS.realPath twin
  let gmpArgs ← if f.rung == "K5" then do
      let lib ← needEnv "BENCH_GMP_LIB"
      pure ["-L", s!"native={lib}", "-C", s!"link-arg=-Wl,-rpath,{lib}"]
    else pure []
  let process ← attempt { base with env := rtEnv, artifact := twin.toString } do
    let cmds ← IO.mkRef #[]
    let args := ["-C", "opt-level=3", "-o", bin.toString, twinAbs.toString] ++ gmpArgs
    let (_, ms) ← timed (step cmds rustc args (env := unhardened))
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
      profile := "entry", prefixArgs := ["--entry"],
      artifact := "bench_entry.rs --entry" } ebin]
  return recs

def buildRow (c : Ctx) (rd : RowDef) (f : Fixture) : IO (List Rec) :=
  match rd.kind with
  | .ixcc flags bignat => buildIxcc c rd flags bignat f
  | .leanClang => buildLean c rd f
  | .cc useGcc level => buildCc c rd useGcc level f
  | .compcert => buildCompcert c rd f
  | .ocaml ox => buildOcaml c rd ox f
  | .cakeml => buildCakeml c rd f
  | .koka => buildKoka c rd f
  | .rustc => buildRustc c rd f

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
    ("koka", .str (← versionLine (← get "BENCH_KOKA") ["--version"])),
    ("rustc", .str (← versionLine ((← env? "BENCH_RUSTC").getD "rustc") ["--version"])),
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
    ("format", .str "ixcc/bench-peers-build/2"),
    ("repository", .str commit), ("dirty", toJson dirty),
    ("suite", .str o.suite),
    ("fairness_flags", Json.mkObj [
      ("rc_twins", toJson o.rcTwins),
      ("fair_big_div", toJson o.fairBigDiv),
      ("embed_cert", toJson o.embedCert),
      ("cert_mode", .str o.certMode)]),
    ("rows", Json.arr ((rowNames.filterMap rowDef?).map fun rd => Json.mkObj [
      ("name", .str rd.name), ("diagnostic", toJson rd.diagnostic),
      ("memory_policy", .str rd.memoryPolicy), ("note", .str rd.note)]).toArray),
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

/-! ## Check (including `ixcc verify-exe` gate for standalone certified binaries) -/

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
    -- Verify binary SHA-256 against build.json when recorded, run `ixcc verify-exe`
    -- on standalone certified `ixcc` executables (`--embed-cert`), and run
    -- `ixcc check-cert` (+ object SHA-256 verification) on `.o`-harnessed certified
    -- `ixcc` fixtures (`--emit-cert`) so 100% of certified rows are verified.
    let mut certGateOk := true
    let mut certGateWhy := ""
    let mut certKind : Option String := none
    if let (some bin, some wantSha) := (r.binary, r.sha256) then
      let gotSha ← sha256File bin
      unless gotSha == wantSha do
        certGateOk := false
        certGateWhy := s!"binary SHA-256 mismatch (expected {wantSha}, got {gotSha})"
    if certGateOk && r.embedCert && r.profile == "process" then
      certKind := some "verify-exe"
      if let some bin := r.binary then
        let vout ← exec o.ixcc (["verify-exe", bin] ++ verifyLevelFlags r.certLevel)
        if vout.exitCode != 0 then
          certGateOk := false
          certGateWhy := s!"ixcc verify-exe failed (exit {vout.exitCode}): {firstLines (vout.stderr ++ vout.stdout) 6}"
        else
          IO.println s!"{r.fixture} {r.row} verify-exe: ok"
    else if certGateOk && r.certPath.isSome && r.profile == "process" then
      certKind := some "check-cert"
      let some certPath := r.certPath | pure ()
      let closurePath := r.closurePath.getD ((closuresDir o out) / s!"{r.fixture}.ixe").toString
      let eqFlags := match r.equationsPath with
        | some ep => ["--equations", ep]
        | none => []
      let tmpDir := out / "tmp"
      IO.FS.createDirAll tmpDir
      let checkObj := tmpDir / s!"check-cert.{r.row}.{r.fixture}.o"
      unlinkIfExists checkObj
      let vargs := ["check-cert", closurePath] ++ eqFlags ++
        ["--root", f.entryName, "--cert", certPath, "-o", checkObj.toString]
      let vout ← exec o.ixcc vargs
      if vout.exitCode != 0 then
        unlinkIfExists checkObj
        certGateOk := false
        certGateWhy := s!"ixcc check-cert failed (exit {vout.exitCode}): {firstLines (vout.stderr ++ vout.stdout) 6}"
      else
        if let some wantObjSha := r.objSha256 then
          let gotObjSha ← sha256File checkObj
          unless gotObjSha == wantObjSha do
            certGateOk := false
            certGateWhy := s!"ixcc check-cert object SHA-256 mismatch (expected {wantObjSha}, got {gotObjSha})"
        unlinkIfExists checkObj
        if certGateOk then
          IO.println s!"{r.fixture} {r.row} check-cert: ok"
    let expected ← IO.FS.readFile (fixturesRoot / f.expected)
    let sizes := [("test", f.testArgs, some expected)] ++
      (if o.bench then [("bench", f.benchArgs, f.benchExpected)] else [])
    for (size, args, want?) in sizes do
      let some want := want? | continue
      if !certGateOk then
        failures := failures + 1
        IO.eprintln s!"{r.fixture} {r.row} {r.profile} {size}: {certGateWhy}"
        results := results.push (Json.mkObj [("fixture", .str r.fixture), ("row", .str r.row),
          ("profile", .str r.profile), ("size", .str size), ("ok", toJson false),
          ("verify_exe_ok", if certKind == some "verify-exe" then toJson false else .null),
          ("check_cert_ok", if certKind == some "check-cert" then toJson false else .null),
          ("cert_verified", toJson false),
          ("why", .str certGateWhy),
          ("wall_ms", .null), ("maxrss_kib", .null)])
        continue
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
        ("profile", .str r.profile), ("size", .str size), ("ok", toJson ok),
        ("verify_exe_ok", if certKind == some "verify-exe" then toJson true else .null),
        ("check_cert_ok", if certKind == some "check-cert" then toJson true else .null),
        ("cert_verified", if certKind.isSome then toJson true else .null),
        ("why", .str why),
        ("wall_ms", toJson (x.wallNs.toFloat / 1e6)), ("maxrss_kib", toJson x.maxrssKib)])
      IO.println s!"{r.fixture} {r.row} {r.profile} {size}: {if ok then "ok" else "FAIL"} ({fmt (x.wallNs.toFloat / 1e6) 1} ms, {x.maxrssKib} KiB)"
  -- merge with earlier results for other selections
  let path := out / "check.json"
  let earlier ← if ← path.pathExists then arrField (← readJson path) "results" else pure #[]
  let key (j : Json) : String := s!"{(j.getObjValD "fixture").getStr?.toOption.getD ""}|{(j.getObjValD "row").getStr?.toOption.getD ""}|{(j.getObjValD "profile").getStr?.toOption.getD ""}|{(j.getObjValD "size").getStr?.toOption.getD ""}"
  let fresh := results.map key
  let kept := earlier.filter fun j => !fresh.contains (key j)
  IO.FS.writeFile path ((Json.mkObj [("format", .str "ixcc/bench-peers-check/2"),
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
        let valid := o.gate.isNone || quiet
        for (r, x, ns) in results do
          appendLine h (Json.mkObj [("kind", .str "sample"), ("session", toJson session),
            ("fixture", .str r.fixture), ("rung", .str r.rung), ("row", .str r.row), ("block", toJson block),
            ("attempt", toJson attemptNo), ("valid", toJson valid), ("quiet", toJson quiet),
            ("sibling_busy", toJson sib), ("other_busy_cpus", toJson others), ("waited_s", toJson waited),
            ("loadavg", .str load), ("ns_per_call", optJ ns), ("launch", x.raw),
            ("plan", planJson (planOf r))])
        -- Disturbed attempts remain logged with valid=false (never silently promoted to valid=true)
        if !valid then invalid := invalid + 1
        if valid || attemptNo + 1 ≥ (o.gate.getD {}).attempts then break
        attemptNo := attemptNo + 1
    let elapsed := ((← IO.monoNanosNow) - t0).toFloat / 1e9
    IO.println s!"block {block + 1}/{o.blocks} done ({fmt elapsed 0} s elapsed, {invalid} disturbed attempts so far)"
  appendLine h (Json.mkObj [("kind", .str "end"), ("session", toJson session), ("invalid_attempts", toJson invalid),
    ("environment_end", ← environment o.cpu)])
  IO.println s!"samples appended to {samplesPath}"

/-! ## Report (with peak RSS, `sum-loop` C-collapse exclusion, strict K1 entry geomean, K5 stratification) -/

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

def fmtRss (kib : Float) : String :=
  if kib ≥ 1048576.0 then s!"{fmt (kib / 1048576.0) 2} GiB"
  else if kib ≥ 1024.0 then s!"{fmt (kib / 1024.0) 1} MiB"
  else s!"{fmt kib 0} KiB"

def rungs : List String := ["K1", "K2", "K3", "K4", "K5"]

/-- Paired per-block ratios `row / base` (speedup of `base` over `row` when above 1). -/
def pairedRatios (ss : Array PSample) (fixture row base : String) : Array Float := Id.run do
  let mine := ss.filter fun s => s.valid && s.fixture == fixture && s.row == row
  let mut out := #[]
  for s in mine do
    if let some b := ss.find? fun t => t.valid && t.fixture == fixture && t.row == base && t.block == s.block && t.session == s.session then
      if b.ns > 0 then out := out.push (s.ns / b.ns)
  return out

/-- Whether `(fixture, row)` is excluded from geometric-mean aggregates for
fairness (`sum-loop` is excluded from Clang/GCC/rustc geomeans because LLVM/GCC
collapse the $O(n)$ loop to $O(1)$ closed-form arithmetic). -/
def excludedFromGeomean (fixture row : String) : Bool :=
  fixture == "sum-loop" && (isCTwinRow row || row == "rustc")

def rungJson (rung row : String) (v : Option (Float × Float × Float)) (nHave total : Nat)
    (excluded : List String := []) : Json :=
  let num (x : Float) : Json := if v.isSome then toJson x else .null
  let (g, lo, hi) := v.getD (0, 0, 0)
  Json.mkObj [("rung", .str rung), ("row", .str row), ("geomean", num g), ("low", num lo), ("high", num hi),
    ("fixtures_with_data", toJson nHave), ("fixtures", toJson total),
    ("excluded_fixtures", toJson excluded)]

def reportProfile (manifest : Manifest) (out : FilePath) (profile : String) (base : String) :
    IO (String × Json × List (String × String × Option (Float × Float × Float) × Nat × Nat)) := do
  let ss ← loadSamples out profile
  if ss.isEmpty then return ("", .null, [])
  let seenRows := (ss.map (·.row)).toList.eraseDups
  let rows := (rowDefs.map (·.name)).filter seenRows.contains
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
      let collapseTag := if excludedFromGeomean f.name row then " *(O(1)-collapsed; excl. from C/Rust geomean)*" else ""
      let cell := if row == base || ratios.isEmpty then fmtTime med ++ collapseTag
        else
          let (lo, hi) := bootstrap ratios
          s!"{fmtTime med} ({fmtRatio (median ratios)}× [{fmtRatio lo}, {fmtRatio hi}])" ++ collapseTag
      cells := cells.push cell
      rowJson := rowJson.push (Json.mkObj [("row", .str row), ("median_ns", toJson med), ("median_maxrss_kib", toJson rss),
        ("samples", toJson mine.size), ("ratio_to_base", if ratios.isEmpty then .null else toJson (median ratios)),
        ("excluded_from_geomean", toJson (excludedFromGeomean f.name row))])
    md := md ++ s!"| {f.name} ({f.rung}) | " ++ " | ".intercalate cells.toList ++ " |\n"
    fixtureJson := fixtureJson.push (Json.mkObj [("fixture", .str f.name), ("rung", .str f.rung), ("rows", Json.arr rowJson)])
  -- Peak RSS table for process profile (essential when comparing immortal bump vs RC/GC)
  if profile == "process" then
    md := md ++ "\n### Peak RSS (median `ru_maxrss` over valid blocks)\n\n"
    md := md ++ "| Fixture | " ++ " | ".intercalate rows ++ " |\n|---|" ++ "".intercalate (rows.map fun _ => "---:|") ++ "\n"
    for f in fixtures do
      let mut cells : Array String := #[]
      for row in rows do
        let mine := (ss.filter fun s => s.valid && s.fixture == f.name && s.row == row)
        if mine.isEmpty then cells := cells.push "—"
        else cells := cells.push (fmtRss (median (mine.map (·.rssKib.toFloat))))
      md := md ++ s!"| {f.name} ({f.rung}) | " ++ " | ".intercalate cells.toList ++ " |\n"
  -- per rung: geometric mean of per-fixture median ratios over the fixtures both rows have
  md := md ++ s!"\n### Geometric mean of row / `{base}` per rung\n\nOver the fixtures where both rows have valid samples (the count is given); a 95% interval from a hierarchical bootstrap over blocks. `sum-loop` is excluded from Clang/GCC/rustc geomeans because Clang/GCC/rustc collapse the loop to O(1) closed-form arithmetic."
  if profile == "process" then
    md := md ++ " **Note:** K1 process-profile ratios include startup overhead on sub-10ms fixtures (`tak`, `gcd`, `even-odd`); headline K1 geomeans come strictly from the `entry` profile.\n\n"
  else
    md := md ++ "\n\n"
  let otherRows := rows.filter (· != base)
  md := md ++ "| Rung | " ++ " | ".intercalate otherRows ++ " |\n|---|" ++ "".intercalate (otherRows.map fun _ => "---:|") ++ "\n"
  let mut table : List (String × String × Option (Float × Float × Float) × Nat × Nat) := []
  let mut rungJsons : Array Json := #[]
  for rung in rungs do
    let inRung := fixtures.filter (·.rung == rung)
    if inRung.isEmpty then continue
    let mut cells : Array String := #[]
    for row in otherRows do
      let excluded := (inRung.filter fun f => excludedFromGeomean f.name row).toList.map (·.name)
      let eligible := inRung.filter fun f => !excludedFromGeomean f.name row
      let groups := eligible.map fun f => pairedRatios ss f.name row base
      let nHave := (groups.filter (!·.isEmpty)).size
      if nHave == 0 then
        cells := cells.push "—"
        table := table ++ [(rung, row, none, 0, eligible.size)]
        rungJsons := rungJsons.push (rungJson rung row none 0 eligible.size excluded)
      else
        let (g, lo, hi) := geomeanBootstrap groups
        cells := cells.push s!"{fmtRatio g}× [{fmtRatio lo}, {fmtRatio hi}] ({nHave}/{eligible.size})"
        table := table ++ [(rung, row, some (g, lo, hi), nHave, eligible.size)]
        rungJsons := rungJsons.push (rungJson rung row (some (g, lo, hi)) nHave eligible.size excluded)
    md := md ++ s!"| {rung} | " ++ " | ".intercalate cells.toList ++ " |\n"
  -- Strict common-intersection pairwise geometric means (`rowA / rowB`) over the exact set of
  -- eligible fixtures where BOTH peers have valid paired samples in the same (session, block).
  let mut pairwiseJsons : Array Json := #[]
  if rows.length ≥ 2 then
    md := md ++ "\n### Strict common-intersection geometric means per peer pair (`row / col`)\n\n"
    md := md ++ "Each cell `(row, col)` is the geometric mean of paired per-block ratios `row / col` (> 1: `col` is faster) computed strictly over the exact fixture intersection where **both** peers have valid paired samples (excluding `sum-loop` whenever either peer is Clang/GCC/rustc); `(n)` is the common-intersection fixture count. Intervals (95% hierarchical bootstrap over blocks) reflect measurement uncertainty.\n\n"
    md := md ++ "| Row \\ Col | " ++ " | ".intercalate rows ++ " |\n|---|" ++ "".intercalate (rows.map fun _ => "---:|") ++ "\n"
    for rowA in rows do
      let mut cells : Array String := #[]
      for rowB in rows do
        if rowA == rowB then
          cells := cells.push "1.00×"
        else
          let eligible := fixtures.filter fun f => !excludedFromGeomean f.name rowA && !excludedFromGeomean f.name rowB
          let groups := eligible.map fun f => pairedRatios ss f.name rowA rowB
          let nHave := (groups.filter (!·.isEmpty)).size
          if nHave == 0 then
            cells := cells.push "—"
          else
            let (g, lo, hi) := geomeanBootstrap groups
            cells := cells.push s!"{fmtRatio g}× ({nHave})"
            pairwiseJsons := pairwiseJsons.push (Json.mkObj [
              ("scope", .str "all"), ("row_a", .str rowA), ("row_b", .str rowB),
              ("geomean", toJson g), ("low", toJson lo), ("high", toJson hi),
              ("common_fixtures", toJson nHave)])
      md := md ++ s!"| `{rowA}` | " ++ " | ".intercalate cells.toList ++ " |\n"
    for rung in rungs do
      let inRung := fixtures.filter (·.rung == rung)
      if inRung.isEmpty then continue
      let activeRows := rows.filter fun rw =>
        inRung.any fun f => ss.any fun s => s.valid && s.fixture == f.name && s.row == rw
      if activeRows.length < 2 then continue
      md := md ++ s!"\n#### {rung} strict common-intersection pairwise geomeans (`row / col`)\n\n"
      md := md ++ "| Row \\ Col | " ++ " | ".intercalate activeRows ++ " |\n|---|" ++ "".intercalate (activeRows.map fun _ => "---:|") ++ "\n"
      for rowA in activeRows do
        let mut cells : Array String := #[]
        for rowB in activeRows do
          if rowA == rowB then
            cells := cells.push "1.00×"
          else
            let eligible := inRung.filter fun f => !excludedFromGeomean f.name rowA && !excludedFromGeomean f.name rowB
            let groups := eligible.map fun f => pairedRatios ss f.name rowA rowB
            let nHave := (groups.filter (!·.isEmpty)).size
            if nHave == 0 then
              cells := cells.push "—"
            else
              let (g, lo, hi) := geomeanBootstrap groups
              cells := cells.push s!"{fmtRatio g}× [{fmtRatio lo}, {fmtRatio hi}] ({nHave})"
              pairwiseJsons := pairwiseJsons.push (Json.mkObj [
                ("scope", .str rung), ("row_a", .str rowA), ("row_b", .str rowB),
                ("geomean", toJson g), ("low", toJson lo), ("high", toJson hi),
                ("common_fixtures", toJson nHave)])
        md := md ++ s!"| `{rowA}` | " ++ " | ".intercalate cells.toList ++ " |\n"
  -- K5 stratification: GMP-assembly peers vs verified pure bignums
  if profile == "process" && fixtures.any (·.rung == "K5") then
    let k5Fixtures := fixtures.filter (·.rung == "K5")
    let gmpPresent := k5GmpRows.filter rows.contains
    let purePresent := k5PureBignumRows.filter rows.contains
    md := md ++ "\n### K5 Stratified Summary (GMP-assembly peers vs verified pure bignums)\n\n"
    md := md ++ "- **GMP-assembly peers** (hand-tuned x86-64 GMP assembly via C, CompCert, Rust, Lean `libleanrt`, or OCaml/OxCaml Zarith): " ++
      (if gmpPresent.isEmpty then "none measured" else ", ".intercalate (gmpPresent.map fun r => s!"`{r}`")) ++ "\n"
    md := md ++ "- **Verified pure bignums** (machine-checked / pure-functional bignum algorithms, zero GMP assembly): " ++
      (if purePresent.isEmpty then "none measured" else ", ".intercalate (purePresent.map fun r => s!"`{r}`")) ++ "\n\n"
    if !purePresent.isEmpty && !gmpPresent.isEmpty then
      md := md ++ "| K5 Fixture | Verified pure bignums (median wall, RSS) | GMP-assembly peers (median wall, RSS) |\n|---|---|---|\n"
      for f in k5Fixtures do
        let fmtGroup (rs : List String) : String :=
          let parts := rs.filterMap fun row =>
            let mine := ss.filter fun s => s.valid && s.fixture == f.name && s.row == row
            if mine.isEmpty then none
            else
              let t := fmtTime (median (mine.map (·.ns)))
              let r := fmtRss (median (mine.map (·.rssKib.toFloat)))
              some s!"`{row}`: {t} ({r})"
          if parts.isEmpty then "—" else "; ".intercalate parts
        md := md ++ s!"| {f.name} | {fmtGroup purePresent} | {fmtGroup gmpPresent} |\n"
  let json := Json.mkObj [("profile", .str profile), ("base", .str base), ("fixtures", Json.arr fixtureJson),
    ("rungs", Json.arr rungJsons), ("pairwise_common_intersection", Json.arr pairwiseJsons)]
  return (md, json, table)

def texRatio (v : Option (Float × Float × Float)) (nHave total : Nat) : String :=
  match v with
  | none => "---"
  | some (g, _, _) =>
    let s := if g ≥ 100 then fmt g 0 else if g ≥ 10 then fmt g 1 else fmt g 2
    s!"{s}$\\times$" ++ (if nHave < total then s!"$^\{{nHave}/{total}}$" else "")

def cmdReport (manifest : Manifest) (out : FilePath) (o : POpts) : IO Unit := do
  let out ← IO.FS.realPath out
  let recs ← loadRecs out
  let base := o.baseRow
  let (pmd, pjson, ptable) ← reportProfile manifest out "process" base
  let (emd, ejson, etable) ← reportProfile manifest out "entry" base
  -- build outcomes that are not `built`
  let mut statusMd := "## Rows not measured\n\n| Fixture | Row | Profile | Status | Detail |\n|---|---|---|---|---|\n"
  for r in recs.filter (·.status != "built") do
    statusMd := statusMd ++ s!"| {r.fixture} | {r.row} | {r.profile} | {r.status} | {((r.detail.splitOn "\n").headD "").replace "|" "\\|"} |\n"
  let sizeMd := Id.run do
    let mut s := "## Code size and compile time (process programs)\n\nNote: `ixcc` `.text` includes IxCC's entire LIR runtime (`rt_rc_*`, `rt_bignat_*`) linked inside `f.o`, whereas `lean-clang` `.text` measures `f.o` alone (excluding shared `libleanrt`).\n\n| Fixture | Row | `.text` B | file B | compile ms | cert verification |\n|---|---|---:|---:|---:|---|\n"
    for r in (recs.filter fun r => r.status == "built" && r.profile == "process") do
      let certCol :=
        match r.certLevel with
        | none => "no (no certification line)"
        | some l =>
          if r.embedCert then s!"{l}, verify-exe"
          else if r.certPath.isSome then s!"{l}, check-cert"
          else s!"{l}, not re-verified"
      s := s ++ s!"| {r.fixture} | {r.row} | {(r.textBytes.map toString).getD "—"} | {(r.fileBytes.map toString).getD "—"} | {(r.compileMs.map (fmt · 0)).getD "—"} | {certCol} |\n"
    return s
  let build ← readJson (out / "build.json")
  let ff := build.getObjValD "fairness_flags"
  let rcTwinsEnabled := (ff.getObjValD "rc_twins").getBool?.toOption.getD false
  let fairBigDivEnabled := (ff.getObjValD "fair_big_div").getBool?.toOption.getD false
  let mut fairnessWarnings : List String := []
  if !rcTwinsEnabled then
    fairnessWarnings := fairnessWarnings ++ ["`--rc-twins` was DISABLED during build (C++ `nqueens.cpp`/`cfold.cpp` leak memory without freeing)"]
  if !fairBigDivEnabled then
    fairnessWarnings := fairnessWarnings ++ ["`--fair-big-div` was DISABLED during build (`big_div.c` uses 1-call `mpz_tdiv_qr` instead of 2-call `mpz_tdiv_q`+`mpz_tdiv_r`)"]
  if isUnstratifiedAutoRow base then
    fairnessWarnings := fairnessWarnings ++ [s!"base row `{base}` uses unstratified `--rc auto` (may mix RC and immortal bump fallback); use `--base ixcc-rc-opt` for publication headline tables"]
  let warningBannerMd :=
    if fairnessWarnings.isEmpty then ""
    else "> [!WARNING]\n> **Fairness / Methodology Stamp:**\n" ++
      "".intercalate (fairnessWarnings.map fun w => s!"> - {w}\n") ++ "\n"
  let rowsMd := Id.run do
    let mut s := "## Rows\n\n| Row | Diagnostic | Memory policy | Definition |\n|---|---|---|---|\n"
    for rd in rowDefs do
      s := s ++ s!"| `{rd.name}` | {if rd.diagnostic then "yes" else ""} | {rd.memoryPolicy} | {rd.note} |\n"
    return s
  let fairnessMd := "## Fairness & Methodology Notes\n\n" ++
    "- **Certified-RC headline row:** Certified `ixcc-rc-opt` (`--rc on --opt`, verified via `ixcc verify-exe` on standalone binaries and `ixcc check-cert` on `.o`-harnessed fixtures) is the primary headline row; never mix immortal `--rc off` fallbacks and `--rc on` in one unstratified `--rc auto` headline geomean. Pair immortal rows (`ixcc-off`, `ixcc-off-opt`, `ixcc-bignat`) with the Peak RSS table above.\n" ++
    "- **C++ & CompCert twins (`--rc-twins` default ON):** Upstream `nqueens.cpp` and `cfold.cpp` do not free memory; `--rc-twins` (default ON; `--no-rc-twins` to opt out) builds intrusive-RC recycling C++ controls (`nqueens_rc.cpp`, `cfold_rc.cpp`). CompCert uses pure-C99 intrusive-RC twins on K2–K3 (`nqueens.c`, `rbmap.c` with genuine `rc == 1` reuse checks, `const_fold.c`, `deriv.c` with 64-entry stack drop buffer).\n" ++
    "- **Clang/GCC optimization parity:** Both `-O2` and `-O3` rows (`clang-O2`, `clang-O3`, `gcc-O2`, `gcc-O3`) are built and reported alongside `leanc -O3` and `ocamlopt -O3`.\n" ++
    "- **`sum-loop` closed-form collapse:** Excluded from Clang/GCC/rustc geometric means because Clang/GCC/rustc fold the loop to O(1) closed-form arithmetic.\n" ++
    "- **K1 startup bias:** `paper-table.tex` computes K1 headline geometric means **strictly from the `entry` profile** (never falling back to process-profile `tak`/`gcd`/`even-odd`).\n" ++
    "- **K5 bignum stratification (`--fair-big-div` default ON):** K5 separates GMP-assembly peers (`lean-clang`, C, `compcert`, `ocaml`, `oxcaml`, `rustc`) from verified pure bignums (`ixcc-bignat`, `cakeml`). `--fair-big-div` (default ON; `--no-fair-big-div` to opt out) selects the 2-call `mpz_tdiv_q` + `mpz_tdiv_r` twin matching Lean/IxCC/OCaml/CakeML.\n" ++
    "- **Peer harness asymmetries:** OCaml's K1 entry harness calls through an indirect closure (`Sys.opaque_identity`) and boxes `Int64` in `gcd`; CakeML v3479 boxes every `Word64` op (`blake3`) and uses `--gc=simple` (heap-size sensitive, configured in `twins/cakeml/env.json`).\n"
  IO.FS.writeFile (out / "report.md") (s!"# IxCC peer comparison\n\nRepository `{(build.getObjValD "repository").getStr?.toOption.getD "?"}`; base row `{base}`; versions and fairness flags in `build.json`.\n\n" ++
    warningBannerMd ++ rowsMd ++ "\n" ++ fairnessMd ++ "\n" ++ pmd ++ "\n" ++ emd ++ "\n" ++ statusMd ++ "\n" ++ sizeMd)
  IO.FS.writeFile (out / "report.json") ((Json.mkObj [("format", .str "ixcc/bench-peers-report/3"),
    ("base", .str base),
    ("fairness_flags", ff),
    ("fairness_warnings", toJson fairnessWarnings),
    ("process", pjson), ("entry", ejson), ("build", build.getObjValD "versions")]).pretty ++ "\n")
  -- Panel A: rung geometric means of peer / base.
  -- Primary certified-RC headline row is `ixcc-rc-opt` (never unstratified `--rc auto`).
  -- Includes both -O2 and -O3 for Clang and GCC.
  -- K1 comes STRICTLY from the entry profile (never falling back to startup-biased process K1).
  let paperRows := [base, "ixcc-rc", "compcert", "cakeml", "koka", "lean-clang", "ocaml", "oxcaml",
    "rustc", "gcc-O2", "gcc-O3", "clang-O2", "clang-O3"] |>.eraseDups
  let mut tex := s!"% generated by bench-peers report: rung geometric means of row / {base} (> 1: {base} faster)\n"
  tex := tex ++ "% Primary certified-RC headline row: ixcc-rc-opt; includes -O2 and -O3 for Clang/GCC.\n"
  tex := tex ++ "% K1 strictly from entry profile; sum-loop excluded from Clang/GCC/rustc geomeans.\n"
  tex := tex ++ s!"% Fairness flags: rc_twins={rcTwinsEnabled}, fair_big_div={fairBigDivEnabled}\n"
  for w in fairnessWarnings do
    tex := tex ++ s!"% WARNING: {w}\n"
  tex := tex ++ "% Columns: " ++ ", ".intercalate paperRows ++ "\n"
  for rung in rungs do
    let table := if rung == "K1" then etable else ptable
    let cells := paperRows.map fun row =>
      if row == base then "1.00$\\times$"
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
   freeze    OUT [--ix PATH] [--closures DIR] [--fixtures a,b] [--suite core|extended|all|annotated]\n\
   build     OUT [--rows r,s] [--fixtures a,b] [--suite core|extended|all|annotated] [--closures DIR]\n\
   \x20          [--ixcc PATH] [--bignat-lib FILE] [--oxcaml DIR]\n\
   \x20          [--rc-twins | --no-rc-twins] [--fair-big-div | --no-fair-big-div]\n\
   \x20          [--embed-cert | --no-embed-cert] [--cert-mode 01|02] [--stack BYTES] [--region BYTES]\n\
   \x20          [--ixcc-flags F,G,…]   (extra ixcc compile flags, comma-separated; --isa,v3 executables need --no-embed-cert)\n\
   check     OUT [--bench] [--check-cpu N] [--bench-limit S] [--ixcc PATH] [--rows ..] [--fixtures ..] [--suite ..]\n\
   calibrate OUT [--cpu N] [--target-ms T] [--rows ..] [--fixtures ..] [--suite ..]\n\
   measure   OUT [--profile process|entry] [--cpu N] [--blocks B] [--timeout S]\n\
   \x20          [--gate MAXBUSY [--gate-wait S] [--gate-attempts A]] [--rows ..] [--fixtures ..] [--suite ..]\n\
   report    OUT [--base ROW] [--suite core|extended|all|annotated]\n\
   \n\
   Rows: " ++ ", ".intercalate (rowDefs.map (·.name)) ++ "\n\
   Default rows: " ++ ",".intercalate defaultRows ++ "\n\
   Default base: ixcc-rc-opt (fairness flags --rc-twins and --fair-big-div default ON)"

def boolFlags : List String :=
  ["bench", "rc-twins", "no-rc-twins", "fair-big-div", "no-fair-big-div", "embed-cert", "no-embed-cert"]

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
    let known := ["fixtures", "rows", "suite", "base", "closures", "ixcc", "ix", "bignat-lib", "oxcaml",
      "rc-twins", "no-rc-twins", "fair-big-div", "no-fair-big-div", "embed-cert", "no-embed-cert", "cert-mode", "ixcc-flags",
      "stack", "region", "cpu", "check-cpu", "blocks", "timeout", "bench",
      "gate", "gate-wait", "gate-attempts", "target-ms", "bench-limit", "profile"]
    for (n, _) in opts do
      unless known.contains n do throw (IO.userError s!"unknown option --{n}\n{usage}")
    let suite := (get "suite").getD "all"
    let manifest ← loadManifest suite
    let gateM : IO (Option Gate) := do
      if (get "gate").isNone then return none
      return some { maxBusy := ← nat "gate" 1, maxWaitS := ← nat "gate-wait" 1800,
                    attempts := ← nat "gate-attempts" 5 }
    let gate ← gateM
    let rows := (get "rows").map (·.splitOn ",") |>.getD defaultRows
    for r in rows do
      if (rowDef? r).isNone then throw (IO.userError s!"unknown row {r}\n{usage}")
    let baseRow := (get "base").getD "ixcc-rc-opt"
    if (rowDef? baseRow).isNone then throw (IO.userError s!"unknown --base row {baseRow}\n{usage}")
    let certMode := (get "cert-mode").getD "01"
    unless certMode == "01" || certMode == "02" do
      throw (IO.userError s!"unknown --cert-mode '{certMode}' (expected 01|02)")
    let embedCert := if (get "no-embed-cert").isSome then false else true
    let rcTwins := if (get "no-rc-twins").isSome then false else true
    let fairBigDiv := if (get "no-fair-big-div").isSome then false else true
    let o : POpts := {
      fixtures := (get "fixtures").map (·.splitOn ","), rows, suite, baseRow
      closures := (get "closures").map FilePath.mk
      ixcc := (get "ixcc").getD "../../.lake/build/bin/ixcc"
      ix := (get "ix").getD "../../../.lake/build/bin/ix"
      bignatLib := get "bignat-lib", oxcaml := (get "oxcaml").map FilePath.mk
      rcTwins, fairBigDiv
      embedCert, certMode
      ixccFlags := ((get "ixcc-flags").map fun v => (v.splitOn ",").filter (· != "")).getD []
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
    | "report" => cmdReport manifest out o
    | _ => throw (IO.userError usage)
    return 0
  catch e =>
    IO.eprintln s!"bench-peers: {e}"
    return 1

end Peers

def main (args : List String) : IO UInt32 := Peers.main args
