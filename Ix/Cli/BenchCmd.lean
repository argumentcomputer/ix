module
public import Cli
public import Lean.Data.Json
public import Ix.BenchConstants
public import Ix.Benchmark.Results
public import Ix.Cli.ConstsFile
public import Ix.Shard.Manifest
public import Ix.TracingTexray
public import Ix.Store
public import Ix.Cli.Compression
public import Ix.Cli.Options

/-!
  `ix bench run`: the benchmark orchestrator — one command that
  reproduces a CI benchmark run locally, byte-for-byte on the same tools.

  A run executes one cell: (backend, env). Its rows are constant rows (the
  env's shared constants, keyed by name) and the env row (the whole env,
  keyed by the env name); `--constants` and `--no-env-row` select them.
  The orchestrator:

  1. selects the env's constant rows from the shared set
     (`Ix.BenchConstants`), for a backend with constant rows;
  2. resolves the env's `.ixe` (an explicit `--ixe` path, else `ix
     compile` — except for the `compile` backend, where the compile IS
     the benchmark);
  3. spawns the run's measured tool — `ix check` (ixvm), `ix check-lean`
     (deprecated alias for `ixck check`, ixvm-ooc), `ix compile` (compile), `ix decompile` (decompile). The
     tools set no memory limit; CI runs `ix bench run` in a capped cgroup,
     where the kernel OOM-kills the largest process, the tool. The ixvm
     constant rows spawn one process per constant, so a kill costs exactly
     that constant (its row is marked `status: oom`);
  4. gates the run on the row contract (`Ix.Benchmark.Results`): exit 3
     when any row is `rejected`, exit 1 when a selected row is missing,
     exit 8 for unsupported inputs without rejects, else 0.

  The compile-side tools self-report through the `--json` results-rows
  contract. `ix check` has no rows of its own, so the orchestrator writes
  the ixvm rows from the spawn's wall time, the texray tree sampler's peak,
  and the `aiur/execute` spans `ix check` writes to `IX_TEXRAY_JSON`.
  Registry data (envs, backends, testbeds) lives in this module
  (`envSpecs`/`backendSpecs`) — one language, one owner.

-/

public section

open System (FilePath)
open Ix.Benchmark.Results
open Ix.BenchConstants

namespace Ix.Cli.BenchCmd

/-- The env's slice of the shared `benchConstants` set: the constant rows
    a backend with constant rows runs over that env. -/
def selectNames (env : String) : Array BenchConstant :=
  benchConstants.filter (·.env == env)

/-! ## The registry — single source of truth for the benchmark pipeline

`Ix.BenchConstants` holds the shared constant set; everything else lives
here, in one language with one owner. The workflows never read it directly:
`ix bench ci matrix` serves the job matrices and `ix bench ci parse` the
`!benchmark` runs, both post-build. -/

/-- One benchmark env. `name` (e.g. `InitStd`) is the single identifier
    everywhere: the `!benchmark` token (matched case-insensitively), the
    `ix bench run --env` value, the `<name>.ixe` filename, the cache-key
    suffix, and the env-keyed bencher benchmark name. -/
structure EnvSpec where
  name : String
  /-- The Lean source `ix compile` builds the env from. -/
  module : String

def envSpecs : List EnvSpec := [
  { name := "Init",    module := "Benchmarks/Compile/CompileInit.lean" },
  { name := "Mathlib", module := "Benchmarks/Compile/CompileMathlib.lean" }
]

def findEnv (token : String) : Option EnvSpec :=
  envSpecs.find? fun e => e.name.toLower == token.toLower

/-- EC2 instance types with separate benchmark histories. -/
def benchmarkMachines : List String := ["r8i.8xlarge"]

def benchmarkMachine : IO String := do
  let machine := (← IO.getEnv "IX_BENCH_MACHINE").getD "r8i.8xlarge"
  unless benchmarkMachines.contains machine do
    throw <| IO.userError s!"unsupported IX_BENCH_MACHINE: {machine}"
  return machine

/-- Hardware and code generation both determine whether timings are comparable. -/
def testbedSuffix (machine : String) : String :=
  s!"-runs-on-{machine.replace "." "-"}-native"

/-- A testbed minus its hardware suffix — the workload key the dashboard
    plot titles and ordering are written against. -/
def workloadOf (testbed : String) : String :=
  match (benchmarkMachines.map testbedSuffix).find? (testbed.endsWith ·) with
  | some suffix => (testbed.dropEnd suffix.length).toString
  | none => testbed

def testbedOnMachine (testbed machine : String) : String :=
  workloadOf testbed ++ testbedSuffix machine

/-- One benchmark backend. A backend's rows are of two kinds: constant
    rows, one per shared constant (`Ix.BenchConstants`) run in its env and
    keyed by the constant's name, and env rows, one per registry env and
    keyed by the env's name. Both kinds upload to the backend's one
    testbed, so they draw as lines of the same plot per measure. -/
structure BackendSpec where
  name : String
  /-- `some reason` ⇒ `parse` skips the backend with the note in the
      config summary. -/
  disabled : Option String := none
  /-- The bencher testbed stem; hardware suffixes identify the measured
      host. -/
  testbed : String
  /-- The measures of the constant rows, in column order; empty for a
      backend without constant rows. Column convention: the headline
      wall-clock time, throughput, peak-rss, then detail (secondary times,
      sizes, deterministic counters). The compare table shows each as a
      column, in this order. -/
  constantMetrics : List String := []
  /-- The measures of the env rows, in the same convention. -/
  envMetrics : List String
  /-- Proving stages a constant row can add, each with its stage-qualified
      measures (`prove-time`, …): uploaded as their own bencher measures,
      plotted one graph per measure, and tabled one table per stage. -/
  stages : List (String × List String) := []
  /-- Stages available through the explicit whole-environment proving mode. -/
  envStages : List (String × List String) := []
  /-- Whether this backend fans out over `envSpecs` (false for standalone
      compiler/verifier benchmarks such as `ixcc`, `ixcc-aiur`, `verify`). -/
  envScoped : Bool := true
  /-- Named benchmark rows for standalone (`envScoped := false`) backends. -/
  fixtures : List String := []

def backendSpecs : List BackendSpec := [
  -- ixvm: execution of the certified IxVM claim verifier, no proving. A
  -- constant row is one `bench-ixvm` process: the env and programs load
  -- once, outside every timed window; `execute-time` is the `aiur/execute`
  -- span (bind + run) and `peak-rss` the process's peak over it. The env
  -- row shards the env with `ix shard`'s default budget (setup, outside the
  -- measured window), then one `ix check --ixes` executes every shard's
  -- claim across all cores; its `execute-time` is that execution's wall
  -- clock and `shards` counts the partition. `throughput` is the constants
  -- checked (a constant row's closure, the env's owned constants) over
  -- `execute-time`, and `prove-throughput` the same constants over
  -- `prove-time`. `fft-cost` is the Lean FFT-work
  -- model over the execution's circuit measurements, summed over the env's
  -- shards for the env row: deterministic, unlike the times. In prove mode the same
  -- `bench-ixvm` process also proves the constant on the aggregate
  -- controller and verifies the root; `prove-trace-shards` counts the trace
  -- shards of its claim proofs. Constant rows have no compress mode: KZG
  -- compression needs a stage manifest. Env rows default to execution; --env-mode
  -- explicitly enables whole-environment proving and Endpoint 1 STARK compression.
  { name := "ixvm", testbed := "ixvm",
    constantMetrics := ["execute-time", "throughput", "peak-rss", "fft-cost"],
    envMetrics := ["execute-time", "throughput", "peak-rss", "shards", "fft-cost"],
    stages := [
      ("prove", ["prove-time", "prove-throughput", "prove-peak-rss", "prove-proof-size",
                 "verify-time", "prove-trace-shards"]),
      ("compress", ["compress-time", "compress-peak-rss", "compress-proof-size",
                    "compress-verify-time"])],
    envStages := [
      ("prove", ["prove-time", "prove-throughput", "prove-peak-rss", "prove-proof-size", "verify-time"]),
      ("compress", ["compress-time", "compress-peak-rss", "compress-proof-size", "compress-verify-time"]),
      ("e2e", ["e2e-time", "e2e-peak-rss"])] },
  -- ixck: the standalone zero-prover certified IxCK kernel (`ixck check --anon`).
  -- Constant rows check each constant's full closure in one process per env;
  -- the env row checks the whole env.
  { name := "ixck", testbed := "ixck",
    constantMetrics := ["check-time"],
    envMetrics := ["check-time", "input-time", "prepare-time", "run-time", "throughput", "peak-rss"] },
  -- A distinct baseline keeps the cost of certification out of comparisons
  -- against historical Rust compiler timings.
  { name := "compile", testbed := "ix-compile-certified",
    envMetrics := ["compile-time", "throughput", "peak-rss", "file-size", "constants"] },
  -- The inverse of compile: decompiles the env's `.ixe` back to Lean
  -- constants (roundtrip-verified). A `.ixe` consumer: it reuses the
  -- compile run's fresh `.ixe` rather than producing one.
  { name := "decompile", testbed := "ix-decompile-lean",
    envMetrics := ["decompile-time", "throughput", "peak-rss", "file-size", "constants"] },
  -- Certified Lean-to-Formal-Aiur compiler (`ixcc-aiur`) lowering IxVM-C.
  { name := "ixcc-aiur", testbed := "ixcc-aiur",
    constantMetrics := ["compile-time", "peak-rss", "file-size"],
    envMetrics := [],
    envScoped := false,
    fixtures := ["ixvm-c"] },
  -- Certified Lean-to-x86-64 ELF compiler (`ixcc`), measuring grounded compile,
  -- `verify-exe`, and pinned single-core ELF execution across 5 orthogonal fixtures.
  { name := "ixcc", testbed := "ixcc",
    constantMetrics := ["compile-time", "verify-exe-time", "run-time",
                        "compile-peak-rss", "run-peak-rss", "elf-size"],
    envMetrics := [],
    envScoped := false,
    fixtures := ["fib", "rbmap", "array-qsort", "blake3", "ixmp-mul"] },
  -- Minimal 1-shard end-to-end CPU pipeline over `Nat.add_comm` (`Init.ixe`):
  -- prove (`ixvm-c` + `aggregation-c`) → 1-hop Endpoint 1 STARK compression
  -- (`ix compress --mode stark --hops 1`) → pure-Lean & Rust verification of
  -- both the aggregate root and the compressed proof.
  { name := "e2e", testbed := "ix-e2e",
    constantMetrics := [
      "e2e-time", "prove-time", "compress-time",
      "verify-time", "rust-verify-time",
      "aggr-verify-time", "aggr-rust-verify-time",
      "e2e-peak-rss", "prove-peak-rss", "compress-peak-rss",
      "prove-proof-size", "compress-proof-size"
    ],
    envMetrics := [],
    envScoped := false,
    fixtures := ["nat-add-comm"] }
]

def findBackend (name : String) : Option BackendSpec :=
  let canon := match name with
    | "ixvm-ooc" => "ixck"
    | "verify" => "e2e"
    | other => other
  backendSpecs.find? (·.name == canon)

/-- Whether the backend has constant/fixture rows. -/
def BackendSpec.hasConstants (b : BackendSpec) : Bool :=
  !b.constantMetrics.isEmpty

/-- Every measure the backend tracks: its constant and env columns. -/
def BackendSpec.metrics (b : BackendSpec) : List String :=
  (b.constantMetrics ++ b.envMetrics).eraseDups

/-- Every measure the backend uploads: its columns and its stages'
    measures. -/
def BackendSpec.trackedMetrics (b : BackendSpec) : List String :=
  (b.metrics ++ ((b.stages ++ b.envStages).map (·.2)).flatten).eraseDups

/-- The benchmark row names this backend uploads for a measure — the
    bencher slugs the dashboard plots key on: the shared constants (or
    standalone fixtures) for a constant-row measure, the envs for an env-row
    measure, both lines on one plot when both kinds carry it. -/
def BackendSpec.benchmarkNames (b : BackendSpec) (measure : String) : Array String :=
  if !b.envScoped then
    if b.constantMetrics.contains measure || b.stages.any (·.2.contains measure)
      then b.fixtures.toArray else #[]
  else
    (if b.constantMetrics.contains measure || b.stages.any (·.2.contains measure)
      then benchConstants.map (·.name) else #[])
    ++ (if b.envMetrics.contains measure || b.envStages.any (·.2.contains measure)
      then (envSpecs.map (·.name)).toArray else #[])

/-- Resolve a tool binary: prefer the in-tree build under `repo` (so a base
    checkout measures the base's code), else PATH. -/
def resolveBin (repo : String) (name : String) : IO String := do
  let inTree := s!"{repo}/.lake/build/bin/{name}"
  if ← FilePath.pathExists inTree then
    return inTree
  return name

/-- `ixck check` / `ix check-lean`'s exit for a verdict that holds only under the user
    axioms it lists (`Ix.Cli.CheckLeanCmd.exitConditional`). -/
def checkLeanConditional : UInt32 := 5

/-- Spawn `cmd args` (inheriting stdio) and wait for its exit code. The
    tools set no memory limit of their own: CI runs `ix bench run` in a
    capped cgroup, where an OOM kill lands on the largest process, the
    tool, and this run records it. -/
def runTool (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO UInt32 := do
  IO.eprintln s!"[bench] run: {cmd} {" ".intercalate args.toList}"
  let child ← IO.Process.spawn { cmd, args, env }
  child.wait

/-- `runTool` for a tool that writes no rows itself: also returns the
    spawn's wall-clock seconds and the texray tree sampler's peak RSS over
    it, which includes this process's own small resident set. -/
def runMeasured (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO (UInt32 × Float × Nat) := do
  TracingTexray.startSampler
  TracingTexray.resetPeakTreeRss
  let start ← IO.monoNanosNow
  let exit ← runTool cmd args env
  let seconds := ((← IO.monoNanosNow) - start).toFloat / 1e9
  return (exit, seconds, ← TracingTexray.peakTreeRssBytes)

/-- Merge a kill `status` (`oom` or `crash`) into a row, preserving any
    metrics written before the kill. The compare surface renders the
    status only for the metrics that are absent. -/
def markKilled (out : String) (name : String) (status : String) : IO Unit := do
  let rows ← readRows out
  let row := (rows.getObjVal? name).toOption.getD (Lean.Json.mkObj [])
  writeEntry out name (row.setObjVal! "status" (Lean.Json.str status))

/-- Status for a 128+signal death: explicit kills (137 KILL, as from a
    cgroup OOM kill; 143 TERM) and allocator aborts (134, e.g. Rust's OOM
    abort) are capacity kills, `oom`. Everything else (139 SIGSEGV, 135
    SIGBUS, …) is a fault in the tool, recorded as `crash`. -/
def killStatus (exit : UInt32) : String :=
  if exit == 137 || exit == 143 || exit == 134 then "oom" else "crash"

/-- Whether `exit` is a signal death. 255 never is (the kills above exit
    134/137/143): it is a failed exec or a tool exiting with -1. -/
def isKill (exit : UInt32) : Bool := exit ≥ 128 && exit != 255

/-- Sum a texray spans JSONL file (`{"span": s, "seconds": n}` per line)
    by span name. Missing or unparseable content contributes nothing. -/
def readSpans (path : String) : IO (Array (String × Float)) := do
  if !(← FilePath.pathExists path) then return #[]
  let mut acc : Array (String × Float) := #[]
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if let .ok j := Lean.Json.parse line then
      let span := (j.getObjVal? "span").toOption.bind (·.getStr?.toOption)
      let secs := match (j.getObjVal? "seconds").toOption with
        | some (.num n) => some n.toFloat
        | _ => none
      if let (some s, some v) := (span, secs) then
        match acc.findIdx? (·.1 == s) with
        | some i => acc := acc.set! i (s, acc[i]!.2 + v)
        | none => acc := acc.push (s, v)
  return acc

/-- Resolve the env's `.ixe`: an explicit `--ixe` path is used as-is (and
    must exist — no silent recompile of a mistyped path); otherwise the
    env is compiled fresh to `<repo>/<env>.ixe` with the default compiler. -/
def ensureIxe (repo : String) (info : EnvSpec) (explicit : Option String) :
    IO String := do
  if let some path := explicit then
    if ← FilePath.pathExists path then
      return path
    throw <| IO.userError s!"--ixe {path} not found"
  let ixe := s!"{repo}/{info.name}.ixe"
  let ix ← resolveBin repo "ix"
  let exit ← runTool ix
    #["compile", s!"{repo}/{info.module}", "--out", ixe]
  if exit != 0 then
    throw <| IO.userError s!"ix compile {info.module} failed (exit {exit})"
  return ixe

/-- Final run gate from the rows themselves: exit 1 when any EXPECTED name
    lacks a row (an aborted loop, a killed batch, or a dropped whole-env
    check must never look green — every selected name owes exactly one
    row), exit 3 when any row is `rejected` (a failing exit, with the rows
    on disk saying why), exit 8 for unsupported inputs without rejects, else 0. -/
def gate (out : String) (expected : Array String) : IO UInt32 := do
  let rows ← readRows out
  match rows with
  | .obj kvs =>
    let entries := kvs.toArray
    let missing := expected.filter fun n =>
      !(entries.any fun ⟨name, _⟩ => name == n)
    for n in missing do
      IO.eprintln s!"[bench] error: no row for '{n}'"
    let rejected := entries.filter fun ⟨_, row⟩ =>
      (row.getObjVal? "status").toOption == some (Lean.Json.str "rejected")
    for ⟨name, _⟩ in rejected do
      IO.eprintln s!"[bench] ❌ '{name}' FAILED TO TYPECHECK — kernel rejected it"
    let unsupported := entries.filter fun ⟨_, row⟩ =>
      (row.getObjVal? "status").toOption == some (Lean.Json.str "unsupported")
    for ⟨name, _⟩ in unsupported do
      IO.eprintln s!"[bench] '{name}' is unsupported by this checker"
    IO.eprintln s!"[bench] {entries.size} row(s), {missing.size} missing, {rejected.size} rejected, {unsupported.size} unsupported"
    if !missing.isEmpty then return 1
    if !rejected.isEmpty then return exitRejected
    return if unsupported.isEmpty then 0 else 8
  | _ =>
    IO.eprintln "[bench] error: results file is not an object"
    return 1

/-- The benchmark output root shared with the `Ix.Benchmark` framework:
    `BENCH_OUTPUT_DIR`, defaulting to `.lake/benches` (see
    `Ix.Benchmark.Common.Config.outputDir`). -/
def benchOutputDir : IO String :=
  return (← IO.getEnv "BENCH_OUTPUT_DIR").getD ".lake/benches"

/-- Save the run as the local baseline (`<benchOutputDir>/<params>.json`),
    rotating the previous baseline to `.prev.json` — `ix bench compare`
    defaults to the pair, so a bare local rerun compares against the last
    run automatically. -/
def saveBaseline (out : String) (params : String) : IO Unit := do
  let dir ← benchOutputDir
  IO.FS.createDirAll dir
  let base := s!"{dir}/{params}.json"
  if ← FilePath.pathExists base then
    IO.FS.writeFile s!"{dir}/{params}.prev.json" (← IO.FS.readFile base)
  IO.FS.writeFile base (← IO.FS.readFile out)

/-- Forward IxVM backend selection flags (`--ixvm-backend`, `--ixvm-compiled*`,
`--allow-uncertified-ixvm`, `--dev-keys`) from `ix dev bench run` to child `ix` / `bench-ixvm`
invocations, failing closed if `--ixvm-backend ixvm-a` is combined with compiled-IxVM flags. -/
def ixvmBackendArgs (p : Cli.Parsed) : Except String (Array String) := do
  let backend ← match (p.flag? "ixvm-backend").map (·.as! String) with
    | none | some "ixvm-c" => pure Ix.Cli.Options.IxvmBackend.ixvmC
    | some "ixvm-a" => pure Ix.Cli.Options.IxvmBackend.ixvmA
    | some other => throw s!"unknown --ixvm-backend `{other}` (expected `ixvm-c` or `ixvm-a`)"
  if backend == .ixvmA then
    for flag in #["ixvm-compiled", "ixvm-compiled-pin", "ixvm-compiled-pin-digest",
        "ixvm-compiled-digest", "ixvm-compiled-vk-digest", "ixvm-compiled-entry",
        "allow-uncertified-ixvm"] do
      if p.hasFlag flag then
        throw s!"--ixvm-backend ixvm-a cannot be combined with --{flag}"
  let mut out : Array String := #[]
  if backend == .ixvmA then out := out ++ #["--backend", "ixvm-a"]
  for flag in #["ixvm-compiled", "ixvm-compiled-pin", "ixvm-compiled-pin-digest",
      "ixvm-compiled-digest", "ixvm-compiled-vk-digest"] do
    if let some v := (p.flag? flag).map (·.as! String) then
      out := out ++ #[s!"--{flag}", v]
  if let some n := (p.flag? "ixvm-compiled-entry").map (·.as! Nat) then
    out := out ++ #["--ixvm-compiled-entry", toString n]
  if p.hasFlag "allow-uncertified-ixvm" then out := out.push "--allow-uncertified-ixvm"
  if p.hasFlag "dev-keys" then out := out.push "--dev-keys"
  return out

private def hasIxvmA (ixvmArgs : Array String) : Bool :=
  ixvmArgs.contains "ixvm-a"

/-- The `ixvm` env row: seed the partition for the runner's default host
    budget (`MemTotal` less 20%) from the env's static block-shape score (setup, outside the measured window),
    then one `ix check vm` executes every shard's claim, one job per core.
    `execute-time` is the wall clock of that concurrent execution, which
    `ix check vm --batch-time` records after the env load with the constants
    the shards own; `throughput` is those constants over that time. -/
def runIxvmEnv (ix ixe out env : String) (ixvmArgs : Array String := #[]) : IO Unit := do
  let manifest := s!"{env}-exec.ixes"
  let shardBackendArgs := if hasIxvmA ixvmArgs then #["--backend", "ixvm-a"] else #[]
  let exit ← runTool ix (#["shard", "split", ixe, "--out", manifest] ++ shardBackendArgs)
  if exit != 0 then
    IO.eprintln s!"[bench] ix shard split failed (exit {exit})"
    return
  let shards := match Ix.Shard.parseIxesManifest (← IO.FS.readBinFile manifest) with
    | .ok view => view.shards.size
    | .error _ => 0
  let batchTime := out ++ ".batch-time"
  if ← FilePath.pathExists batchTime then IO.FS.removeFile batchTime
  let (exit, _, peak) ← runMeasured ix <|
    #["check", "vm", "--ixe", ixe, "--ixes", manifest, "--jobs", "0", "--batch-time", batchTime] ++ ixvmArgs
  let execute ← do
    if !(← FilePath.pathExists batchTime) then pure none else
    let text ← IO.FS.readFile batchTime
    IO.FS.removeFile batchTime
    pure <| (Lean.Json.parse text).toOption.bind fun j => do
      let seconds ← (j.getObjValAs? Float "seconds").toOption
      let constants ← (j.getObjValAs? Nat "constants").toOption
      let fftCost := (j.getObjValAs? Nat "fft-cost").toOption
      return (seconds, constants, fftCost)
  if isKill exit then
    markKilled out env (killStatus exit)
  else if exit == 0 || execute.isSome then
    let row := Lean.Json.mkObj [("peak-rss", Lean.toJson peak), ("shards", Lean.toJson shards)]
    let row := match execute with
      | some (t, constants, fftCost?) =>
        let r := row.setObjVal! "execute-time" (jsonRound 6 t)
          |>.setObjVal! "throughput" (jsonRound 2 (constants.toFloat / t))
        match fftCost? with
        | some c => r.setObjVal! "fft-cost" (Lean.toJson c)
        | none => r
      | none => row
    writeEntry out env <|
      if exit == 0 then row else row.setObjVal! "status" (.str "rejected")
    if exit != 0 then
      IO.eprintln s!"[bench] whole-env ixvm check rejected (exit {exit})"
  else
    IO.eprintln s!"[bench] whole-env ixvm check failed before execution (exit {exit})"

/-- `runMeasured` that also captures the tool's stdout, echoed to stderr
    for the log: the proving commands print the addresses of the proofs
    they persist there. -/
def runCaptured (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) :
    IO (UInt32 × Float × Nat × String) := do
  TracingTexray.startSampler
  TracingTexray.resetPeakTreeRss
  let start ← IO.monoNanosNow
  IO.eprintln s!"[bench] run: {cmd} {" ".intercalate args.toList}"
  let child ← IO.Process.spawn { cmd, args, env, stdout := .piped }
  let stdout ← child.stdout.readToEnd
  let exit ← child.wait
  let seconds := ((← IO.monoNanosNow) - start).toFloat / 1e9
  IO.eprint stdout
  return (exit, seconds, ← TracingTexray.peakTreeRssBytes, stdout)

/-- The last 64-hex-digit token of `text`: the proof address a proving
    command printed last. -/
def lastAddress (text : String) : Option String :=
  let isHex := fun (c : Char) => c.isDigit || ('a' ≤ c && c ≤ 'f')
  let tokens := ((text.replace "\t" " ").splitOn "\n").flatMap (·.splitOn " ")
  (tokens.filter fun t => t.length == 64 && t.all isHex).getLast?

/-- The byte size of the persisted proof at `hex`, when it is in the store. -/
def proofSize (hex : String) : IO (Option Nat) := do
  let some addr := Address.fromString hex | return none
  let path ← StoreIO.toIO (Store.storePath addr)
  if !(← path.pathExists) then return none
  return some (← path.metadata).byteSize.toNat

/-- Merge `fields` into `name`'s row. -/
def addFields (out name : String) (fields : List (String × Lean.Json)) : IO Unit := do
  let rows ← readRows out
  let row := (rows.getObjVal? name).toOption.getD (Lean.Json.mkObj [])
  writeEntry out name (fields.foldl (fun r (k, v) => r.setObjVal! k v) row)

/-- Each mode includes the preceding stages: execution, proving, then KZG
compression (whole-environment rows only, through `--aiur-gl` / `--aiur-chain`). -/
inductive IxvmMode where
  | execute
  | prove
  | compress
  deriving BEq, Repr, Inhabited

def IxvmMode.parse? : String → Option IxvmMode
  | "execute" => some .execute
  | "prove" => some .prove
  | "compress" => some .compress
  | _ => none

def IxvmMode.name : IxvmMode → String
  | .execute => "execute"
  | .prove => "prove"
  | .compress => "compress"

structure EnvProofOptions where
  mode : IxvmMode := .execute
  /-- `aiur-gl` or `aiur-bn` with `--env-mode compress`. -/
  compression : String := ""
  development : Bool := false
  manifest : Option String := none
  root : Option String := none
  device : Option Nat := none
  maxRam : Option Nat := none
  aiurArgs : Array String := #[]
  ixvmArgs : Array String := #[]

def EnvProofOptions.hostArgs (opts : EnvProofOptions) : Array String :=
  (opts.device.map (fun n => #["--gpu-device", toString n])).getD #[] ++
  (opts.maxRam.map (fun n => #["--max-ram", toString n])).getD #[]

def EnvProofOptions.isStark (opts : EnvProofOptions) : Bool :=
  opts.compression == "stark" || opts.compression == "stark-zk"

def EnvProofOptions.compressArgs (opts : EnvProofOptions) : Array String :=
  if opts.compression == "stark" then
    #["--mode", "stark"]
  else if opts.compression == "stark-zk" then
    #["--mode", "stark-zk"]
  else
    (if opts.development then #["--dev-srs"] else #[]) ++ opts.aiurArgs

def envProofOptions (p : Cli.Parsed) (backend : String) (envRow : Bool) : Except String EnvProofOptions := do
  let name := ((p.flag? "env-mode").map (·.as! String)).getD "execute"
  let some mode := IxvmMode.parse? name
    | throw s!"unknown env mode `{name}` (expected execute, prove, or compress)"
  let extra := #["env-compression", "env-dev-srs", "env-root", "ixes", "gpu-device", "max-ram"]
  if mode == .execute && extra.any p.hasFlag then
    throw "whole-environment proof options require --env-mode prove or compress"
  if mode != .execute && (backend != "ixvm" || !envRow) then
    throw "--env-mode prove/compress requires the ixvm backend and its env row"
  if mode != .compress && (p.hasFlag "env-compression" || p.hasFlag "env-dev-srs") then
    throw "--env-compression and --env-dev-srs require --env-mode compress"
  let root := (p.flag? "env-root").map (·.as! String)
  if let some address := root then
    unless mode == .compress && p.hasFlag "ixe" && p.hasFlag "ixes" do
      throw "--env-root requires --env-mode compress, --ixe and the exact refined --ixes manifest"
    unless (Address.fromString address).isSome do
      throw "--env-root requires a stored aggregate proof address"
  let compression := ((p.flag? "env-compression").map (·.as! String)).getD "stark"
  let validModes := #["stark", "stark-zk", "aiur-gl", "aiur-bn"]
  if mode == .compress && !validModes.contains compression then
    if compression == "kzg" || compression == "plonk" then
      throw s!"--env-compression {compression}: {Compression.stagesRequired}; use stark, stark-zk, or legacy aiur-gl / aiur-bn"
    throw "--env-compression must be stark, stark-zk, aiur-gl, or aiur-bn"
  if mode == .compress && (compression == "stark" || compression == "stark-zk") && p.hasFlag "env-dev-srs" then
    throw "--env-dev-srs is only for legacy KZG modes (stark and stark-zk have no trusted setup)"
  let aiurFlags := #["aiur-gl", "aiur-gl-digest", "aiur-kzg-key", "aiur-kzg-key-digest"]
  let aiurLimits := #["aiur-max-log-height", "aiur-quotient-degree"]
  if (aiurFlags ++ aiurLimits).any p.hasFlag && (mode != .compress || compression != "aiur-gl") then
    throw "Aiur compression options require --env-mode compress --env-compression aiur-gl"
  if (p.hasFlag "aiur-chain" || p.hasFlag "aiur-chain-digest") && (mode != .compress || compression != "aiur-bn") then
    throw "--aiur-chain requires --env-mode compress --env-compression aiur-bn"
  let mut aiurArgs := #[]
  if compression == "aiur-gl" then
    for flag in aiurFlags do
      let some value := p.flag? flag | throw s!"--env-compression aiur-gl requires --{flag}"
      aiurArgs := aiurArgs ++ #["--" ++ flag, value.as! String]
    for flag in aiurLimits do
      if let some value := p.flag? flag then
        aiurArgs := aiurArgs ++ #["--" ++ flag, toString (value.as! Nat)]
  if compression == "aiur-bn" then
    let some manifest := p.flag? "aiur-chain"
      | throw "--env-compression aiur-bn requires --aiur-chain"
    let some pin := p.flag? "aiur-chain-digest"
      | throw "--env-compression aiur-bn requires --aiur-chain-digest"
    aiurArgs := #["--aiur-chain", manifest.as! String, "--aiur-chain-digest", pin.as! String]
  let ixvmArgs ← ixvmBackendArgs p
  return {
    mode := mode
    compression := compression
    development := p.hasFlag "env-dev-srs"
    manifest := (p.flag? "ixes").map (·.as! String)
    root
    device := (p.flag? "gpu-device").map (·.as! Nat)
    maxRam := (p.flag? "max-ram").map (·.as! Nat)
    aiurArgs
    ixvmArgs }

/-- Prove the entire environment with fresh witnesses, verify the root against
its refined manifest, and optionally compress and verify that same claim.
Compilation and initial partitioning are setup; `e2e-time` spans proving through
the final verification, including artifact loading.
An explicit root runs only the manifest-bound verification and compression;
its diagnostic row excludes proving and end-to-end metrics. -/
def runIxvmEnvProof (ix ixe out env : String) (opts : EnvProofOptions) : IO Bool := do
  let dir := out ++ ".env"
  IO.FS.createDirAll dir
  let initial := opts.manifest.getD (dir ++ "/input.ixes")
  let refined := if opts.root.isSome then initial else dir ++ "/proven.ixes"
  let report := dir ++ "/prove.json"
  let failed := fun (stage : String) (exit : UInt32) => do
    markKilled out env (if isKill exit then killStatus exit else "crash")
    IO.eprintln s!"[bench] env {stage} failed (exit {exit})"
    return false
  writeRow out env "partial" [("scope", .str (if opts.root.isSome then "compression-only" else "full-environment"))]
  if opts.mode == .compress && !opts.isStark then
    let exit ← runTool ix <| #["legacy", "aiur-check"] ++ opts.aiurArgs ++
      (if opts.development then #["--dev-srs"] else #[])
    if exit != 0 then return ← failed "Aiur verifier preflight" exit
  if opts.root.isNone && opts.manifest.isNone then
    let ram := opts.maxRam.filter (· != 0) |>.getD 100
    let shardBackendArgs := if hasIxvmA opts.ixvmArgs then #["--backend", "ixvm-a"] else #[]
    let exit ← runTool ix (#["shard", "split", ixe, "--max-ram", toString ram, "--out", initial] ++ shardBackendArgs)
    if exit != 0 then return ← failed "partition" exit
  let start ← IO.monoNanosNow
  let mut root := opts.root.getD ""
  let mut nativePeak := 0
  if opts.root.isNone then
    for path in [refined, report] do
      if ← FilePath.pathExists path then IO.FS.removeFile path
    let (exit, seconds, provePeak, _) ← runCaptured ix <|
      #["prove", "env", ixe, "--ixes", initial, "--aggregate", "--fresh", "--no-cache", "--no-index",
        "--out-ixes", refined, "--report", report] ++ opts.hostArgs ++ opts.ixvmArgs
    if exit != 0 then return ← failed "prove" exit
    nativePeak := provePeak
    let result ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile report))
    root ← IO.ofExcept (result.getObjValAs? String "root")
    let constants ← IO.ofExcept (result.getObjValAs? Nat "constants")
    unless (← IO.ofExcept (result.getObjValAs? Bool "verified")) do
      return ← failed "unverified root" 1
    let manifest ← IO.ofExcept (Ix.Shard.parseIxesManifest (← IO.FS.readBinFile refined))
    addFields out env <| [("prove-time", jsonRound 6 seconds), ("prove-peak-rss", Lean.toJson provePeak),
      ("prove-throughput", jsonRound 2 (constants.toFloat / seconds)),
      ("constants", Lean.toJson constants), ("shards", Lean.toJson manifest.shards.size)] ++
      ((← proofSize root).map fun n => ("prove-proof-size", Lean.toJson n)).toList
  else
    IO.eprintln s!"[bench] compression-only diagnostic for root {root}; no proving or end-to-end measurements"
    addFields out env [("input-root", .str root)]
  let verifyArgs := #["verify", "--aggregate", "--ixe", ixe, "--ixes", refined] ++ opts.ixvmArgs
  let (exit, seconds, verifyPeak, _) ← runCaptured ix (verifyArgs.push root)
  if exit != 0 then return ← failed "verify root" exit
  addFields out env [("verify-time", jsonRound 6 seconds)]
  let mut e2ePeak := max nativePeak verifyPeak
  if opts.mode == .compress then
    let compressCmdArgs :=
      if opts.isStark then
        #["compress", root] ++ opts.compressArgs ++ opts.ixvmArgs
      else
        #["legacy", "compress", root, "--fresh", "--out", dir ++ "/compression"] ++
          opts.compressArgs ++ opts.ixvmArgs
    let (exit, seconds, peak, stdout) ← runCaptured ix compressCmdArgs
    if exit != 0 then return ← failed "compress" exit
    let some compressed := lastAddress stdout | return ← failed "missing compressed proof" 1
    addFields out env <| [("compress-time", jsonRound 6 seconds), ("compress-peak-rss", Lean.toJson peak)] ++
      ((← proofSize compressed).map fun n => ("compress-proof-size", Lean.toJson n)).toList
    e2ePeak := max e2ePeak peak
    let verifyCompressedArgs :=
      if opts.isStark then verifyArgs ++ #[compressed]
      else #["legacy", "verify", "--aggregate", "--ixe", ixe, "--ixes", refined] ++
        opts.ixvmArgs ++ opts.aiurArgs ++
        (if opts.development then #["--dev-srs"] else #[]) ++ #[compressed]
    let (exit, seconds, peak, _) ← runCaptured ix verifyCompressedArgs
    if exit != 0 then return ← failed "verify compressed" exit
    addFields out env [("compress-verify-time", jsonRound 6 seconds),
      ("compression-system", Lean.toJson opts.compression)]
    e2ePeak := max e2ePeak peak
  if opts.root.isNone then
    let seconds := ((← IO.monoNanosNow) - start).toFloat / 1e9
    addFields out env [("e2e-time", jsonRound 6 seconds), ("e2e-peak-rss", Lean.toJson e2ePeak)]
  addFields out env [("status", .str "ok")]
  return true

/-- The shards a proven constant's env is split into: aggregation needs a
    join, so one shard has no root. -/
def proveShards : Nat := 2

/-- One `ixvm` constant row, from one `bench-ixvm` process: execution and,
    beyond execute mode, proving and root verification, each stage's fields
    merged into the row as it completes. A kill marks the row `oom` or
    `crash`, keeping what was measured. Returns the process's exit. -/
def runIxvmConstant (benchIxvm ixe out name root : String) (mode : IxvmMode)
    (ixvmArgs : Array String := #[]) : IO UInt32 := do
  let exit ← runTool benchIxvm <| #["--ixe", ixe, "--const", name, "--json", out]
    ++ (if mode == .execute then #[] else #["--mode", "prove", "--root-out", root])
    ++ ixvmArgs
  if isKill exit then markKilled out name (killStatus exit)
  return exit

/-- Resolve a subpackage binary: check `<repo>/<subpkg>/.lake/build/bin/<name>`,
    then `<repo>/.lake/build/bin/<name>`, then PATH. -/
def resolveSubpkgBin (repo subpkg name : String) : IO String := do
  let sub := s!"{repo}/{subpkg}/.lake/build/bin/{name}"
  if ← FilePath.pathExists sub then return sub
  resolveBin repo name

/-- Median of a non-empty array of floats. -/
private def medianFloat (xs : Array Float) : Float :=
  let s := xs.qsort (· < ·)
  if s.isEmpty then 0.0 else s[s.size / 2]!

/-- Certified `ixcc` x86-64 ELF benchmark fixture specification. -/
structure IxccFixture where
  name : String
  src : String
  root : String := "entry"
  args : Array String
  expected : String
  needsIxccPath : Bool := false

def ixccFixtures : Array IxccFixture := #[
  { name := "fib",         src := "IxCC/benchmarks/fixtures/fib/Fib.lean",
    args := #["40"],       expected := "102334155" },
  { name := "rbmap",       src := "IxCC/benchmarks/fixtures/rbmap/Rbmap.lean",
    args := #["2000000"],  expected := "200000" },
  { name := "array-qsort", src := "IxCC/benchmarks/fixtures/array-qsort/ArrayQsort.lean",
    args := #["1000000"],  expected := "1000000959485408" },
  { name := "blake3",      src := "IxCC/benchmarks/fixtures/blake3/Blake3.lean",
    root := "entryDigest", args := #["16777216"], expected := "117463843" },
  { name := "ixmp-mul",    src := "IxCC/benchmarks/fixtures/ixmp-mul/IxmpMul.lean",
    args := #["0", "64", "64", "0", "20000"], expected := "1166570000",
    needsIxccPath := true }
]

/-- Measure `ixcc` grounded compilation (`--rc on --opt --exe`), `verify-exe`,
    and pinned single-core execution across the selected fixtures. -/
def runIxccFixtures (repo out : String) (selected : Array String) : IO Unit := do
  let ixCompile ← resolveBin repo "ix-compile"
  let ixcc ← resolveSubpkgBin repo "IxCC" "ixcc"
  let hasTaskset := (← IO.Process.output { cmd := "which", args := #["taskset"] }).exitCode == 0
  let cacheDir ← IO.getEnv "IX_AIUR_CACHE"
  IO.FS.withTempDir fun dir => do
    for fix in ixccFixtures do
      unless selected.contains fix.name do continue
      let cachedIxe := cacheDir.map (s!"{·}/{fix.name}.ixe")
      let useCached ← match cachedIxe with
        | some ci => pure (fix.needsIxccPath && (← FilePath.pathExists ci))
        | none => pure false
      let ixe := if useCached then cachedIxe.get! else (dir / s!"{fix.name}.ixe").toString
      let obj := (dir / s!"{fix.name}.o").toString
      let exe := (dir / fix.name).toString
      if !useCached then
        let extraEnv : Array (String × Option String) ←
          if fix.needsIxccPath then
            let pIxcc ← IO.Process.output { cmd := "lake", args := #["-d", s!"{repo}/IxCC", "env", "printenv", "LEAN_PATH"] }
            let pRoot ← IO.Process.output { cmd := "lake", args := #["-d", repo, "env", "printenv", "LEAN_PATH"] }
            let lp := s!"{pIxcc.stdout.trimAscii}:{pRoot.stdout.trimAscii}"
            pure #[("LEAN_PATH", some lp)]
          else
            pure #[]
        let prepExit ← runTool ixCompile
          #["--no-build", s!"{repo}/{fix.src}", "--consts", fix.root,
            "--equations", "--word-equations", "--out", ixe] extraEnv
        if prepExit != 0 then
          IO.eprintln s!"[bench] ix-compile failed on {fix.name} (exit {prepExit})"
          markKilled out fix.name "crash"
          continue
      let (cExit, cSecs, cPeak) ← runMeasured ixcc
        #["compile", ixe, "--root", fix.root, "--rc", "on", "--opt", "-o", obj, "--exe", exe]
      if cExit != 0 then
        IO.eprintln s!"[bench] ixcc compile failed on {fix.name} (exit {cExit})"
        markKilled out fix.name (if isKill cExit then killStatus cExit else "crash")
        continue
      let elfSize := (← (exe : FilePath).metadata).byteSize.toNat
      let (vExit, vSecs, _) ← runMeasured ixcc #["verify-exe", exe]
      if vExit != 0 then
        IO.eprintln s!"[bench] ixcc verify-exe failed on {fix.name} (exit {vExit})"
        markKilled out fix.name "rejected"
        continue
      let mut times : Array Float := #[]
      let mut maxRss : Nat := 0
      let mut ok := true
      for _ in [0:3] do
        let (cmd, args) := if hasTaskset
          then ("taskset", #["-c", "0", exe] ++ fix.args)
          else (exe, fix.args)
        let (rExit, rSecs, rPeak, stdout) ← runCaptured cmd args
        if rExit != 0 || stdout.trimAscii.toString != fix.expected then
          IO.eprintln s!"[bench] ixcc run failed on {fix.name} (exit {rExit}, got '{stdout.trimAscii.toString}', expected '{fix.expected}')"
          markKilled out fix.name (if isKill rExit then killStatus rExit else "rejected")
          ok := false
          break
        times := times.push rSecs
        maxRss := max maxRss rPeak
      if ok then
        writeEntry out fix.name <| Lean.Json.mkObj [
          ("compile-time", jsonRound 6 cSecs),
          ("verify-exe-time", jsonRound 6 vSecs),
          ("run-time", jsonRound 6 (medianFloat times)),
          ("compile-peak-rss", Lean.toJson cPeak),
          ("run-peak-rss", Lean.toJson maxRss),
          ("elf-size", Lean.toJson elfSize)
        ]

/-- Measure certified Lean-to-Formal-Aiur compilation (`ixcc-aiur`) of `ixvm-c`. -/
def runIxccAiur (repo out : String) (selected : Array String) : IO Unit := do
  unless selected.contains "ixvm-c" do return
  let ixCompile ← resolveBin repo "ix-compile"
  let ixccAiur ← resolveSubpkgBin repo "IxCCAiur" "ixcc-aiur"
  let pinPath := s!"{repo}/tools/ixvm-c.pin.json"
  let pinJson ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile pinPath))
  let allowlistDigest ← IO.ofExcept (pinJson.getObjValAs? String "certified_bindings_allowlist_blake3")
  let rootAddr ← IO.ofExcept (pinJson.getObjValAs? String "root_address")
  let pgoPath := s!"{repo}/tools/ixvm-c-pgo.json"
  let pgoArgs := if ← (pgoPath : FilePath).pathExists then
    #["--profile-rows", pgoPath, "--hot-row-threshold", "160000",
      "--cold-row-threshold", "20000", "--auto-group-max-members", "64"]
  else #[]
  IO.FS.withTempDir fun dir => do
    let cachedDir := (← IO.getEnv "IX_AIUR_CACHE").getD ""
    let cachedIxe := s!"{cachedDir}/pureVerify.ixe"
    let ixe ← if !cachedDir.isEmpty && (← (cachedIxe : FilePath).pathExists) then
      pure cachedIxe
    else
      let ixe := (dir / "pureVerify.ixe").toString
      let prepExit ← runTool ixCompile
        #["--no-build", s!"{repo}/IxCCAiur/IxCCAiur/IxVM/Schedule.lean",
          "--consts", "IxCCAiur.IxVM.verify", "--equations", "--word-equations",
          "--out", ixe]
      if prepExit != 0 then
        IO.eprintln s!"[bench] ix-compile failed on IxCCAiur.IxVM.verify (exit {prepExit})"
        markKilled out "ixvm-c" "crash"
        return
      pure ixe
    let ixa := (dir / "ixvm-c.ixa").toString
    let (exit, secs, peak) ← runMeasured ixccAiur <|
      #[ixe, "--preset", "ixvm", "--certified-build", "--stream-elim",
        "--certified-bindings-allowlist", s!"{repo}/tools/ixvm-c.certified-bindings.json",
        "--certified-bindings-allowlist-digest", allowlistDigest,
        "--expected-root-address", rootAddr] ++ pgoArgs ++
        #["--root", "IxCCAiur.IxVM.verify", "-o", ixa]
    if exit != 0 then
      IO.eprintln s!"[bench] ixcc-aiur failed (exit {exit})"
      markKilled out "ixvm-c" (if isKill exit then killStatus exit else "crash")
      return
    let size := (← (ixa : FilePath).metadata).byteSize.toNat
    writeEntry out "ixvm-c" <| Lean.Json.mkObj [
      ("compile-time", jsonRound 6 secs),
      ("peak-rss", Lean.toJson peak),
      ("file-size", Lean.toJson size)
    ]

/-- Run `ix verify` (or `ix dev verify` when `--rust-verifier` / dev flags are present)
    three times on `proofAddr` and return `(medianSeconds, maxPeakRss)`, or `none` on error. -/
private def measureVerifyMedian (ix proofAddr label : String)
    (extraArgs ixvmArgs : Array String) (useDev : Bool) : IO (Option (Float × Nat)) := do
  let prefixArgs : Array String := if useDev then #["dev", "verify"] else #["verify"]
  let args := prefixArgs ++ #["--aggregate", "--root-only"] ++ extraArgs ++ ixvmArgs ++ #[proofAddr]
  let mut times : Array Float := #[]
  let mut maxRss : Nat := 0
  for _ in [0:3] do
    let (vExit, vSecs, vPeak) ← runMeasured ix args
    if vExit != 0 then
      IO.eprintln s!"[bench] ix verify ({label}) failed (exit {vExit})"
      return none
    times := times.push vSecs
    maxRss := max maxRss vPeak
  return some (medianFloat times, maxRss)

/-- Measure the minimal 1-shard end-to-end CPU pipeline over `Nat.add_comm` (`Init.ixe`):
    prove (`ixvm-c` leaf + `aggregation-c` root) → 1-hop Endpoint 1 transparent STARK
    compression (`ix compress --mode stark --hops 1`) → pure-Lean and Rust verification
    of both the aggregate root and the 1-hop compressed proof. -/
def runE2eBench (repo ixe out : String) (selected : Array String)
    (ixvmArgs : Array String := #[]) : IO Unit := do
  unless selected.contains "nat-add-comm" do return
  let ix ← resolveBin repo "ix"
  let benchIxvm ← resolveBin repo "bench-ixvm"
  let needsDevVerify := ixvmArgs.contains "--dev-keys" || ixvmArgs.contains "--allow-uncertified-ixvm"
  IO.FS.withTempDir fun dir => do
    let rootFile := (dir / "root").toString
    let setupJson := (dir / "setup.json").toString
    let (prepExit, wallProveSecs, wallProvePeak) ← runMeasured benchIxvm <|
      #["--ixe", ixe, "--const", "Nat.add_comm", "--json", setupJson,
        "--mode", "prove", "--root-out", rootFile] ++ ixvmArgs
    if prepExit != 0 || !(← (rootFile : FilePath).pathExists) then
      IO.eprintln s!"[bench] e2e prove failed (exit {prepExit})"
      markKilled out "nat-add-comm" (if isKill prepExit then killStatus prepExit else "crash")
      return
    let root := (← IO.FS.readFile rootFile).trimAscii.toString
    let setupRows ← readRows setupJson
    let setupRow := (setupRows.getObjVal? "Nat.add_comm").toOption
    let jsonFloat (k : String) : Option Float :=
      setupRow.bind fun r => match (r.getObjVal? k).toOption with
        | some (.num n) => some n.toFloat
        | _ => none
    let jsonNat (k : String) : Option Nat :=
      setupRow.bind fun r => (r.getObjValAs? Nat k).toOption
    let proveSecs := (jsonFloat "prove-time").getD wallProveSecs
    let provePeak := (jsonNat "prove-peak-rss").getD wallProvePeak
    let proveProofSize := (← proofSize root).getD ((jsonNat "prove-proof-size").getD 0)

    let some (aggrVerifySecs, aggrVerifyPeak) ←
        measureVerifyMedian ix root "aggr-c-pure-lean" #[] ixvmArgs needsDevVerify
      | markKilled out "nat-add-comm" "rejected"; return
    let some (aggrRustVerifySecs, _) ←
        measureVerifyMedian ix root "aggr-c-rust" #["--rust-verifier"] ixvmArgs true
      | markKilled out "nat-add-comm" "rejected"; return

    let compressEnv : Array (String × Option String) := #[
      ("MIMALLOC_PURGE_DELAY", some "0"),
      ("MIMALLOC_PURGE_DECOMMITS", some "1"),
      ("IX_SHRINK_SPILL_DIR", some "none")
    ]
    let compressArgs :=
      (if needsDevVerify then #["dev", "compress"] else #["compress"]) ++
      #[root, "--mode", "stark", "--hops", "1"] ++ ixvmArgs
    let (cExit, compressSecs, compressPeak, compressStdout) ←
      runCaptured ix compressArgs compressEnv
    if cExit != 0 then
      IO.eprintln s!"[bench] e2e 1-hop compress failed (exit {cExit})"
      markKilled out "nat-add-comm" (if isKill cExit then killStatus cExit else "crash")
      return
    let some compressed := lastAddress compressStdout
      | IO.eprintln "[bench] e2e 1-hop compress: missing compressed proof address"
        markKilled out "nat-add-comm" "crash"; return
    let compressProofSize := (← proofSize compressed).getD 0

    let some (ep1VerifySecs, ep1VerifyPeak) ←
        measureVerifyMedian ix compressed "ep1-1hop-pure-lean" #[] ixvmArgs needsDevVerify
      | markKilled out "nat-add-comm" "rejected"; return
    let some (ep1RustVerifySecs, _) ←
        measureVerifyMedian ix compressed "ep1-1hop-rust" #["--rust-verifier"] ixvmArgs true
      | markKilled out "nat-add-comm" "rejected"; return

    let e2eSecs := proveSecs + compressSecs + ep1VerifySecs
    let e2ePeak := max provePeak (max compressPeak (max aggrVerifyPeak ep1VerifyPeak))
    writeEntry out "nat-add-comm" <| Lean.Json.mkObj [
      ("e2e-time", jsonRound 6 e2eSecs),
      ("prove-time", jsonRound 6 proveSecs),
      ("compress-time", jsonRound 6 compressSecs),
      ("verify-time", jsonRound 6 ep1VerifySecs),
      ("rust-verify-time", jsonRound 6 ep1RustVerifySecs),
      ("aggr-verify-time", jsonRound 6 aggrVerifySecs),
      ("aggr-rust-verify-time", jsonRound 6 aggrRustVerifySecs),
      ("e2e-peak-rss", Lean.toJson e2ePeak),
      ("prove-peak-rss", Lean.toJson provePeak),
      ("compress-peak-rss", Lean.toJson compressPeak),
      ("prove-proof-size", Lean.toJson proveProofSize),
      ("compress-proof-size", Lean.toJson compressProofSize)
    ]

/-- Parse `--constants`: `all` (the default) is the env's shared
    constants (or a standalone backend's fixtures), `none` is no constant
    rows, anything else a comma list. -/
def parseConstants (env : String) (flag : Option String) : Array String :=
  match flag with
  | none | some "all" => (selectNames env).map (·.name)
  | some "none" => #[]
  | some list => Ix.Cli.ConstsFile.parseCommaList list

def parseFixtures (spec : BackendSpec) (flag : Option String) : Array String :=
  match flag with
  | none | some "all" => spec.fixtures.toArray
  | some "none" => #[]
  | some list => Ix.Cli.ConstsFile.parseCommaList list

def runBenchRunCmd (p : Cli.Parsed) : IO UInt32 := do
  let rawBackend := (p.flag? "backend").map (·.as! String) |>.getD ""
  let some spec := findBackend rawBackend
    | p.printError s!"error: unknown backend '{rawBackend}' (see backendSpecs)"
      return exitUsage
  let backend := spec.name
  let repo := (p.flag? "repo").map (·.as! String) |>.getD "."
  let out := (p.flag? "out").map (·.as! String) |>.getD "bench.json"
  if !spec.envScoped then
    let names := parseFixtures spec ((p.flag? "constants").map (·.as! String))
    if names.isEmpty then
      p.printError s!"error: {backend} requires at least one fixture row"
      return exitUsage
    IO.eprintln s!"[bench] run {backend}: {names.size} fixture row(s)"
    if ← FilePath.pathExists out then IO.FS.removeFile out
    match backend with
    | "ixcc" => runIxccFixtures repo out names
    | "ixcc-aiur" => runIxccAiur repo out names
    | "e2e" =>
      let ixvmArgs ← match ixvmBackendArgs p with
        | .ok a => pure a
        | .error e => p.printError s!"error: {e}"; return exitUsage
      let some initInfo := findEnv "Init"
        | p.printError "error: missing Init env in envSpecs"; return exitUsage
      let ixe ← ensureIxe repo initInfo ((p.flag? "ixe").map (·.as! String))
      runE2eBench repo ixe out names ixvmArgs
    | other =>
      p.printError s!"error: standalone backend '{other}' has no runner"
      return exitUsage
    let code ← gate out names
    if code == 0 || code == exitRejected then
      saveBaseline out backend
    return code
  let some info := findEnv ((p.flag? "env").map (·.as! String) |>.getD "Init")
    | p.printError "error: unknown env (see envSpecs)"
      return exitUsage
  let env := info.name
  let names := if spec.hasConstants
    then parseConstants env ((p.flag? "constants").map (·.as! String)) else #[]
  let envRow := !p.hasFlag "no-env-row"
  let envOptions ← match envProofOptions p backend envRow with
    | .ok opts => pure opts
    | .error error => p.printError s!"error: {error}"; return exitUsage
  let modeName := ((p.flag? "mode").map (·.as! String)).getD "execute"
  let some mode := IxvmMode.parse? modeName
    | p.printError s!"error: unknown mode `{modeName}` (expected execute, prove, or compress)"
      return exitUsage
  if mode == .compress then
    p.printError s!"error: --mode compress: {Compression.stagesRequired}; constant rows support execute and prove"
    return exitUsage
  if mode != .execute && backend != "ixvm" then
    p.printError s!"error: `{modeName}` is only supported by the ixvm backend"
    return exitUsage
  if mode != .execute && names.isEmpty then
    p.printError s!"error: ixvm {modeName} requires at least one constant row; env rows are execution-only"
    return exitUsage
  let mut proveFailures := 0
  IO.eprintln s!"[bench] run {backend}-{env}: {names.size} constant row(s){if envRow then " + env row" else ""}"

  -- Fresh accumulator per run.
  if ← FilePath.pathExists out then IO.FS.removeFile out
  let namesFile := out ++ ".names.txt"
  let ix ← resolveBin repo "ix"

  match backend with
  | "compile" =>
    -- The compile IS the benchmark: always fresh, row keyed by the env name.
    -- Measure the default compiler, including its certification checks.
    if envRow then
      let exit ← runTool ix
        #["compile", "--no-build", s!"{repo}/{info.module}", "--out", s!"{repo}/{env}.ixe",
          "--bench-out", out, "--bench-name", info.name]
      if exit != 0 then
        IO.eprintln s!"[bench] ix compile failed (exit {exit})"
        return 1
  | "decompile" =>
    -- The inverse of compile: consume the env's `.ixe` (the compile run's
    -- fresh artifact) and decompile it back to Lean constants. A malformed
    -- decompile exits nonzero and fails the job; deep roundtrip fidelity is
    -- gated by the canonical roundtrip checks (`ix dev validate-lean` / the
    -- roundtrip tests), not measured here.
    if envRow then
      let ixe ← ensureIxe repo info ((p.flag? "ixe").map (·.as! String))
      let exit ← runTool ix
        #["dev", "decompile", ixe, "--bench-out", out, "--bench-name", info.name]
      if exit != 0 then
        IO.eprintln s!"[bench] ix dev decompile failed (exit {exit})"
  | "ixck" =>
    let ixck ← resolveBin repo "ixck"
    let ixe ← ensureIxe repo info ((p.flag? "ixe").map (·.as! String))
    -- User axioms are admitted, as the ixvm claim context admits them; a run
    -- that reads one exits `exitConditional` and marks its rows `conditional`.
    let ok := fun (exit : UInt32) =>
      -- 8 and 9 denote an unsupported input and a typing-tier warning.
      exit == 0 || exit == exitRejected || exit == checkLeanConditional || exit == 8 || exit == 9
    if envRow then
      let exit ← runTool ixck
        #["check", ixe, "--anon", "--allow-user-axioms",
          "--bench-out", out, "--bench-name", info.name]
      if !ok exit then
        IO.eprintln s!"[bench] whole-env ixck check failed (exit {exit})"
    -- One full-closure row per constant, from ONE process for all names.
    if !names.isEmpty then
      IO.FS.writeFile namesFile ("\n".intercalate names.toList ++ "\n")
      let exit ← runTool ixck
        #["check", ixe, "--anon", "--allow-user-axioms", "--consts-file", namesFile, "--bench-out", out]
      if !ok exit then
        IO.eprintln s!"[bench] per-constant ixck checks failed (exit {exit})"
  | "ixvm" =>
    let ixvmArgs ← match ixvmBackendArgs p with
      | .ok a => pure a
      | .error e => p.printError s!"error: {e}"; return exitUsage
    let ixe ← ensureIxe repo info ((p.flag? "ixe").map (·.as! String))
    let benchIxvm ← resolveBin repo "bench-ixvm"
    if mode != .execute && envRow && envOptions.mode == .execute then
      IO.eprintln s!"[bench] proving covers constant rows only; the {env} env row stays execution-only"
    for name in names do
      let slug := String.ofList (name.toList.map fun c => if c.isAlphanum then c else '_')
      let dir := s!"{out}.prove/{slug}"
      IO.FS.createDirAll dir
      let root := s!"{dir}/root"
      let exit ← runIxvmConstant benchIxvm ixe out name root mode ixvmArgs
      -- A killed or rejected constant has nothing more to measure.
      if isKill exit || exit == exitRejected then continue
      if exit == exitStageFailed then
        proveFailures := proveFailures + 1
        continue
      -- Anything else (a usage error, a missing input) would repeat for
      -- every remaining constant.
      if exit != 0 then
        IO.eprintln s!"[bench] bench-ixvm failed on '{name}' (exit {exit}); aborting the remaining names"
        break
    if envRow then
      if envOptions.mode == .execute then runIxvmEnv ix ixe out env ixvmArgs
      else
        try
          if !(← runIxvmEnvProof ix ixe out env envOptions) then
            proveFailures := proveFailures + 1
        catch error =>
          markKilled out env "crash"
          IO.eprintln s!"[bench] whole-env pipeline failed: {error}"
          proveFailures := proveFailures + 1
  | other =>
    p.printError s!"error: backend '{other}' has no runner"
    return exitUsage

  -- Every selected row owes a result.
  let code ← gate out (if envRow then names.push env else names)
  if code == 0 || code == exitRejected then
    let suffix := if envOptions.root.isSome then "-compression-only" else ""
    saveBaseline out s!"{backend}-{env}{suffix}"
  if code == 0 && proveFailures > 0 then
    IO.eprintln s!"[bench] {proveFailures} constant(s) failed a proving stage"
    return 1
  return code

end Ix.Cli.BenchCmd

open Ix.Cli.BenchCmd in
def benchRunCmd : Cli.Cmd := `[Cli|
  "run" VIA runBenchRunCmd;
  "Execute one benchmark cell (backend × env): the env's selected constant rows and its env row, writing benchmark results JSON. Exits 0 on success (rows saved as the local baseline), 3 when the kernel rejected any constant, 8 for unsupported inputs without rejects, 1 when a selected row was not produced."

  FLAGS:
    backend      : String; "ixvm | ixck | compile | decompile | ixcc | ixcc-aiur | verify"
    env          : String; "Benchmark env from the registry (default: Init)"
    constants    : String; "Constant rows: `all` (default: the env's shared constants), `none`, or comma-separated names (same grammar as the tools' --consts). Ignored by backends without constant rows."
    "no-env-row";          "Skip the env row (the whole-env measurement)"
    mode         : String; "ixvm constant rows: execute (default), prove (execution, proving, aggregation and verification), or compress (refused: KZG compression needs an Aiur stage manifest). --env-mode selects whole-environment stages independently."
    "env-mode"   : String; "Whole ixvm environment: execute (default), prove (fresh aggregate proof and manifest-bound verification), or compress (also Endpoint 1 STARK or legacy Aiur KZG compression via --env-compression and verification). Independent of constant-row --mode."
    "env-root" : String; "Compression-only diagnostic using this stored aggregate root. Requires --env-mode compress, --ixe and its exact refined --ixes manifest; omits prove/e2e metrics."
    "env-compression" : String; "With --env-mode compress: stark (default, Endpoint 1 transparent STARK), stark-zk (Endpoint 1 hiding STARK), or legacy pairing modes aiur-gl / aiur-bn (not supported in production); kzg and plonk are refused."
    "aiur-chain" : String; "With legacy --env-compression aiur-bn: trusted chain manifest with artifact/key pins, capacities and resource limits."
    "aiur-chain-digest" : String; "Independent BLAKE3 pin for the exact --aiur-chain manifest bytes."
    "aiur-gl" : String; "With legacy --env-compression aiur-gl: trusted CompressGL compiler artifact."
    "aiur-gl-digest" : String; "Independent BLAKE3 pin for --aiur-gl."
    "aiur-kzg-key" : String; "Independently trusted CompressGL KZG verifier key."
    "aiur-kzg-key-digest" : String; "Independent BLAKE3 pin for --aiur-kzg-key."
    "aiur-max-log-height" : Nat; "Fixed public Aiur trace-height bound (default 24)."
    "aiur-quotient-degree" : Nat; "Fixed public Aiur quotient-degree budget (default 2)."
    "env-dev-srs"; "With legacy --env-mode compress (--env-compression aiur-gl / aiur-bn): use development KZG parameters; refused for stark/stark-zk (no trusted setup)."
    ixes         : String; "With --env-mode prove/compress: initial shard manifest; otherwise partition the environment automatically."
    "gpu-device" : Nat; "With --env-mode prove/compress: CUDA device for proving."
    "max-ram"    : Nat; "With --env-mode prove/compress: RAM budget in GiB for proving; does not cap Aiur KZG workspaces (default: host automatic policy)."
    o, out       : String; "Benchmark results JSON output path (default: bench.json)"
    repo         : String; "Checkout to benchmark: tools resolve from <repo>/.lake/build/bin first, then PATH (default: .)"
    ixe          : String; "Path to an existing .ixe env to use (default: compile <env> fresh; ignored by the compile backend)"
    "ixvm-backend" : String; "IxVM backend: ixvm-c (default, compiled from Ixon) or ixvm-a (handwritten Aiur)."
    "ixvm-compiled" : String; "Override the default compiled IxVM-C artifact with an explicit IxCCAiur-compiled `.ixa` artifact."
    "ixvm-compiled-pin" : String; "Explicit `ixcc-aiur-pin/1` JSON pin file for --ixvm-compiled."
    "ixvm-compiled-pin-digest" : String; "Pin the 64-hex BLAKE3 digest of the `.ixa.pin.json` file bytes."
    "ixvm-compiled-digest" : String; "Refuse a --ixvm-compiled artifact whose BLAKE3 digest is not these 64 hex digits."
    "ixvm-compiled-vk-digest" : String; "Pin the 64-hex BLAKE3 digest of the compiled IxVM Protocol v6 verifying key."
    "ixvm-compiled-entry" : Nat; "Pin the compiled IxVM entry function index."
    "allow-uncertified-ixvm"; "With --ixvm-compiled: explicitly opt in to an uncertified compiled IxVM artifact."
    "dev-keys"; "With an explicit custom IxVM artifact (or outer shrinker): allow unpinned development keys (not production-secure)."
]
