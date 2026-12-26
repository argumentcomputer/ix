import Lean

/-! # Aiur compression compiler fixture gate (`Scripts/CheckAiurCompressionFixtures.lean`)

Builds and checks (or with `--update`, regenerates) all committed BLS12-381 /
emulated-Goldilocks / wide-artifact Aiur compiler fixtures under
`crates/aiur/tests/fixtures/`, and verifies that the BLS12-381 `MultiStark`
exporters build cleanly with `--wfail`. (Legacy BN254/EP3 fixtures and targets
were removed in Ix 0.6.0.)

Independent fixture binaries run in parallel with bounded concurrency via
`IO.asTask`, failing closed if any build, uniqueness check, byte comparison, or
fixture binary exits non-zero.

Usage:
  `lake env lean --run Scripts/CheckAiurCompressionFixtures.lean [--check | --update | --self-test | --help]`

Environment variables:
- `IX_FIXTURE_JOBS`: maximum concurrent fixture processes (default `8`).
-/

namespace CheckAiurCompressionFixtures

open System

def usage : String :=
  "usage: lake env lean --run Scripts/CheckAiurCompressionFixtures.lean [--check | --update | --self-test | --help]\n\n" ++
  "Build and verify (or with `--update`, regenerate) committed Aiur compression fixtures."

inductive Mode where
  | check
  | update
  | selfTest
  | help
  deriving BEq, Repr

def parseArgs : List String → Except String Mode
  | [] | ["--check"] => .ok .check
  | ["--update"] => .ok .update
  | ["--self-test"] => .ok .selfTest
  | ["--help"] | ["-h"] => .ok .help
  | other => .error s!"unexpected arguments: {" ".intercalate other}"

/-- All Lake targets built in one batched `lake build --wfail` invocation. -/
def buildTargets : Array String := #[
  "aiur/emulated_goldilocks_fixture",
  "aiur/wide_artifact_fixture",
  "aiur/table_uniqueness_checks",
  "aiur/bls12_381_fq_products_fixture",
  "aiur/bls12_381_pairing_fixture",
  "multiStark/MultiStark",
  "multiStark/compress_gl_bls_export",
  "multiStark/compress_narrow_fixed_bls_export",
  "multiStark/compress_final_narrow_bls_export"
]

def fixturesRelDir : FilePath := "crates" / "aiur" / "tests" / "fixtures"

/-- Direct `Aiur` fixture binaries: `(executableName, artifactStem)`. -/
def aiurFixtures : Array (String × String) := #[
  ("emulated_goldilocks_fixture", "goldilocks-emulated"),
  ("wide_artifact_fixture", "bls12-381-wide"),
  ("bls12_381_fq_products_fixture", "bls12-381-fq-products")
]

/-- BLS12-381 pairing fixture profiles: `(linesFilename, artifactFilename)`. -/
def blsPairingProfiles : Array (String × String) := #[
  ("bls12-381-pairing-lines.txt", "bls12-381-pairing.ixa"),
  ("bls12-381-pairing-tau-lines.txt", "bls12-381-pairing-tau.ixa")
]

structure JobSpec where
  label : String
  cmd : String
  args : Array String
  deriving BEq, Repr, Inhabited

structure JobResult where
  label : String
  exitCode : UInt32
  stdout : String
  stderr : String
  deriving BEq, Repr

/-- Find the repository root from `dir` by walking up to `lakefile.lean`. -/
partial def findRepoRoot (dir : FilePath) : IO FilePath := do
  if ← (dir / "lakefile.lean").pathExists then
    return dir
  match dir.parent with
  | some parent =>
    if parent == dir then
      throw <| IO.userError "could not locate repository root (lakefile.lean)"
    findRepoRoot parent
  | none =>
    throw <| IO.userError "could not locate repository root (lakefile.lean)"

/-- When invoked via `lake env lean --run`, `lake env` injects `LEAN_SYSROOT`
equal to the toolchain sysroot. Clear it for child `lake` calls when `lake env`
injected it so nested builds match the outer shell environment. -/
def childEnvFor (cmd : String) : IO (Array (String × Option String)) := do
  if cmd == "lake" && (← IO.getEnv "LEAN_RECURSION_COUNT").isSome then
    let sysroot := (← Lean.findSysroot).toString
    if (← IO.getEnv "LEAN_SYSROOT") == some sysroot then
      return #[("LEAN_SYSROOT", none)]
  return #[]

/-- Run a single foreground command inheriting stdout/stderr, failing closed on non-zero exit. -/
def runForeground (cwd : FilePath) (cmd : String) (args : Array String) : IO UInt32 := do
  let env ← childEnvFor cmd
  let child ← IO.Process.spawn {
    cmd, args, cwd := some cwd, env
    stdout := .inherit, stderr := .inherit
  }
  let code ← child.wait
  unless code == 0 do
    IO.eprintln s!"[check-aiur-compression-fixtures] command failed (exit {code}): {cmd} {" ".intercalate args.toList}"
  return code

/-- Run one job capturing its output so concurrent tasks do not interleave stdout/stderr. -/
def runCaptured (cwd : FilePath) (job : JobSpec) : IO JobResult := do
  let env ← childEnvFor job.cmd
  let out ← IO.Process.output {
    cmd := job.cmd
    args := job.args
    cwd := some cwd
    env
  }
  return {
    label := job.label
    exitCode := out.exitCode
    stdout := out.stdout
    stderr := out.stderr
  }

/-- Partition `items` into contiguous batches of size at most `maxBatch` (at least 1). -/
def chunkArray {α : Type} (items : Array α) (maxBatch : Nat) : Array (Array α) := Id.run do
  let width := max maxBatch 1
  let mut batches : Array (Array α) := #[]
  let mut idx := 0
  while idx < items.size do
    let stop := min (idx + width) items.size
    batches := batches.push (items.extract idx stop)
    idx := stop
  return batches

/-- Execute `jobs` in parallel with bounded concurrency (`maxJobs`), printing each
job's output deterministically in submission order and failing closed if any job
returns a non-zero exit code. -/
def runParallelBounded (cwd : FilePath) (maxJobs : Nat)
    (jobs : Array JobSpec) : IO UInt32 := do
  let mut firstErr : UInt32 := 0
  let mut failedLabels : Array String := #[]
  for batch in chunkArray jobs maxJobs do
    let tasks ← batch.mapM fun job =>
      IO.asTask (prio := .dedicated) (runCaptured cwd job)
    for task in tasks do
      let res ← IO.ofExcept (← IO.wait task)
      if res.exitCode == 0 then
        IO.println s!"  ok   {res.label}"
        if !res.stdout.isEmpty then IO.print res.stdout
        if !res.stderr.isEmpty then IO.eprint res.stderr
      else
        IO.eprintln s!"  FAIL {res.label} (exit {res.exitCode})"
        if !res.stdout.isEmpty then IO.eprint res.stdout
        if !res.stderr.isEmpty then IO.eprint res.stderr
        failedLabels := failedLabels.push res.label
        if firstErr == 0 then firstErr := res.exitCode
  unless failedLabels.isEmpty do
    IO.eprintln s!"[check-aiur-compression-fixtures] {failedLabels.size} job(s) failed: {", ".intercalate failedLabels.toList}"
  return firstErr

/-- Build the 6 independent fixture jobs (`table_uniqueness_checks` +
3 direct `Aiur` fixtures + 2 BLS12-381 pairing fixtures). -/
def wave1Jobs (update : Bool) : Array JobSpec := Id.run do
  let checkArgs : Array String := if update then #[] else #["--check"]
  let mut jobs : Array JobSpec := #[
    { label := "aiur/table_uniqueness_checks"
      cmd := "lake"
      args := #["env", "Aiur/.lake/build/bin/table_uniqueness_checks"] }
  ]
  for (exe, stem) in aiurFixtures do
    jobs := jobs.push {
      label := s!"aiur/{exe} ({stem}.ixa)"
      cmd := "lake"
      args := #["env", s!"Aiur/.lake/build/bin/{exe}",
        (fixturesRelDir / s!"{stem}.ixa").toString] ++ checkArgs
    }
  for (linesFile, outFile) in blsPairingProfiles do
    jobs := jobs.push {
      label := s!"aiur/bls12_381_pairing_fixture ({outFile})"
      cmd := "lake"
      args := #["env", "Aiur/.lake/build/bin/bls12_381_pairing_fixture",
        (fixturesRelDir / linesFile).toString,
        (fixturesRelDir / outFile).toString] ++ checkArgs
    }
  return jobs

def readMaxJobs : IO Nat := do
  match ← IO.getEnv "IX_FIXTURE_JOBS" with
  | some raw =>
    match raw.trimAscii.toString.toNat? with
    | some n => if n > 0 then return n else return 8
    | none => return 8
  | none => return 8

def ensure (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError msg

def selfTest : IO Unit := do
  ensure ((parseArgs []).toOption == some .check) "default mode is check"
  ensure ((parseArgs ["--check"]).toOption == some .check) "explicit --check mode"
  ensure ((parseArgs ["--update"]).toOption == some .update) "--update mode"
  ensure ((parseArgs ["--self-test"]).toOption == some .selfTest) "--self-test mode"
  ensure ((parseArgs ["--help"]).toOption == some .help) "--help mode"
  ensure ((parseArgs ["-h"]).toOption == some .help) "-h mode"
  ensure ((parseArgs ["--bogus"]).toOption.isNone) "reject unknown flag"
  ensure ((parseArgs ["--check", "--update"]).toOption.isNone) "reject conflicting flags"
  ensure (buildTargets.size == 9) s!"expected 9 build targets, got {buildTargets.size}"
  let w1Check := wave1Jobs false
  let w1Update := wave1Jobs true
  ensure (w1Check.size == 6) s!"expected 6 wave-1 jobs, got {w1Check.size}"
  ensure (w1Update.size == 6) s!"expected 6 wave-1 update jobs, got {w1Update.size}"
  ensure (w1Check[1]!.args.contains "--check") "check mode passes --check"
  ensure (!w1Update[1]!.args.contains "--check") "update mode omits --check"
  let chunks := chunkArray #[1, 2, 3, 4, 5] 2
  ensure (chunks == #[#[1, 2], #[3, 4], #[5]]) s!"unexpected chunking: {repr chunks}"
  IO.println "[check-aiur-compression-fixtures] self-tests passed."

def run (update : Bool) : IO UInt32 := do
  let repoRoot ← findRepoRoot (← IO.currentDir)
  let maxJobs ← readMaxJobs
  let modeLabel := if update then "update" else "check"

  IO.println s!"[check-aiur-compression-fixtures] building {buildTargets.size} Lake targets (--wfail)"
  let rcBuild ← runForeground repoRoot "lake" (#["build", "--wfail"] ++ buildTargets)
  unless rcBuild == 0 do return rcBuild

  let jobs := wave1Jobs update
  IO.println s!"[check-aiur-compression-fixtures] running {jobs.size} independent fixture checks in parallel (jobs={maxJobs}, mode={modeLabel})"
  let rcWave1 ← runParallelBounded repoRoot maxJobs jobs
  if rcWave1 == 0 then
    IO.println s!"[check-aiur-compression-fixtures] OK: all Aiur compression fixtures verified ({modeLabel})."
  return rcWave1

end CheckAiurCompressionFixtures

def main (args : List String) : IO UInt32 := do
  match CheckAiurCompressionFixtures.parseArgs args with
  | .error e =>
    IO.eprintln s!"error: {e}\n{CheckAiurCompressionFixtures.usage}"
    return 2
  | .ok .help =>
    IO.println CheckAiurCompressionFixtures.usage
    return 0
  | .ok .selfTest =>
    CheckAiurCompressionFixtures.selfTest
    return 0
  | .ok .check =>
    CheckAiurCompressionFixtures.run false
  | .ok .update =>
    CheckAiurCompressionFixtures.run true
