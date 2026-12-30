/-
  The test registry: one typed list of every `IxTests` entry, each with the
  place it runs (its tier), and the command line that selects from it.

  `Tests/Main.lean` declares the entries (`registry`) and the entries that
  must stay in their tier (`required`), and calls `Tests.Registry.run`. CI
  derives its partitions from the tiers (`--tier ci:<job>`); a primary
  self-test (`ixtests-registry`) checks the registry against the workflows
  that name those jobs (comments removed), and checks that every required
  entry is registered once, in its tier, and that the required list names an
  entry in every tier that runs in CI. The landing job
  holds the end-to-end checks of the compiler and of the certification, which
  are too slow for every pull request and run in the merge queue.

  Command line (`lake test -- <args>`, `lake exe IxTests <args>`):
  - no arguments: every primary entry;
  - `<name>…`: exactly the named entries, whatever their tier (names match
    exactly; an unknown name is an error);
  - `--tier <tier>` (repeatable): every entry of that tier, where `<tier>`
    is `primary`, `manual`, `ci:<job>`, or `landing` for the landing job;
  - `--ignored`: with no name and no `--tier`, every entry that is not
    primary; with a name or a `--tier`, nothing more (kept so that
    `--ignored <name>…` works as before);
  - `--include-ignored [<name>…]`: every primary entry, then the named
    entries (or, with none named, every other entry);
  - `--exclude=<a,b>`: drop named entries from the selection;
  - `--list`: print `<name>\t<tier>` per entry and exit;
  - `--list-gate <tier>`: print the names of that tier, one per line, and exit.

  Every selected entry runs, in registry order, even after a failure; each
  prints a result line `[ixtests] <name>: ok|FAILED (exit <n>) <ms> ms`, and
  the exit code is the first non-zero one. The Lean environment that some
  runners take is loaded once, on first use.
-/
import LSpec
import Ix.Meta

namespace Tests.Registry

/-- A CI job that runs registry entries by tier. `cli`, `ixvm`,
`compiler-closures`, `binding-proof`, `misc` and `landing-initstd-cli` run in
`ci.yml` as parallel path-gated jobs; `nightly` runs in `nightly.yml`. -/
inductive CiJob where
  | cli
  /-- Claims through the formal IxVM program (`ixvm-proof test`), on the
  cached/exported claim artifact. -/
  | ixvm
  | compilerClosures
  /-- `ix prove-binding` + shard binding reuse through the `ix` binary. -/
  | bindingProof
  | misc
  /-- Init+Std through the `ix` binary: `ix compile-lean` with its report
  checks, whose artifact must match the reference digest and which
  `ix check-lean` checks with every bound role admitted, `ix validate-lean`
  fidelity reusing that artifact, and reader coverage. -/
  | landingInitStdCli
  /-- Heavy host sweeps (whole-Init+Std pure BLAKE3 hash parity and exhaustive
  exact-sharing sweeps) run nightly on `main` via `IxTests`. -/
  | nightly
  /-- Heavy IxVM sweeps (full generated arithmetic `Claim.eval` suite) run
  nightly on `main` via `IxVMTests`. -/
  | nightlyIxvm
  deriving DecidableEq, Repr

def CiJob.all : List CiJob :=
  [.cli, .ixvm, .compilerClosures, .bindingProof, .misc, .landingInitStdCli, .nightly, .nightlyIxvm]

/-- The jobs that `--tier landing` selects together. -/
def CiJob.isLanding : CiJob → Bool
  | .landingInitStdCli => true
  | _ => false

/-- The job's name on the command line (`--tier ci:<key>`) and in the workflows. -/
def CiJob.key : CiJob → String
  | .cli => "cli"
  | .ixvm => "ixvm"
  | .compilerClosures => "compiler-closures"
  | .bindingProof => "binding-proof"
  | .misc => "misc"
  | .landingInitStdCli => "landing-initstd-cli"
  | .nightly => "nightly"
  | .nightlyIxvm => "nightly-ixvm"

/-- Where an entry runs. -/
inductive Tier where
  /-- `lake test` with no arguments: CI's `lean-test` job and Nix's `ix-tests`. -/
  | primary
  /-- Named by one CI job. -/
  | ci (job : CiJob)
  /-- Run by hand only; the reason says why it is in no gate. -/
  | manual (reason : String)
  deriving Repr

def Tier.key : Tier → String
  | .primary => "primary"
  | .ci job => s!"ci:{job.key}"
  | .manual _ => "manual"

/-- The tier a `--tier`/`--list-gate` argument names. -/
def Tier.parse? (s : String) : Option (Tier → Bool) :=
  if s == "primary" then some fun | .primary => true | _ => false
  else if s == "landing" then some fun | .ci j => j.isLanding | _ => false
  else if s == "manual" then some fun | .manual _ => true | _ => false
  else if s.startsWith "ci:" then
    let key := (s.drop 3).toString
    (CiJob.all.find? (·.key == key)).map fun job =>
      fun | .ci j => j == job | _ => false
  else none

/-- What an entry runs. -/
inductive Body where
  /-- LSpec v3 specification (deferred; zero work at module initialization). -/
  | suite (spec : LSpec.Spec)
  /-- LSpec v3 specification built by an IO action when the entry is selected. -/
  | suiteIO (spec : IO LSpec.Spec)
  /-- A runner; its result is the exit code. -/
  | runner (run : IO UInt32)
  /-- A runner that takes the test binary's Lean environment. -/
  | env (run : Lean.Environment → IO UInt32)

structure Entry where
  name : String
  tier : Tier
  body : Body

/-- Smart constructors, so that a registration reads `.suite "name" tier spec`. -/
def Entry.suite (name : String) (tier : Tier) (spec : LSpec.Spec) : Entry :=
  ⟨name, tier, .suite spec⟩
def Entry.suiteIO (name : String) (tier : Tier) (spec : IO LSpec.Spec) : Entry :=
  ⟨name, tier, .suiteIO spec⟩
def Entry.runner (name : String) (tier : Tier) (run : IO UInt32) : Entry :=
  ⟨name, tier, .runner run⟩
def Entry.env (name : String) (tier : Tier) (run : Lean.Environment → IO UInt32) : Entry :=
  ⟨name, tier, .env run⟩

/-- A workflow line without its YAML comment: from the first `#` at the line's
start or after a space or a tab. A `#` inside a quoted string after a space is
cut too, which can only hide a mention, never invent one. -/
def stripComment (line : String) : String := Id.run do
  let mut out : Array Char := #[]
  let mut prev := ' '
  for c in line.toList do
    if c == '#' && (prev == ' ' || prev == '\t') then break
    out := out.push c
    prev := c
  return String.ofList out.toList

/-- A workflow's text without its YAML comments, so that a commented-out step
does not count as running a tier. A step disabled by an `if:` still counts:
the check is textual. -/
def stripComments (text : String) : String :=
  "\n".intercalate ((text.splitOn "\n").map stripComment)

/-- The registry's own consistency checks for a binary that owns `ownedJobs`,
against the workflows that name every CI job in `CiJob.all` (comments removed).
Returns the problems found (empty: consistent). -/
def problemsScoped (entries : List Entry) (ownedJobs : List CiJob)
    (workflows : List (String × String)) : List String := Id.run do
  let workflows := workflows.map fun (file, text) => (file, stripComments text)
  let mut out : List String := []
  let names := entries.map (·.name)
  for n in names.eraseDups do
    if names.count n > 1 then out := out ++ [s!"entry {n} is registered {names.count n} times"]
  for e in entries do
    if e.name.isEmpty || e.name.startsWith "-" || e.name.contains '=' then
      out := out ++ [s!"entry name '{e.name}' is not a plain word"]
    if let .manual reason := e.tier then
      if reason.trimAscii.isEmpty then out := out ++ [s!"manual entry {e.name} has no reason"]
  -- the job keys the workflows name after `--tier ci:`, whole: one key is not
  -- run by a mention of a longer key it is a prefix of
  let named : List String := workflows.flatMap fun (_, text) =>
    ((text.splitOn "--tier ci:").drop 1).map fun chunk =>
      (chunk.takeWhile (fun c => c.isAlphanum || c == '-')).toString
  for job in ownedJobs do
    unless entries.any (fun e => match e.tier with | .ci j => j == job | _ => false) do
      out := out ++ [s!"CI job ci:{job.key} has no entry"]
  for job in CiJob.all do
    unless named.contains job.key do
      out := out ++ [s!"no workflow runs '--tier ci:{job.key}'"]
  -- every `--tier ci:<key>` a workflow names is a job of the registry
  for (file, text) in workflows do
    for chunk in (text.splitOn "--tier ci:").drop 1 do
      let key := chunk.takeWhile (fun c => c.isAlphanum || c == '-') |>.toString
      unless CiJob.all.any (·.key == key) do
        out := out ++ [s!"{file} names --tier ci:{key}, which is no CI job of the registry"]
  return out

/-- The registry's own consistency checks when one binary owns every `CiJob`. -/
def problems (entries : List Entry) (workflows : List (String × String)) : List String :=
  problemsScoped entries CiJob.all workflows

def workflowFiles : List System.FilePath :=
  [".github/workflows/ci.yml", ".github/workflows/nightly.yml"]

/-- Retained behavior checks must occur exactly once in their required tier,
including entries that would otherwise disappear silently from CI. -/
def coverageProblems (entries : List Entry) (required : List (String × String)) : List String :=
  required.filterMap fun (name, tier) =>
    match entries.filter (·.name == name) with
    | [entry] => if entry.tier.key == tier then none else
        some s!"required entry {name} runs in {entry.tier.key}, expected {tier}"
    | hits => some s!"required entry {name} is registered {hits.length} times"

/-- The CI tier keys owned by a binary (`primary` when `hasPrimary`, plus each
owned `CiJob`). -/
def scopedTierKeys (hasPrimary : Bool) (ownedJobs : List CiJob) : List String :=
  (if hasPrimary then ["primary"] else []) ++ ownedJobs.map (s!"ci:{·.key}")

/-- The tiers that run in CI: `primary` and every CI job. -/
def ciTierKeys : List String := scopedTierKeys true CiJob.all

/-- The required list for a scoped binary: names an entry in every owned CI
tier, and only those tiers. -/
def requiredProblemsScoped (hasPrimary : Bool) (ownedJobs : List CiJob)
    (required : List (String × String)) : List String :=
  let keys := scopedTierKeys hasPrimary ownedJobs
  keys.filterMap (fun tier =>
    if required.any (·.2 == tier) then none else some s!"no required entry runs in {tier}") ++
  required.filterMap fun (name, tier) =>
    if keys.contains tier then none else
      some s!"required entry {name} names {tier}, which is not a tier that runs in CI"

/-- The required list itself: it names an entry in every tier that runs in CI,
and only such tiers, so that an emptied or truncated list is a problem rather
than a check that passes on nothing. -/
def requiredProblems (required : List (String × String)) : List String :=
  requiredProblemsScoped true CiJob.all required

/-- Each required entry is load-bearing: with it removed, or moved to the
manual tier, the coverage check fails. -/
def mutationProblems (entries : List Entry) (required : List (String × String)) : List String :=
  required.filterMap fun (name, _) =>
    let removed := entries.filter (·.name != name)
    let manual := entries.map fun e => if e.name == name then { e with tier := .manual "x" } else e
    if (coverageProblems removed required).isEmpty then
      some s!"removing required entry {name} passes the coverage check"
    else if (coverageProblems manual required).isEmpty then
      some s!"moving required entry {name} to the manual tier passes the coverage check"
    else none

/-- Every check of the scoped self-test that reads no file. -/
def selfTestProblemsScoped (hasPrimary : Bool) (ownedJobs : List CiJob)
    (entries : List Entry) (required : List (String × String))
    (workflows : List (String × String)) : List String :=
  problemsScoped entries ownedJobs workflows ++
    requiredProblemsScoped hasPrimary ownedJobs required ++
    coverageProblems entries required ++
    mutationProblems entries required

/-- Every check of the self-test that reads no file. -/
def selfTestProblems (entries : List Entry) (required : List (String × String))
    (workflows : List (String × String)) : List String :=
  selfTestProblemsScoped true CiJob.all entries required workflows

/-- Scoped registry self-test (e.g. `ixtests-registry` or `ixvmtests-registry`). -/
def selfTestScoped (label : String) (hasPrimary : Bool) (ownedJobs : List CiJob)
    (entries : List Entry) (required : List (String × String)) : IO UInt32 := do
  let workflows ← workflowFiles.mapM fun f => do pure (f.toString, ← IO.FS.readFile f)
  let ps := selfTestProblemsScoped hasPrimary ownedJobs entries required workflows
  for p in ps do IO.eprintln s!"[{label}] {p}"
  if ps.isEmpty then
    IO.println s!"[{label}] {entries.length} entries, {required.length} required; \
      CI jobs and workflows agree"
    return 0
  return 1

/-- The primary self-test `ixtests-registry`. -/
def selfTest (entries : List Entry) (required : List (String × String)) : IO UInt32 :=
  selfTestScoped "ixtests-registry" true CiJob.all entries required

/-- The registry with its scoped self-test in front. -/
def withSelfTestScoped (label : String) (tier : Tier) (hasPrimary : Bool)
    (ownedJobs : List CiJob) (entries : List Entry)
    (required : List (String × String)) : List Entry :=
  ⟨label, tier, .runner (selfTestScoped label hasPrimary ownedJobs entries required)⟩ :: entries

/-- The registry with its own self-test in front. -/
def withSelfTest (entries : List Entry) (required : List (String × String)) : List Entry :=
  withSelfTestScoped "ixtests-registry" .primary true CiJob.all entries required

structure Options where
  names : List String := []
  tiers : List (Tier → Bool) := []
  ignored : Bool := false
  includeIgnored : Bool := false
  exclude : List String := []
  list : Bool := false
  listGate : Option (Tier → Bool) := none
  threads : Nat := 1

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--tier" :: t :: rest, o => match Tier.parse? t with
    | some p => parseArgs rest { o with tiers := o.tiers ++ [p] }
    | none => .error s!"unknown tier '{t}' (primary, landing, manual, ci:<job>)"
  | "--list-gate" :: t :: rest, o => match Tier.parse? t with
    | some p => parseArgs rest { o with listGate := some p }
    | none => .error s!"unknown tier '{t}' (primary, landing, manual, ci:<job>)"
  | "--list" :: rest, o => parseArgs rest { o with list := true }
  | "--ignored" :: rest, o => parseArgs rest { o with ignored := true }
  | "--include-ignored" :: rest, o => parseArgs rest { o with includeIgnored := true }
  | "-j" :: val :: rest, o | "--threads" :: val :: rest, o =>
    match val.toNat? with
    | some n => if n == 0 then .error "--threads must be at least 1" else parseArgs rest { o with threads := n }
    | none => .error s!"expected natural number for --threads, got '{val}'"
  | a :: rest, o =>
    if a.startsWith "--exclude=" then
      let xs := ((a.drop "--exclude=".length).toString.splitOn ",").filter (!·.isEmpty)
      parseArgs rest { o with exclude := o.exclude ++ xs }
    else if a.startsWith "--threads=" then
      let val := (a.drop "--threads=".length).toString
      match val.toNat? with
      | some n => if n == 0 then .error "--threads must be at least 1" else parseArgs rest { o with threads := n }
      | none => .error s!"expected natural number for --threads, got '{val}'"
    else if a.startsWith "-j" && a.length > 2 then
      let val := (a.drop 2).toString
      match val.toNat? with
      | some n => if n == 0 then .error "-j must be at least 1" else parseArgs rest { o with threads := n }
      | none => .error s!"expected natural number for -j, got '{val}'"
    else if a.startsWith "-" then .error s!"unknown option '{a}'"
    else parseArgs rest { o with names := o.names ++ [a] }

def isPrimary (e : Entry) : Bool := match e.tier with | .primary => true | _ => false

/-- The entries an invocation selects, in registry order. -/
def select (entries : List Entry) (o : Options) : Except String (List Entry) := do
  for n in o.names ++ o.exclude do
    unless entries.any (·.name == n) do throw s!"no test entry named '{n}'"
  -- a tier that selects nothing is an error, not an empty passing run
  for p in o.tiers do
    unless entries.any (p ·.tier) do throw "a --tier selects no entry"
  let explicit := !o.names.isEmpty || !o.tiers.isEmpty
  let chosen (e : Entry) : Bool :=
    o.names.contains e.name || o.tiers.any (· e.tier) ||
    (o.includeIgnored && isPrimary e) ||
    (!explicit && o.includeIgnored) ||
    (!explicit && o.ignored && !isPrimary e) ||
    (!explicit && !o.ignored && !o.includeIgnored && isPrimary e)
  let out := entries.filter fun e => chosen e && !o.exclude.contains e.name
  if out.isEmpty then throw "nothing selected"
  return out

/-- Escape `%`, `\r`, and `\n` for GitHub Actions workflow commands (`::error::`). -/
def escapeGithubAnnotation (s : String) : String :=
  ((s.replace "%" "%25").replace "\r" "%0D").replace "\n" "%0A"

private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

private def truncateSingleLine (maxChars : Nat) (s : String) : String :=
  if s.length ≤ maxChars then s else (s.take maxChars).toString ++ "..."

/-- Pick the first meaningful failing line from captured stdout/stderr:
checks explicit failure markers first (so passing negative-control lines mentioning
`error` do not shadow a later `FAILED` / `× ` line), then general error/exception
markers, and finally the last non-empty line. -/
def firstFailureLineInOutput (output : String) : Option String :=
  let lines := (output.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (!·.isEmpty)
  let explicitFail (l : String) : Bool :=
    containsSubstr l "FAILED" || containsSubstr l "FAIL:" ||
    containsSubstr l "[FAIL]" || containsSubstr l "× "
  let errorMarker (l : String) : Bool :=
    containsSubstr l "uncaught" || containsSubstr l "exception" ||
    containsSubstr l "error:" || containsSubstr l "Error:" ||
    containsSubstr l "mismatch" || containsSubstr l "unexpected"
  match lines.find? explicitFail with
  | some l => some l
  | none =>
    match lines.find? errorMarker with
    | some l => some l
    | none => lines.getLast?

/-- Extract a concise one-line failure summary from a failing `ReportTree`. -/
def firstFailureSubline (entryName : String) (rep : LSpec.ReportTree) : String :=
  let raw := match rep.failures[0]? with
    | none => "failed"
    | some leaf =>
      let firstDetailLine :=
        ((leaf.result.details.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (!·.isEmpty)).head?
      if leaf.name == entryName then
        match firstFailureLineInOutput leaf.capturedOutput with
        | some l => l
        | none =>
          match firstDetailLine with
          | some d => d
          | none => if leaf.result.summary.isEmpty then "failed" else leaf.result.summary
      else
        let label := if leaf.path.isEmpty then leaf.name else "/".intercalate leaf.path.toList
        if !leaf.result.summary.isEmpty then s!"{label}: {leaf.result.summary}"
        else match firstDetailLine with
          | some d => s!"{label}: {d}"
          | none => label
  truncateSingleLine 300 raw

/-- Format a GitHub Actions `::error::` annotation for a failing `IxTests` entry. -/
def githubErrorAnnotation (entryName detail : String) : String :=
  s!"::error::[ixtests] {escapeGithubAnnotation entryName}: FAILED — {escapeGithubAnnotation detail}"

private def runSuiteTreeDetailed (entryName : String) (tree : LSpec.TestTree) (threads : Nat) :
    IO (UInt32 × Option String) := do
  let useColor := (← IO.getEnv "NO_COLOR").isNone
  let (report, summary) ← LSpec.runTree tree { threads }
  let body := LSpec.Processors.formatReport report useColor false
  unless body.isEmpty do
    IO.println body
  IO.println (LSpec.Processors.formatSummary report summary useColor)
  if summary.allPassed then
    return (0, none)
  else
    return (1, some (firstFailureSubline entryName report))

private def runEntryDetailed (getEnv : IO Lean.Environment) (threads : Nat) (e : Entry) :
    IO (UInt32 × Option String) := do
  match e.body with
  | .suite spec =>
    let tree ← spec.toTestTree e.name
    runSuiteTreeDetailed e.name tree threads
  | .suiteIO mkSpec =>
    let spec ← mkSpec
    let tree ← spec.toTestTree e.name
    runSuiteTreeDetailed e.name tree threads
  | .runner run => return (← run, none)
  | .env run => return (← run (← getEnv), none)

def runEntry (getEnv : IO Lean.Environment) (threads : Nat) (e : Entry) : IO UInt32 := do
  return (← runEntryDetailed getEnv threads e).1

/-- Convert an `Entry` into a `TestTree` so all selected entries can share a
    single bounded LSpec v3 `WorkerPool` when `threads > 1`. -/
private def entryToTestTree (getEnv : IO Lean.Environment) (e : Entry) : IO LSpec.TestTree := do
  match e.body with
  | .suite spec => spec.toTestTree e.name
  | .suiteIO mkSpec =>
    let spec ← mkSpec
    spec.toTestTree e.name
  | .runner run =>
    return .leaf e.name #[] fun _ => do
      let code ← run
      if code == 0 then return .pass
      else return .fail s!"exited with code {code}"
  | .env run =>
    return .leaf e.name #[] fun _ => do
      let env ← getEnv
      let code ← run env
      if code == 0 then return .pass
      else return .fail s!"exited with code {code}"

/-- Total duration across all leaves of a `ReportTree`. -/
private partial def reportTreeDuration : LSpec.ReportTree → Nat
  | .leaf r => r.durationMs
  | .group _ cs => cs.foldl (fun acc c => acc + reportTreeDuration c) 0

/-- Internal dispatch shared by `run`, `runScoped`, and `runManual`. -/
private def runEntries (entries : List Entry) (loadEnv : IO Lean.Environment)
    (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error msg => IO.eprintln s!"error: {msg}"; return 2
  if o.list then
    for e in entries do IO.println s!"{e.name}\t{e.tier.key}"
    return 0
  if let some p := o.listGate then
    for e in entries do
      if p e.tier then IO.println e.name
    return 0
  let selected ← match select entries o with
    | .ok s => pure s
    | .error msg => IO.eprintln s!"error: {msg}"; return 1
  -- Non-primary entries ran after the dispatcher's `get_env!`, which also
  -- set the Lean search path; keep the search path without the import.
  if selected.any (!isPrimary ·) then initLeanSearchPath
  let envMutex ← Std.Mutex.new (none : Option Lean.Environment)
  let getEnv : IO Lean.Environment :=
    envMutex.atomically do
      if let some env ← get then return env
      let env ← loadEnv
      set (some env)
      return env
  let ghActions := (← IO.getEnv "GITHUB_ACTIONS") == some "true"
  if o.threads > 1 && selected.length > 1 then
    -- Run ALL selected entries inside one shared bounded LSpec v3 WorkerPool!
    let mut children := Array.mkEmpty selected.length
    for e in selected do
      children := children.push (← entryToTestTree getEnv e)
    let combined : LSpec.TestTree := .group "" children
    let (report, summary) ← LSpec.runTree combined { threads := o.threads }
    let useColor := (← IO.getEnv "NO_COLOR").isNone
    let entryReports := match report with
      | .group _ cs => cs
      | other => #[other]
    let mut failed : Array String := #[]
    for h : i in [:selected.length] do
      let e := selected[i]
      let rep := entryReports.getD i (.group e.name #[])
      let s := rep.summarize
      let ms := reportTreeDuration rep
      if s.allPassed then
        IO.println s!"[ixtests] {e.name}: ok {ms} ms ({s.passed} tests)"
      else
        let rendered := LSpec.Processors.formatReport rep useColor false
        unless rendered.isEmpty do IO.eprintln rendered
        IO.println s!"[ixtests] {e.name}: FAILED ({s.failed} failed) {ms} ms"
        if ghActions then
          IO.println (githubErrorAnnotation e.name (firstFailureSubline e.name rep))
        failed := failed.push e.name
    IO.println s!"[ixtests] {selected.length - failed.size} of {selected.length} passed\
      {if failed.isEmpty then "" else s!"; failed: {", ".intercalate failed.toList}"} \
      ({summary.totalDurationMs} ms wall, threads={o.threads})"
    return if failed.isEmpty then 0 else 1
  let mut first : UInt32 := 0
  let mut failed : Array String := #[]
  for e in selected do
    let start ← IO.monoMsNow
    let (code, detail?) ← try runEntryDetailed getEnv o.threads e catch ex => do
      IO.eprintln s!"[ixtests] {e.name}: uncaught exception: {ex}"
      pure (1, some s!"uncaught exception: {ex}")
    let ms := (← IO.monoMsNow) - start
    if code == 0 then
      IO.println s!"[ixtests] {e.name}: ok {ms} ms"
    else
      IO.println s!"[ixtests] {e.name}: FAILED (exit {code}) {ms} ms"
      if ghActions then
        IO.println (githubErrorAnnotation e.name (detail?.getD s!"exit {code}"))
      failed := failed.push e.name
      if first == 0 then first := code
  IO.println s!"[ixtests] {selected.length - failed.size} of {selected.length} passed\
    {if failed.isEmpty then "" else s!"; failed: {", ".intercalate failed.toList}"}"
  return first

/-- Run selected entries for a binary that owns `ownedJobs` (and `primary` when
`hasPrimary`). Prepends its registry self-test at `selfTestTier`. -/
def runScoped (selfTestName : String) (selfTestTier : Tier)
    (hasPrimary : Bool) (ownedJobs : List CiJob)
    (registry : List Entry) (required : List (String × String))
    (loadEnv : IO Lean.Environment) (args : List String) : IO UInt32 :=
  runEntries (withSelfTestScoped selfTestName selfTestTier hasPrimary ownedJobs registry required)
    loadEnv args

/-- Run selected entries when one binary owns every `CiJob`. -/
def run (registry : List Entry) (required : List (String × String))
    (loadEnv : IO Lean.Environment) (args : List String) : IO UInt32 :=
  runScoped "ixtests-registry" .primary true CiJob.all registry required loadEnv args

/-- Run a manual-only benchmark/corpus binary (`IxManualTests`). With no
arguments, lists all available manual entries rather than failing on an empty
`primary` tier. -/
def runManual (registry : List Entry) (loadEnv : IO Lean.Environment)
    (args : List String) : IO UInt32 :=
  runEntries registry loadEnv (if args.isEmpty then ["--list"] else args)


/-! Selection, coverage, comment-stripping, and GitHub annotation self-tests (compiled LSpec suite). -/

private def demo : List Entry :=
  [.runner "a" .primary (pure 0), .runner "b" .primary (pure 0),
   .runner "x" (.ci .misc) (pure 0), .runner "x-y" (.ci .misc) (pure 0),
   .runner "g" (.ci .landingInitStdCli) (pure 0), .runner "m" (.manual "by hand") (pure 0)]

private def picks (args : List String) : List String :=
  match parseArgs args {} >>= select demo with
  | .ok es => es.map (·.name)
  | .error e => ["error: " ++ e]

private def sampleRunnerFailure : LSpec.ReportTree :=
  .leaf {
    name := "kernel-depth"
    path := #["kernel-depth"]
    tags := #[]
    result := LSpec.TestResult.fail "exited with code 1"
    durationMs := 12
    capturedOutput := "  control 1000000: aborted\n  walk-spine 16384: 900 ms (bound 500 ms)  FAILED\n"
  }

private def sampleSuiteFailure : LSpec.ReportTree :=
  .group "claim-policy" #[
    .leaf {
      name := "pass-case"
      path := #["claim-policy", "pass-case"]
      tags := #[]
      result := LSpec.TestResult.pass
      durationMs := 1
    },
    .leaf {
      name := "fail-case"
      path := #["claim-policy", "fail-case"]
      tags := #[]
      result := LSpec.TestResult.fail "expected true, got false"
      durationMs := 2
    }
  ]

/-- Compiled self-test suite for registry selection, coverage, comment-stripping,
and GitHub Actions failure annotation formatting (37 checks). -/
def selfTestSuite : LSpec.Spec := do
  LSpec.describe "selection" do
    itBool "no args selects primary entries" (picks [] == ["a", "b"])
    itBool "single primary name" (picks ["b"] == ["b"])
    -- exact names: `x` no longer selects `x-y`
    itBool "exact name x does not select x-y" (picks ["x"] == ["x"])
    itBool "--ignored with explicit name" (picks ["--ignored", "x"] == ["x"])
    itBool "named landing entry" (picks ["g"] == ["g"])
    itBool "--ignored selects all non-primary" (picks ["--ignored"] == ["x", "x-y", "g", "m"])
    itBool "--ignored with --exclude=m" (picks ["--ignored", "--exclude=m"] == ["x", "x-y", "g"])
    itBool "--include-ignored selects all entries" (picks ["--include-ignored"] == ["a", "b", "x", "x-y", "g", "m"])
    itBool "--include-ignored with explicit name" (picks ["--include-ignored", "g"] == ["a", "b", "g"])
    itBool "--tier ci:misc" (picks ["--tier", "ci:misc"] == ["x", "x-y"])
    itBool "--ignored --tier landing a" (picks ["--ignored", "--tier", "landing", "a"] == ["a", "g"])
    itBool "unknown entry name errors" (picks ["nope"] == ["error: no test entry named 'nope'"])
    itBool "unknown ci:nope tier errors"
      (picks ["--tier", "ci:nope"] == ["error: unknown tier 'ci:nope' (primary, landing, manual, ci:<job>)"])
    itBool "unknown ci:tc tier errors"
      (picks ["--tier", "ci:tc"] == ["error: unknown tier 'ci:tc' (primary, landing, manual, ci:<job>)"])
    itBool "empty --tier errors"
      (picks ["--tier", "ci:compiler-closures"] == ["error: a --tier selects no entry"])
    itBool "all entries excluded errors"
      (picks ["--ignored", "--exclude=x,x-y,g,m"] == ["error: nothing selected"])

  LSpec.describe "problems, coverage, mutation, and required" do
    itBool "problems counts missing jobs and workflows"
      ((problems demo [("w", "--tier ci:misc")]).length == CiJob.all.length - 2 + (CiJob.all.length - 1))
    itBool "coverageProblems accepts valid required entries"
      (coverageProblems demo [("a", "primary"), ("x", "ci:misc")] == [])
    itBool "coverageProblems flags missing required entry"
      (coverageProblems demo [("missing", "ci:misc")] == ["required entry missing is registered 0 times"])
    itBool "coverageProblems flags duplicate required entry"
      (coverageProblems (demo ++ demo) [("a", "primary")] == ["required entry a is registered 2 times"])
    itBool "coverageProblems flags wrong tier"
      (coverageProblems demo [("g", "ci:compiler-closures")] ==
        ["required entry g runs in ci:landing-initstd-cli, expected ci:compiler-closures"])
    itBool "removing required entry fails coverageProblems"
      ((coverageProblems (demo.filter (·.name != "x")) [("x", "ci:misc")]) ==
        ["required entry x is registered 0 times"])
    itBool "moving required entry to manual fails coverageProblems"
      ((coverageProblems (demo.map fun e => if e.name == "x" then { e with tier := .manual "x" } else e)
        [("x", "ci:misc")]) == ["required entry x runs in manual, expected ci:misc"])
    itBool "mutationProblems accepts valid required entries"
      (mutationProblems demo [("a", "primary"), ("x", "ci:misc")] == [])
    itBool "requiredProblems on empty list flags every CI tier"
      ((requiredProblems []).length == ciTierKeys.length)
    itBool "requiredProblems accepts complete CI tier list"
      (requiredProblems (ciTierKeys.map ("a", ·)) == [])
    itBool "requiredProblems rejects manual tier"
      (requiredProblems (("m", "manual") :: ciTierKeys.map ("a", ·)) ==
        ["required entry m names manual, which is not a tier that runs in CI"])

  LSpec.describe "YAML comment stripping and workflow prefix isolation" do
    itBool "stripComment strips leading comment"
      (stripComment "  # run: lake test -- --tier ci:misc" == "  ")
    itBool "stripComment strips trailing comment"
      (stripComment "run: lake test -- --tier ci:misc  # the misc tier" ==
        "run: lake test -- --tier ci:misc  ")
    itBool "stripComment keeps # inside word"
      (stripComment "echo a#b" == "echo a#b")
    itBool "commented workflow lines do not satisfy CI jobs"
      ((problems demo [("w", "#--tier ci:misc\n  # --tier ci:landing-initstd-cli")]).length ==
        CiJob.all.length - 2 + CiJob.all.length)
    itBool "longer ci key prefix does not match shorter job"
      ((problems demo [("w", "--tier ci:misc-extra")]).contains "no workflow runs '--tier ci:misc'")

  LSpec.describe "GitHub Actions annotations and failure sublines" do
    itBool "escapeGithubAnnotation escapes %, CR, LF"
      (escapeGithubAnnotation "100% ok\r\nline2" == "100%25 ok%0D%0Aline2")
    itBool "githubErrorAnnotation formats ::error:: line"
      (githubErrorAnnotation "kernel-depth" "nested0 32000: 1500 ms (bound 1000 ms)  FAILED" ==
        "::error::[ixtests] kernel-depth: FAILED — nested0 32000: 1500 ms (bound 1000 ms)  FAILED")
    itBool "firstFailureLineInOutput prefers explicit FAILED marker over earlier error text"
      (firstFailureLineInOutput
        "  delta 150000: declined: internal error: fuel exhausted\n  nested0 32000: slow in 1500 ms (bound 1000 ms)  FAILED\nkernel-depth: 1 cases failed" ==
        some "nested0 32000: slow in 1500 ms (bound 1000 ms)  FAILED")
    itBool "firstFailureSubline extracts captured runner failure line"
      (firstFailureSubline "kernel-depth" sampleRunnerFailure ==
        "walk-spine 16384: 900 ms (bound 500 ms)  FAILED")
    itBool "firstFailureSubline extracts nested suite leaf failure"
      (firstFailureSubline "claim-policy" sampleSuiteFailure ==
        "claim-policy/fail-case: expected true, got false")

end Tests.Registry
