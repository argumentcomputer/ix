module
public import Cli
public import Ix.Common
public import Ix.CompileM
public import Ix.ModeCheck
public import Ix.RoleBinding.Compile
public import Ix.CompileCertified
public import Ix.Meta
public import Ix.TracingTexray
public import Ix.Benchmark.Results
public import Ix.Cli.ConstsFile
public import Ix.Cli.ValidateCmd
public import Ix.Compile.Equations
public import Ix.Compile.CircuitContract
public import Ix.Compile.CircuitContract.IxonMeta
public import Ix.SemanticContract
public import Ix.Cli.KernelLimits
import Std.Internal.UV.System

/-! `ix compile`: compile a Lean source file to an Ixon `.ixe` artifact using
the certified Lean compiler (`Ix.Cert.compileReport`). -/

public section

open System (FilePath)
open Ix.EnvScope
open Ix.Cli (rootCausesFirst rootOf statusOf)

private def defaultOutPathFor (pathStr : String) : String :=
  let path := FilePath.mk pathStr
  let stem := path.fileStem.getD (path.fileName.getD pathStr)
  stem.toLower ++ ".ixe"

/-- The report describes this invocation's published envelope. An abort
never opens a possibly pre-existing output file. The supported headers are
one byte; checked object/claim versions are independent of this value. -/
def Ix.Cli.publishedEnvelopeVersion (published : Bool) (path : FilePath) : IO (Option Nat) := do
  unless published do return none
  let file ← IO.FS.Handle.mk path .read
  let header ← file.read 1
  match (header[0]? : Option UInt8) with
  | some 0xE4 => return some 4
  | some 0xE5 => return some 5
  | _ => throw <| IO.userError s!"compile report: invalid published envelope header in {path}"

/-- Close `constList` over the companion declarations (`checkDecl`, `uniqueThm`, optional
`compThm`) of every `@[circuit_guess]` / `checked def` subject in `constList`, re-running
`collectSelectedDepsWith` until fixpoint without mutating any `ConstantInfo`. -/
private def closeCircuitGuesses (env : Lean.Environment)
    (constList : List (Lean.Name × Lean.ConstantInfo)) :
    List (Lean.Name × Lean.ConstantInfo) × Nat :=
  let regSize := (Ix.Compile.CircuitContract.circuitAttrExtension.getState env).size
  if regSize == 0 then
    (constList, 0)
  else
    let present0 : Std.HashSet Lean.Name := constList.foldl (init := {}) fun s (n, _) => s.insert n
    let extra0 := Ix.Compile.CircuitContract.guessCompanionNames env present0
    if extra0.isEmpty then
      (constList, 0)
    else
      let units := unitIndex env.constants
      let next0 := collectSelectedDepsWith env units (constList.map (·.1) ++ extra0.toList)
      go units regSize next0 extra0.size
where
  go (units : UnitIndex) : Nat → List (Lean.Name × Lean.ConstantInfo) → Nat →
      List (Lean.Name × Lean.ConstantInfo) × Nat
    | 0, cur, added => (cur, added)
    | fuel + 1, cur, added =>
      let present : Std.HashSet Lean.Name := cur.foldl (init := {}) fun s (n, _) => s.insert n
      let extra := Ix.Compile.CircuitContract.guessCompanionNames env present
      if extra.isEmpty then
        (cur, added)
      else
        let seeds := cur.map (·.1) ++ extra.toList
        let next := collectSelectedDepsWith env units seeds
        go units fuel next (added + extra.size)

/-- The compile, on the thread `runCompileCmd` sized for it. `--workers` is the compiler's
worker count (default 32) and, given, also the bound on the tasks of the typing entry's phase
B, whose limits are `settings`. -/
def compileWith (p : Cli.Parsed) (settings : Ix.Kernel.Host.Resolved) : IO UInt32 := do
  -- Keep the environment-variable interface for scripts, while giving the
  -- CLI an ordinary discoverable switch.
  if p.hasFlag "verbose" then
    Std.Internal.UV.System.osSetenv "IX_VERBOSE" "1"
  let workers := match settings.source .workers, settings.limits.workers with
    | .flag, some n => n
    | _, _ => 32
  let decline (e : String) : IO (Option UInt32) := do
    let some r := Ix.Kernel.Host.limitOfText e | return none
    IO.eprintln s!"[compile] {Ix.Kernel.Host.declineMessage settings r}"
    return some Ix.Kernel.Host.exitDeclined

  let some path := p.positionalArg? "path"
    | p.printError "error: must specify <path> to a Lean source file"
      return 1
  let pathStr := path.as! String
  let outPath : String :=
    (p.flag? "out").map (·.as! String) |>.getD (defaultOutPathFor pathStr)

  -- Reuse existing imports when retrying the Ix compiler. The frontend still
  -- elaborates the input file; only Lake's dependency build/cache step is skipped.
  unless p.hasFlag "no-build" do
    buildFile pathStr
  let fe ← getFileEnvCore pathStr
  let leanEnv := fe.env

  println! "Running Ix compiler on {pathStr}"

  -- Build the exclusion set from `--exclude` (comma-separated) +
  -- `--exclude-file` (one per line). Names in this set are stripped
  -- from the seed list before transitive closure; if no other seed
  -- references them, they don't make it into the compiled env. Note
  -- the exclusion only affects the SEED set, not the closure — a
  -- referenced excluded name still gets pulled in via deps.
  let excludeSet : Std.HashSet Lean.Name ← do
    let mut s : Std.HashSet Lean.Name := {}
    if let some flag := p.flag? "exclude" then
      for n in parsePrefixes (flag.as! String) do s := s.insert n
    if let some flag := p.flag? "exclude-file" then
      -- Shared names-file grammar (Ix.Cli.ConstsFile); names resolve here
      -- via `toName` like the `--exclude` comma-list.
      for n in ← Ix.Cli.ConstsFile.read (flag.as! String) do
        s := s.insert n.toName
    pure s
  if !excludeSet.isEmpty then
    IO.println s!"[compile] exclude: {excludeSet.size} name(s) will be dropped from seed set"

  -- Optional `--module Foo.Bar,Baz` filter. Filters by the SOURCE MODULE
  -- a constant came from (via `Lean.Environment.getModuleIdxFor?` +
  -- `allImportedModuleNames`), not by the constant's own name. This
  -- catches consts whose name doesn't carry the namespace prefix —
  -- e.g. macro-emitted decls like `good_def basicDef : Type := Prop`
  -- inside `namespace Tests.Ix.Kernel.TutorialDefs` that register
  -- under bare `basicDef`. The module that elaborated them is
  -- `Tests.Ix.Kernel.TutorialDefs`, so the prefix still matches.
  -- Seeds pass through `collectSelectedDeps` (a selected input's closure:
  -- recursors, whole logical units and checker support included), as do
  -- `--consts` and `--exclude` seeds.
  -- Flag name is `--module` (not `--ns`) because the match is against
  -- the source module name, not the decl's own namespace.
  -- `--consts` / `--consts-file`: seed by EXACT constant name, transitive
  -- deps via `collectSelectedDeps` — a closure-only env (e.g. one benchmark constant
  -- + deps) instead of the whole import env. Resolution tries `String.toName`
  -- first, then a displayed-form scan so `_private`/numeric components
  -- round-trip. Mutually exclusive with `--module`; `--exclude` doesn't
  -- apply (the seed list is already explicit).
  let constsSeeds ← Ix.Cli.ConstsFile.gather p
  if !constsSeeds.isEmpty && (p.flag? "module").isSome then
    p.printError "error: --consts/--consts-file and --module are mutually exclusive"
    return 1
  -- With each list, whether it is the whole import environment (the default
  -- scope, as `compile-lean` without `--local`), whose compile publishes every
  -- role: that compile prefetches every role's certificates. With them, the
  -- constants the compile selected (the roots of the word-equation walk).
  let (constList, wholeEnv, roots) ←
    if p.hasFlag "local" then do
      if !constsSeeds.isEmpty || (p.flag? "module").isSome || !excludeSet.isEmpty then
        p.printError "error: --local excludes --consts/--consts-file, --module and --exclude"
        return 1
      let closed := localConstList fe
      IO.println s!"[compile] local: {closed.length} constants (the file's own and their dependencies)"
      let own := leanEnv.constants.toList.filterMap fun (n, _) =>
        if (leanEnv.getModuleIdxFor? n).isNone then some n else none
      pure (closed, false, own)
    else if !constsSeeds.isEmpty then do
      let mut seeds : List Lean.Name := []
      let mut missing : List String := []
      -- Displayed-form fallback, built at most once: a fresh
      -- `constants.toList.find?` scan per missing name is O(names × env),
      -- seconds of allocation per name at mathlib scale.
      let mut byDisplayed : Option (Std.HashMap String Lean.Name) := none
      for n in constsSeeds do
        let name := n.toName
        if leanEnv.constants.contains name then
          seeds := name :: seeds
        else
          let map := byDisplayed.getD <| .ofList <|
            leanEnv.constants.toList.map fun (m, _) => (toString m, m)
          byDisplayed := some map
          match map.get? n with
          | some m => seeds := m :: seeds
          | none => missing := n :: missing
      if !missing.isEmpty then
        p.printError s!"error: no constant(s) named {missing} in the environment"
        return 1
      IO.println s!"[compile] consts: {seeds.length} seed constant(s)"
      let closed := collectSelectedDeps leanEnv seeds
      IO.println s!"[compile] consts: {closed.length} constants after transitive-dep closure"
      pure (closed, false, seeds)
    else match p.flag? "module" with
    | none =>
      if excludeSet.isEmpty then
        let whole ← defaultConstList fe pathStr
        pure (whole, true, whole.map (·.1))
      else
        -- Exclusion applies on top of the default scope (full env for classic
        -- files, module-visible closure for module-mode files).
        let base ← defaultConstList fe pathStr
        let seeds := base.filterMap fun (n, _) =>
          if excludeSet.contains n then none else some n
        IO.println s!"[compile] exclude applied: {seeds.length} seed constants"
        pure (collectSelectedDeps leanEnv seeds, false, seeds)
    | some flag =>
      let raw := flag.as! String
      let prefixes := parsePrefixes raw
      if prefixes.isEmpty then
        IO.println s!"[compile] warning: --module '{raw}' parsed to empty list; compiling full env"
        pure (leanEnv.constants.toList, true, leanEnv.constants.toList.map (·.1))
      else
        let moduleNames := leanEnv.allImportedModuleNames
        let seeds := leanEnv.constants.toList.filterMap fun (n, _) =>
          if excludeSet.contains n then none
          else match leanEnv.getModuleIdxFor? n with
          | none => none  -- locally-elaborated, no module — drop under `--ns`
          | some idx =>
            let mod := moduleNames[idx.toNat]!
            if prefixes.any (·.isPrefixOf mod) then some n else none
        IO.println s!"[compile] filter: {prefixes.length} module-prefix(es), {seeds.length} seed constants"
        let closed := collectSelectedDeps leanEnv seeds
        IO.println s!"[compile] filter: {closed.length} constants after transitive-dep closure"
        pure (closed, false, seeds)

  -- Unfolding theorems (`Ix.Compile.Equations`) and stored word equations
  -- (`Ix.Compile.WordEquations`). On by default for a selected closure
  -- (`--consts`, `--consts-file`, `--local`, `--module`); a whole environment
  -- gets them only with `--equations` (the cost there is not measured).
  -- `--no-equations` and `--no-word-equations` turn them off.
  for (on, off) in [("equations", "no-equations"), ("word-equations", "no-word-equations")] do
    if p.hasFlag on && p.hasFlag off then
      p.printError s!"error: --{on} and --{off} contradict each other"
      return 1
  let selected := p.hasFlag "local" || !constsSeeds.isEmpty || ((p.flag? "module").isSome && !wholeEnv)
  let equations := p.hasFlag "equations" || (selected && !p.hasFlag "no-equations")
  if (p.flag? "equations-out").isSome && !equations then
    p.printError "error: --equations-out needs equations (the default for a selected closure, or --equations)"
    return 1
  if p.hasFlag "word-equations" && !equations then
    p.printError "error: --word-equations needs equations (the default for a selected closure, or --equations)"
    return 1
  let wantCircuitSchedule := (p.flag? "circuit-schedule-out").isSome
  let wantCircuitGuesses := (p.flag? "circuit-guesses-out").isSome
  let hasRegisteredCircuitAttrs :=
    (Ix.Compile.CircuitContract.circuitAttrExtension.getState leanEnv).size > 0
  let includeCircuitGuesses :=
    wantCircuitSchedule || wantCircuitGuesses || hasRegisteredCircuitAttrs
  let (constList, guessWordRoots) ← if includeCircuitGuesses then do
      let (closed, added) := closeCircuitGuesses leanEnv constList
      if added > 0 then
        IO.println s!"[compile] circuit-guesses: added {added} companion declaration(s); {closed.length} constants"
      let present : Std.HashSet Lean.Name := closed.foldl (init := {}) fun s (n, _) => s.insert n
      let checkers := Ix.Compile.CircuitContract.guessCheckerNames leanEnv present
      pure (closed, checkers.toList)
    else pure (constList, [])

  let (leanEnv, constList, unfoldings) ← if equations then do
      let (env, closed, found, failed) ←
        Ix.Compile.Equations.close leanEnv (constList.map (·.1))
          (words := !p.hasFlag "no-word-equations") (roots := roots ++ guessWordRoots)
      let (closed, postAdded) :=
        if includeCircuitGuesses then closeCircuitGuesses env closed else (closed, 0)
      if postAdded > 0 then
        IO.println s!"[compile] circuit-guesses (post-equations): added {postAdded} companion declaration(s); {closed.length} constants"
      IO.println s!"[compile] equations: {found.size} unfolding theorem(s), {failed.size} failure(s); {closed.length} constants"
      let sidecar := (p.flag? "equations-out").map (·.as! String)
        |>.getD (outPath ++ ".equations.json")
      let theorems := Ix.Compile.Equations.theorems (closed.map (·.1))
      IO.FS.writeFile sidecar
        ((Ix.Compile.Equations.toJson found theorems failed).pretty ++ "\n")
      pure (env, closed, found.toList.map fun a => (a.definition, a.equation))
    else pure (leanEnv, constList, [])

  let totalConsts := constList.length
  println! "Total constants: {totalConsts}"

  -- Window the tree-RSS sampler around the compile so the row's peak-rss
  -- is the compile step's own high-water (the loaded Lean env is still in
  -- the baseline — RSS is absolute).
  let benched := (p.flag? "json").isSome
  if benched then
    TracingTexray.startSampler
    TracingTexray.resetPeakTreeRss

  -- Keep the raw compile private until its actual support, evidence and
  -- binding are generated. Publication is atomic after final serialization.
  let allowPartial := p.hasFlag "allow-partial"
  let strictAnon := p.hasFlag "anon"
  let start ← IO.monoMsNow
  let verbose := (← IO.getEnv "IX_VERBOSE").isSome || (← IO.getEnv "IX_COMPILE_DBG").isSome
  let log (s : String) : IO Unit := if verbose then IO.eprintln s!"[compile] {s}" else pure ()
  -- The certified compile, finalized as `ix compile-lean` finalizes it
  -- (`Ix.CompileM.compileAndFinalize`: `Ix.Cert.compileReport` on the canonical
  -- input, then the support, certificates and binding, the finalized artifact
  -- checked again), with the names stripped under `--anon`, the certificates
  -- prefetched for a whole-environment compile (`wholeEnv`); published
  -- atomically below.
  let strip (artifact : Ixon.Env) : Ixon.Env := if strictAnon then { artifact with
    named := {}, names := {}, comms := {}, addrToName := {} } else artifact
  let (out, finalization) ← match ← Ix.CompileM.compileAndFinalize leanEnv constList workers
      allowPartial log (strip := strip) (prefetch := wholeEnv)
      (modeCheck := fun ixe => Ix.ModeCheck.checkArtifact ixe settings.limits unfoldings)
      (limits := settings.limits) with
    | .ok r => pure r
    | .error e =>
      match ← decline e with
      | some code => return code
      | none => throw (IO.userError s!"compile refused: {e}")
  let status := statusOf out.env out.failures.toMap
  let status ← match finalization with
    | .refused => pure status
    | .failed e =>
      match ← decline e with
      | some code => return code
      | none => throw (IO.userError e)
    | .done artifact bytes =>
      if out.annotated then
        IO.println "[compile] mode checking: accepted by IxCK.Resource.check, which is uncertified \
          (nothing proves it sound)"
      let hasCircuitAttrs :=
        (Ix.Compile.CircuitContract.circuitAttrExtension.getState leanEnv).size > 0
      let nameToRawAddr : Std.HashMap Lean.Name Address :=
        if hasCircuitAttrs || wantCircuitSchedule || wantCircuitGuesses then
          out.env.named.fold (init := {}) fun m k named =>
            m.insert (Ix.SemanticContract.toLeanName k) named.addr
        else {}
      let finalBytes ← if hasCircuitAttrs then do
          match Ix.Compile.CircuitContract.exportCircuitMetaChecked leanEnv nameToRawAddr
              (includeNames := !strictAnon) with
          | .error e => throw (IO.userError s!"circuit metadata export failed: {e}")
          | .ok none => pure bytes
          | .ok (some cm) =>
            let embedded ← match Ixon.appendCircuitMetaSection bytes cm with
              | .ok b => pure b
              | .error e => throw (IO.userError s!"circuit metadata serialization failed: {e}")
            IO.println s!"[compile] circuit-meta: embedded §7 binary metadata ({cm.byAddress.size} fn schedule(s), {cm.guesses.size} guess(es), +{embedded.size - bytes.size} B)"
            pure embedded
        else pure bytes
      Ix.RoleBinding.Compile.writeAtomic (FilePath.mk outPath) finalBytes
      let nameToAddr : Std.HashMap Lean.Name String :=
        if wantCircuitSchedule || wantCircuitGuesses then
          nameToRawAddr.fold (init := {}) fun m k addr =>
            m.insert k (toString addr)
        else {}
      if let some schedPath := (p.flag? "circuit-schedule-out").map (·.as! String) then
        let schedJson ← match Ix.Compile.CircuitContract.exportScheduleJsonChecked leanEnv nameToAddr with
          | .ok j => pure j
          | .error e => throw (IO.userError s!"circuit-schedule export failed: {e}")
        IO.FS.writeFile schedPath (schedJson.pretty ++ "\n")
      if let some guessesPath := (p.flag? "circuit-guesses-out").map (·.as! String) then
        let guessRoots : List Lean.Name :=
          if !constsSeeds.isEmpty then
            roots.reverse
          else
            let lookupEnv := leanEnv.setExporting false
            let defRoots := roots.filter fun n =>
              (unitAuxOwner? leanEnv.constants n).isNone &&
              match lookupEnv.find? n with
              | some (.defnInfo d) => d.safety == .safe
              | _ => false
            let chosen := if defRoots.isEmpty then roots else defRoots
            (chosen.toArray.qsort fun a b => a.toString < b.toString).toList
        let guessesJson ← match Ix.Compile.CircuitContract.emitK1HintsWithGuessesJson
            leanEnv nameToAddr guessRoots pathStr with
          | .ok j => pure j
          | .error e => throw (IO.userError s!"circuit-guesses export failed: {e}")
        IO.FS.writeFile guessesPath (guessesJson.pretty ++ "\n")
      pure { status with
        bytes := finalBytes.size.toUInt64
        named := artifact.named.size.toUInt64
        uniqueAnon := artifact.consts.size.toUInt64
        root := rootOf artifact }
  let size := status.bytes.toNat
  let elapsed := (← IO.monoMsNow) - start

  let ungroundedCount := status.ungrounded.size
  -- Fail-closed default: a requested compilation failure leaves the output
  -- path untouched when `!allowPartial`; it is neither created nor replaced.
  let failClosed := !allowPartial && ungroundedCount > 0

  -- `--report`: machine-readable compile status, written on success,
  -- fail-closed abort, and partial publish alike.
  if let some flag := p.flag? "report" then
    let envelopeVersion ← Ix.Cli.publishedEnvelopeVersion (!failClosed) (FilePath.mk outPath)
    let flagStr (name : String) : Lean.Json :=
      (p.flag? name).map (Lean.Json.str <| ·.as! String) |>.getD Lean.Json.null
    let report := Lean.Json.mkObj
      [ ("schemaVersion", Lean.toJson (2 : Nat))
      , ("ixVersion", Lean.Json.str Ix.versionString)
      , ("leanToolchain", Lean.Json.str Lean.versionString)
      , ("ixeFormatVersion", Lean.toJson envelopeVersion)
      , ("input", Lean.Json.str pathStr)
      , ("output", Lean.Json.str outPath)
      , ("seeds", Lean.Json.mkObj
          [ ("consts", flagStr "consts")
          , ("constsFile", flagStr "consts-file")
          , ("module", flagStr "module")
          , ("exclude", flagStr "exclude")
          , ("excludeFile", flagStr "exclude-file")
          , ("equations", Lean.toJson equations) ])
      , ("requested", Lean.toJson totalConsts)
      , ("named", Lean.toJson status.named.toNat)
      , ("uniqueAnon", Lean.toJson status.uniqueAnon.toNat)
      , ("ungroundedCount", Lean.toJson ungroundedCount)
      , ("ungrounded", Lean.Json.arr <| status.ungrounded.map fun (n, r) =>
          Lean.Json.mkObj
            [("name", Lean.Json.str n), ("reason", Lean.Json.str r)])
      , ("root", Lean.Json.str status.root)
      , ("allowPartial", Lean.toJson allowPartial)
      , ("written", Lean.toJson (!failClosed))
      , ("bytes", Lean.toJson size)
      , ("elapsedMs", Lean.toJson elapsed) ]
    IO.FS.writeFile (flag.as! String) (report.pretty ++ "\n")

  if ungroundedCount > 0 then
    let stream ← if failClosed then IO.getStderr else IO.getStdout
    let verdict := if failClosed then
      s!"error: {ungroundedCount} requested constant(s) failed to compile; \
nothing written to {outPath} (use --allow-partial to serialize the \
grounded subset)"
    else
      s!"PARTIAL: {ungroundedCount} requested constant(s) failed to compile; \
serialized the grounded subset ({status.named} named, \
{status.uniqueAnon} unique constants)"
    stream.putStrLn verdict
    for (n, r) in (rootCausesFirst status.ungrounded.toList).take 10 do
      stream.putStrLn s!"  [ungrounded] {n}: {(r.replace "\n" " ").take 200}"
    if ungroundedCount > 10 then
      stream.putStrLn s!"  … and {ungroundedCount - 10} more (see --report for the full list)"
    if failClosed then
      return 1

  println! "Compiled and wrote {fmtBytes size} env to {outPath} in {elapsed.formatMs}"
  IO.println s!"##benchmark## {elapsed} {size} {totalConsts}"
  if let some flag := p.flag? "json" then
    let key := (p.flag? "json-name").map (·.as! String)
      |>.getD ((FilePath.mk pathStr).fileStem.getD "env")
    let secs := elapsed.toFloat / 1000.0
    let tput := if elapsed > 0
      then totalConsts.toFloat * 1000.0 / elapsed.toFloat else 0.0
    let peakRss ← TracingTexray.peakTreeRssBytes
    Ix.Benchmark.Results.writeRow (flag.as! String) key "ok"
      [ ("compile-time", Ix.Benchmark.Results.jsonRound 3 secs)
      , ("file-size", Lean.toJson size)
      , ("constants", Lean.toJson totalConsts)
      , ("throughput", Ix.Benchmark.Results.jsonRound 2 tput)
      , ("peak-rss", Lean.toJson peakRss) ]
  return 0

/-- `ix compile`: the kernel's limits resolved over `Ix.Typing.typingLimits` (a malformed one
is a usage error, exit 2) and printed when not at their defaults; the threads sized from them
before any task (`KernelLimits.prepareThreads`; a run that cannot fit the address-space limit
exits 2); then the whole compile, its typing included, on a thread of that size. A decline of
the typing by a limit exits 6. -/
def runCompileCmd (p : Cli.Parsed) : IO UInt32 := do
  let settings ← match ← Ix.Cli.KernelLimits.resolveCli Ix.Typing.typingLimits p with
    | .ok s => pure s
    | .error e => IO.eprintln s!"[compile] {e}"; return 2
  if let some h := Ix.Kernel.Host.header settings then IO.eprintln s!"[compile] {h}"
  if let some why ← Ix.Cli.KernelLimits.prepareThreads settings then
    IO.eprintln s!"[compile] {why}"; return 2
  Ix.Cli.KernelLimits.onKernelThread (compileWith p settings)

def compileCmd : Cli.Cmd := `[Cli|
  compile VIA runCompileCmd;
  "Compile a Lean file to Ixon with the certified compiler (`Ix.Cert.compileReport`, as `ix compile-lean`)"

  FLAGS:
    v, verbose;               "Print compiler phase timings, scheduler progress, and serialization progress. Equivalent to IX_VERBOSE=1."
    workers        : String; "Worker count for the certified compiler's parallel phases (default 32); given, also the bound on the tasks of the typing entry's phase B (else IX_KERNEL_WORKERS, else unbounded). A positive whole number."
    "max-records" : String; "Typing kernel limit: records (else IX_KERNEL_MAX_RECORDS; default 4194304)"
    "max-blobs" : String; "Typing kernel limit: blobs (else IX_KERNEL_MAX_BLOBS; default 4194304)"
    "max-total-bytes" : String; "Typing kernel limit: payload bytes of records and blobs (else IX_KERNEL_MAX_TOTAL_BYTES; default 17179869184)"
    "max-record-bytes" : String; "Typing kernel limit: one record's payload bytes (else IX_KERNEL_MAX_RECORD_BYTES; default 268435456)"
    "max-record-univ-nodes" : String; "Typing kernel limit: one record's universe nodes, expanded (else IX_KERNEL_MAX_RECORD_UNIV_NODES; default 67108864)"
    "max-depth" : String; "Typing kernel limit: how deep a record nests (else IX_KERNEL_MAX_DEPTH; default 16384); the threads get 16 KiB of stack per level, at least 256 MiB. A decline by any of these exits 6"
    "level-budget" : String; "Typing kernel limit: work budget per one-directional universe-level comparison (else IX_KERNEL_LEVEL_BUDGET; default 65536)"
    "no-build";               "Skip the Lake build/cache step and reuse existing import artifacts. The input file is still elaborated. The caller must ensure all imports are built and up to date."
    out            : String; "Output path for serialized Ixon.Env bytes; defaults to the lowercased input file stem with `.ixe` (e.g. CompileMathlib.lean -> compilemathlib.ixe)"
    consts         : String; "Comma-separated EXACT constant names to compile (transitive deps pulled in automatically) instead of the whole import env — e.g. `Nat.add_comm`. Same flag/shape as `ix check --consts`. Mutually exclusive with --module; --exclude does not apply."
    "consts-file"  : String; "Additionally read seed constant names from a file (one per line; `#` comments and blank lines ignored). Unions with --consts."
    "local" ;               "Compile only the constants the input file itself declares, with their transitive dependencies, instead of the whole import env. Mutually exclusive with --consts, --consts-file, --module and --exclude."
    module         : String; "Comma-separated module-name prefixes to filter on (e.g. 'Tests.Ix.Kernel.TutorialDefs,Tests.Ix.Kernel.NatReduction'). Match is against the SOURCE MODULE a constant came from (via `Lean.Environment.getModuleIdxFor?`), not the constant's own name — so macro-emitted decls that register under unqualified names still get caught when their host module's name matches. Transitive deps are pulled in automatically."
    exclude        : String; "Comma-separated exact Lean.Name(s) to strip from the seed set. Excluded names that are still referenced by another seed will reappear via the transitive-dep closure."
    "exclude-file" : String; "Path to a file with one Lean.Name per line to strip from the seed set. Same semantics as --exclude; same line format as `ix check --consts-file`."
    json           : String; "Write the compile's benchmark results row (compile-time, file-size, constants, throughput) to this path, merging into any existing rows object."
    "json-name"    : String; "Row key for the --json row (default: the input file's stem, e.g. `CompileInitStd`)"
    "allow-partial" ;        "Allow writing the successfully compiled subset despite requested compilation failures. Without this flag, those failures cause a nonzero exit and leave the output path untouched."
    anon           ;         "Strict-anonymous output: clear §4 names, §5 metadata, and §6 commitments (after hint finalization, so §3 anon hints survive). The env root is unchanged — it covers §2 only. Default keeps names: they are harmless to catalog semantics and valuable for fidelity/debugging."
    report         : String; "Write a machine-readable JSON compile report (versions, seed spec, requested/named/unique-anon/ungrounded counts, full ungrounded list, canonical consts merkle root, bytes, elapsed ms) to this path — written on success, fail-closed abort, and partial publish alike."
    equations      ;         "Realize the unfolding theorem (`f.eq_def`) of every recursive definition the closure reaches, library definitions included; compile each theorem with its dependencies, to a fixed point, and write the definition/theorem associations to --equations-out. The default for a selected closure (--consts, --consts-file, --local, --module); a whole-environment compile realizes none unless given this flag, since the cost on a whole environment is not measured."
    "no-equations" ;         "Realize no unfolding theorem and add no word equation (the selected closure as it is; no --equations-out)."
    "word-equations" ;       "Add the stored equation of every fixed-width word operation (`UInt8`…`UInt64`) the compile's roots reach (a dependency walk over the values of definitions and opaques and the rules of recursors that enters no declaration type, no theorem and no word operation; `Ix.Compile.WordEquations`), with the bridges it mentions, as seeds, and name each, with its operation, in the output's `theorems` list. On wherever the equations are; the flag says so explicitly."
    "no-word-equations" ;    "Keep the unfolding theorems but add no word equation."
    "equations-out" : String; "Path for the equations output (JSON, format `ix/compile-equations/2`: `equations` [{definition, equation}] sorted by definition, `theorems` [{kind, subject, theorem}] sorted by subject (kind `word`: a word operation and its stored equation), `failures` [{definition, message}]); defaults to <out>.equations.json."
    "circuit-schedule-out" : String; "Path for the address-keyed CircuitSchedule sidecar JSON (`ixcc/circuit-schedule/1`) exported from `open scoped Ix.Circuit` annotations without mutating Ixon addresses."
    "circuit-guesses-out"  : String; "Path for the address-keyed Tier-2 guess hints sidecar JSON (`ixcc/k1-equations/1`) exported from `open scoped Ix.Circuit` (`@[circuit_guess]` / `checked def`) annotations; compiles companion checkers and proofs into the `.ixe` without mutating Ixon addresses."

  ARGS:
    path : String; "Path to the Lean source file to compile."
]

end

