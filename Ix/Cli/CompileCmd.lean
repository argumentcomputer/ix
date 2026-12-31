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
public import Ix.Cli.Options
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
open Ix.Cli.Options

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
private def closeCircuitGuesses (env : Lean.Environment) (units : UnitIndex)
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

/-- Pre-close a selected constant list with the role-binding support closure that
`Ix.RoleBinding.Compile.finalize` would otherwise compile and merge post-compile.
Including the support closure up front keeps `finalize` on its covered slice path
(`artifact.named = baseEnv.named`), preventing newly merged support aliases (e.g.,
`Int.decEq.match_1` sharing an address with `instDecidableEqRaw.match_1`) from
shifting an original fiber representative in `LiveChecks.finalizeExtendsCheck`,
while avoiding a redundant second compilation of the support closure. -/
private def closeRoleSupport (env : Lean.Environment) (units : UnitIndex)
    (constList : List (Lean.Name × Lean.ConstantInfo)) :
    IO (List (Lean.Name × Lean.ConstantInfo) × Nat) := do
  let present : Std.HashSet Lean.Name :=
    constList.foldl (init := Std.HashSet.emptyWithCapacity constList.length) fun s (n, _) => s.insert n
  let initialRoles := Ix.Kernel.Role.all.filter fun r =>
    present.contains (Ix.RoleBinding.Compile.roleName r)
  let mut seed := initialRoles
  let mut supportConsts : List (Lean.Name × Lean.ConstantInfo) := []
  let mut ok := false
  for _ in [:Ix.Kernel.Role.all.length + 1] do
    let mut innerReq := Ix.RoleBinding.Compile.closeRoles
      (Ix.RoleBinding.Compile.alwaysBoundFor env ++ seed)
    let mut innerConsts : List (Lean.Name × Lean.ConstantInfo) := []
    let mut innerOk := false
    for _ in [:Ix.Kernel.Role.all.length + 1] do
      let roots := innerReq.map Ix.RoleBinding.Compile.roleName
      if !roots.all env.contains then
        return (constList, 0)
      let cs := collectSelectedDepsWith env units roots
      let found := cs.filterMap fun (name, _) =>
        Ix.Kernel.Role.ofLeanName? (Ix.Kernel.Name.ofLeanName name)
      let next := Ix.RoleBinding.Compile.closeRoles (innerReq ++ found)
      if next == innerReq then
        innerConsts := cs
        innerOk := true
        break
      innerReq := next
    if !innerOk then return (constList, 0)
    let mut extra : List Ix.Kernel.Role := []
    if Ix.RoleBinding.retainsCertificates innerReq &&
        innerReq.length < Ix.Kernel.Role.all.length then
      let certEnv ← Ix.RoleBinding.Compile.nativeCertSource
      extra := (Ix.RoleBinding.Compile.certificateRoles certEnv innerReq).filter (!innerReq.contains ·)
    if extra.isEmpty then
      supportConsts := innerConsts
      ok := true
      break
    seed := Ix.Kernel.Role.all.filter (innerReq ++ extra).contains
  if !ok then return (constList, 0)
  let missing := supportConsts.filter fun (n, _) => !present.contains n
  if missing.isEmpty then return (constList, 0)
  let merged := ((constList ++ missing).toArray.qsort fun a b => Lean.Name.lt a.1 b.1).toList
  return (merged, missing.length)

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
      return exitUsage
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
  let hasConsts := (p.flag? "consts").isSome || (p.flag? "consts-file").isSome
  let constsSeeds ← Ix.Cli.ConstsFile.gather p
  if hasConsts && (p.flag? "module").isSome then
    p.printError "error: --consts/--consts-file and --module are mutually exclusive"
    return exitUsage
  if p.hasFlag "local" && (hasConsts || (p.flag? "module").isSome || !excludeSet.isEmpty) then
    p.printError "error: --local excludes --consts/--consts-file, --module and --exclude"
    return exitUsage
  if hasConsts && constsSeeds.isEmpty then
    p.printError "error: --consts/--consts-file specified no constant names"
    return exitUsage
  -- With each list, whether it is the whole import environment (the default
  -- scope, as `compile-lean` without `--local`), whose compile publishes every
  -- role: that compile prefetches every role's certificates. With them, the
  -- constants the compile selected (the roots of the word-equation walk).
  let (constList, wholeEnv, roots, units?) ←
    if p.hasFlag "local" then do
      let units := unitIndex leanEnv.constants
      let own := leanEnv.constants.toList.filterMap fun (n, _) =>
        if (leanEnv.getModuleIdxFor? n).isNone then some n else none
      let closed := collectSelectedDepsWith leanEnv units own
      IO.println s!"[compile] local: {closed.length} constants (the file's own and their dependencies)"
      pure (closed, false, own, some units)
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
      let units := unitIndex leanEnv.constants
      let closed := collectSelectedDepsWith leanEnv units seeds
      IO.println s!"[compile] consts: {closed.length} constants after transitive-dep closure"
      pure (closed, false, seeds, some units)
    else match p.flag? "module" with
    | none =>
      if excludeSet.isEmpty then
        let whole ← defaultConstList fe pathStr
        pure (whole, true, whole.map (·.1), none)
      else
        -- Exclusion applies on top of the default scope (full env for classic
        -- files, module-visible closure for module-mode files).
        let base ← defaultConstList fe pathStr
        let seeds := base.filterMap fun (n, _) =>
          if excludeSet.contains n then none else some n
        IO.println s!"[compile] exclude applied: {seeds.length} seed constants"
        let units := unitIndex leanEnv.constants
        pure (collectSelectedDepsWith leanEnv units seeds, false, seeds, some units)
    | some flag =>
      let raw := flag.as! String
      let prefixes := parsePrefixes raw
      if prefixes.isEmpty then
        IO.println s!"[compile] warning: --module '{raw}' parsed to empty list; compiling full env"
        pure (leanEnv.constants.toList, true, leanEnv.constants.toList.map (·.1), none)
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
        let units := unitIndex leanEnv.constants
        let closed := collectSelectedDepsWith leanEnv units seeds
        IO.println s!"[compile] filter: {closed.length} constants after transitive-dep closure"
        pure (closed, false, seeds, some units)

  -- Unfolding theorems (`Ix.Compile.Equations`) and stored word equations
  -- (`Ix.Compile.WordEquations`). On by default for a selected closure
  -- (`--consts`, `--consts-file`, `--local`, `--module`); a whole environment
  -- gets them only with `--equations` (the cost there is not measured).
  -- `--no-equations` and `--no-word-equations` turn them off.
  -- Realized theorems are embedded directly in the `.ixe` artifact and
  -- auto-discovered by `IxCC.Src.AutoHints`.
  for (on, off) in [("equations", "no-equations"), ("word-equations", "no-word-equations")] do
    if p.hasFlag on && p.hasFlag off then
      p.printError s!"error: --{on} and --{off} contradict each other"
      return exitUsage
  let selected := p.hasFlag "local" || !constsSeeds.isEmpty || ((p.flag? "module").isSome && !wholeEnv)
  let equations := p.hasFlag "equations" || (selected && !p.hasFlag "no-equations")
  if p.hasFlag "word-equations" && !equations then
    p.printError "error: --word-equations needs equations (the default for a selected closure, or --equations)"
    return exitUsage
  let wantCircuitSchedule := (p.flag? "circuit-schedule-out").isSome
  let wantCircuitGuesses := (p.flag? "circuit-guesses-out").isSome
  let hasRegisteredCircuitAttrs :=
    (Ix.Compile.CircuitContract.circuitAttrExtension.getState leanEnv).size > 0
  let includeCircuitGuesses :=
    wantCircuitSchedule || wantCircuitGuesses || hasRegisteredCircuitAttrs
  let needUnits := includeCircuitGuesses || equations || (!wholeEnv && !p.hasFlag "allow-partial")
  let units0 : UnitIndex := match units? with
    | some u => u
    | none => if needUnits then unitIndex leanEnv.constants else {}
  let (constList, guessWordRoots) ← if includeCircuitGuesses then do
      let (closed, added) := closeCircuitGuesses leanEnv units0 constList
      if added > 0 then
        IO.println s!"[compile] circuit-guesses: added {added} companion declaration(s); {closed.length} constants"
      let present : Std.HashSet Lean.Name := closed.foldl (init := {}) fun s (n, _) => s.insert n
      let checkers := Ix.Compile.CircuitContract.guessCheckerNames leanEnv present
      pure (closed, checkers.toList)
    else pure (constList, [])

  let allowPartial := p.hasFlag "allow-partial"
  -- Pre-warm `nativeCertSource` (`Certs.lean` elaboration, ~28s single-threaded) on a
  -- background task alongside `Equations.close` whenever a selected non-partial closure
  -- already contains a role with certificate theorems (`allCertTheorems`). Never spawned
  -- for closures without certificate roles (e.g. `IxCC.Lam.erase`), `--allow-partial`, or
  -- whole-environment compiles (which use `prefetch := true` inside `compileAndFinalize`).
  let certWarmupTask? : Option (Task (Except IO.Error Lean.Environment)) ←
    if !wholeEnv && !allowPartial && equations then
      let certRoleNames : Std.HashSet Lean.Name :=
        Ix.RoleEvidence.allCertTheorems.foldl (init := {}) fun s (r, _) =>
          s.insert (Ix.RoleBinding.Compile.roleName r)
      if constList.any fun (n, _) => certRoleNames.contains n then
        some <$> IO.asTask Ix.RoleBinding.Compile.nativeCertSource
      else pure none
    else pure none
  let joinCertWarmup : IO Unit := do
    if let some t := certWarmupTask? then
      let _ ← IO.wait t
  let (leanEnv, constList, unfoldings) ← try
    let (leanEnv, units1, constList, unfoldings) ← if equations then do
        let eqnWordRoots :=
          Ix.Compile.WordEquations.expandEqnRoots leanEnv (roots ++ guessWordRoots)
        let (env, units', closed, found, failed) ←
          Ix.Compile.Equations.closeWithUnits leanEnv units0 (constList.map (·.1))
            (words := !p.hasFlag "no-word-equations") (roots := eqnWordRoots)
            (initClosed? := some constList)
        let (closed, postAdded) :=
          if includeCircuitGuesses then closeCircuitGuesses env units' closed else (closed, 0)
        if postAdded > 0 then
          IO.println s!"[compile] circuit-guesses (post-equations): added {postAdded} companion declaration(s); {closed.length} constants"
        IO.println s!"[compile] equations: {found.size} unfolding theorem(s), {failed.size} failure(s); {closed.length} constants"
        pure (env, units', closed, found.toList.map (fun a => (a.definition, a.equation)))
      else pure (leanEnv, units0, constList, [])

    let constList ← if !wholeEnv && !allowPartial then do
        let (closed, added) ← closeRoleSupport leanEnv units1 constList
        if added > 0 then
          IO.println s!"[compile] role-support: pre-closed {added} support constant(s); {closed.length} constants"
        pure closed
      else pure constList
    pure (leanEnv, constList, unfoldings)
  catch e =>
    joinCertWarmup
    throw e

  let totalConsts := constList.length
  println! "Total constants: {totalConsts}"

  -- Window the tree-RSS sampler around the compile so the row's peak-rss
  -- is the compile step's own high-water (the loaded Lean env is still in
  -- the baseline — RSS is absolute).
  let benched := (p.flag? "bench-out").isSome
  if benched then
    TracingTexray.startSampler
    TracingTexray.resetPeakTreeRss

  -- Keep the raw compile private until its actual support, evidence and
  -- binding are generated. Publication is atomic after final serialization.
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
  -- Both §4 serializers reserve index zero for the anonymous name, even
  -- for an empty name table. Retain that exact sentinel so the finalized
  -- artifact and its strict decoded round trip have the same name table.
  let strip (artifact : Ixon.Env) : Ixon.Env := if strictAnon then { artifact with
    named := {}
    names := Std.HashMap.ofList [(Ix.Name.mkAnon.getHash, Ix.Name.mkAnon)]
    comms := {}, addrToName := {} } else artifact
  let hasCircuitAttrs :=
    (Ix.Compile.CircuitContract.circuitAttrExtension.getState leanEnv).size > 0
  let buildNameToRawAddr (env : Ixon.Env) : Std.HashMap Lean.Name Address :=
    env.named.fold (init := {}) fun m k named =>
      m.insert (Ix.SemanticContract.toLeanName k) named.addr
  let circuitMetaCb (out : Ix.CompileM.CertifiedOut) (_artifact : Ixon.Env) :
      Except String (Option Ixon.CircuitMeta) :=
    if hasCircuitAttrs then
      match Ix.Compile.CircuitContract.exportCircuitMetaChecked leanEnv
          (buildNameToRawAddr out.env) (includeNames := !strictAnon) with
      | .error e => .error s!"circuit metadata export failed: {e}"
      | .ok cm? => .ok cm?
    else .ok none
  -- Leave `allowedAliases := none` by default: standard Lean / `Init` closures
  -- legitimately contain α-identical declarations (e.g., `Eq.casesOn`/`Eq.recOn`)
  -- that collapse onto the same content address in Ixon, and `aliasFiberAuditCheck`
  -- is an O(|sub|^2) audit against a caller-supplied allow-list rather than a
  -- zero-collapse requirement. `compileWritten_sound_live` still certifies full
  -- quotient-Source soundness (`IxonCommutesCovering`) without an alias allow-list.
  let compileRes ← try
    Ix.CompileM.compileAndFinalize leanEnv constList workers
      allowPartial log (strip := strip) (prefetch := wholeEnv)
      (modeCheck := fun ixe => Ix.ModeCheck.checkArtifact ixe settings.limits unfoldings)
      (limits := settings.limits) (circuitMeta := circuitMetaCb)
      (allowedAliases := none)
  finally
    joinCertWarmup
  let (out, finalization) ← match compileRes with
    | .ok r => pure r
    | .error e =>
      match ← decline e with
      | some code => return code
      | none => throw (IO.userError s!"compile refused: {e}")
  let status := statusOf out.env out.failures.toMap
  let refused := match finalization with
    | .refused => true
    | _ => false
  let status ← match finalization with
    | .refused => pure status
    | .failed e =>
      match ← decline e with
      | some code => return code
      | none => throw (IO.userError e)
    | .done artifact bytes =>
      if out.annotated then
        IO.println "[compile] mode checking: accepted by IxCK.Resource.check (ModeSafe for the reference evaluator only)"
      let nameToRawAddr : Std.HashMap Lean.Name Address :=
        if hasCircuitAttrs || wantCircuitSchedule || wantCircuitGuesses then
          buildNameToRawAddr out.env
        else {}
      if hasCircuitAttrs then
        if let .ok (some cm) := Ix.Compile.CircuitContract.exportCircuitMetaChecked leanEnv
            nameToRawAddr (includeNames := !strictAnon) then
          IO.println s!"[compile] circuit-meta: embedded §7 binary metadata ({cm.byAddress.size} fn schedule(s), {cm.guesses.size} guess(es))"
      Ix.RoleBinding.Compile.writeAtomic (FilePath.mk outPath) bytes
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
        bytes := bytes.size.toUInt64
        named := artifact.named.size.toUInt64
        uniqueAnon := artifact.consts.size.toUInt64
        root := rootOf artifact }
  let size := status.bytes.toNat
  let elapsed := (← IO.monoMsNow) - start

  let ungroundedCount := status.ungrounded.size
  -- Fail-closed default: a refused finalization or any requested compilation
  -- failure when `!allowPartial` leaves the output path untouched; it is
  -- neither created nor replaced.
  let failClosed := refused || (!allowPartial && ungroundedCount > 0)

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

  let isPartial := ungroundedCount > 0
  if isPartial || failClosed then
    let stream ← IO.getStderr
    let verdict := if failClosed then
      if ungroundedCount > 0 then
        s!"error: {ungroundedCount} requested constant(s) failed to compile; \
nothing written to {outPath} (use --allow-partial to serialize the \
grounded subset)"
      else
        s!"error: compilation refused finalization; nothing written to {outPath}"
    else
      s!"PARTIAL: {ungroundedCount} requested constant(s) failed to compile; \
serialized the grounded subset ({status.named} named, \
{status.uniqueAnon} unique constants; exiting 4)"
    stream.putStrLn verdict
    for (n, r) in (rootCausesFirst status.ungrounded.toList).take 10 do
      stream.putStrLn s!"  [ungrounded] {n}: {(r.replace "\n" " ").take 200}"
    if ungroundedCount > 10 then
      stream.putStrLn s!"  … and {ungroundedCount - 10} more (see --report for the full list)"
    if failClosed then
      return 1

  if p.hasFlag "json" then
    IO.println (Lean.Json.mkObj [
      ("ok", Lean.Json.bool (!isPartial)),
      ("partial", Lean.Json.bool isPartial),
      ("ungroundedCount", Lean.toJson ungroundedCount),
      ("output", Lean.Json.str outPath),
      ("root", Lean.Json.str status.root),
      ("bytes", Lean.toJson size),
      ("constants", Lean.toJson totalConsts),
      ("named", Lean.toJson status.named.toNat),
      ("uniqueAnon", Lean.toJson status.uniqueAnon.toNat),
      ("elapsedMs", Lean.toJson elapsed)
    ]).compress
  else
    println! "Compiled and wrote {fmtBytes size} env to {outPath} in {elapsed.formatMs}"
    IO.println s!"##benchmark## {elapsed} {size} {totalConsts}"
  if let some flag := p.flag? "bench-out" then
    let key := (p.flag? "bench-name").map (·.as! String)
      |>.getD ((FilePath.mk pathStr).fileStem.getD "env")
    let secs := elapsed.toFloat / 1000.0
    let tput := if elapsed > 0
      then totalConsts.toFloat * 1000.0 / elapsed.toFloat else 0.0
    let peakRss ← TracingTexray.peakTreeRssBytes
    Ix.Benchmark.Results.writeRow (flag.as! String) key (if isPartial then "partial" else "ok")
      [ ("compile-time", Ix.Benchmark.Results.jsonRound 3 secs)
      , ("file-size", Lean.toJson size)
      , ("constants", Lean.toJson totalConsts)
      , ("throughput", Ix.Benchmark.Results.jsonRound 2 tput)
      , ("peak-rss", Lean.toJson peakRss) ]
  return if isPartial then Ix.Cli.Options.exitPartial else 0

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

def compileCmd : Cli.Cmd :=
  withFlags `[Cli|
    compile VIA runCompileCmd;
    "Compile a Lean source file to canonical Ixon `.ixe` with the certified compiler (`Ix.Cert.compileReport`)"

    FLAGS:
      "no-build";               "Skip the Lake build/cache step and reuse existing import artifacts. The input file is still elaborated."
      consts         : String; "Comma-separated exact constant names to compile (with transitive deps). Mutually exclusive with --module."
      "consts-file"  : String; "File of seed constant names (one per line; `#` comments ignored). Unions with --consts."
      "local" ;               "Compile only the constants the input file itself declares, with their transitive dependencies."
      module         : String; "Comma-separated source module-name prefixes to filter on (via `getModuleIdxFor?`). Transitive deps pulled in automatically."
      exclude        : String; "Comma-separated exact Lean.Name(s) to strip from the seed set."
      "exclude-file" : String; "File of Lean.Name(s) to strip from the seed set (one per line; `#` comments ignored)."
      "allow-partial" ;        "Allow writing the grounded subset despite requested compilation failures."
      anon           ;         "Keep only the anonymous §4 sentinel and clear §5 metadata and §6 commitments after hint finalization."
      report         : String; "Write a machine-readable JSON compile report (`schemaVersion: 2`) to this path."
      equations      ;         "Realize `f.eq_def` unfolding theorems to fixpoint into the `.ixe` (default ON for selected closures)."
      "no-equations" ;         "Realize no unfolding theorem and add no word equation."
      "word-equations" ;       "Include stored fixed-width word operation equations (default ON whenever equations are enabled)."
      "no-word-equations" ;    "Keep unfolding theorems but add no word equation."
      "circuit-schedule-out" : String; "Path for the address-keyed CircuitSchedule sidecar JSON (`ixcc/circuit-schedule/1`)."
      "circuit-guesses-out"  : String; "Path for the address-keyed Tier-2 guess hints sidecar JSON (`ixcc/k1-equations/1`)."

    ARGS:
      path : String; "Path to the Lean source file to compile."
  ] (#[
    verboseFlag "Print compiler phase timings, scheduler progress, and serialization progress (sets IX_VERBOSE=1).",
    outFlag "Output path for serialized `.ixe` bytes (default: lowercased input stem + `.ixe`).",
    jsonFlag
  ] ++ benchOutFlags ++ kernelLimitFlags)

end

