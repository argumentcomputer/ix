module
public import Ix.Cert.Compile
public import Ix.Compile.ReadyCompile
public import Ix.Typing
public import Ix.RoleBinding.Compile
public import Ix.Cli.Common
public import Ix.Compile.BinderData
public import Ix.Compile.KernelAnnotate
public import Ix.EnvScope
public section

/-!
# The certified compile of Lean source

`ix compile`, `ix compile-lean`, `ix compile-export` and `ix validate-lean`
compile with `Ix.Cert.compileReport`, the function `Ix.Cert.CompileCorrect` is
about, on the canonical environment of their input (`compileAndFinalize`):

1. **Source contracts.** The selected constants are prepared
   (`prepareCertified`). A list with no contract
   registration and no contract metadata in either reserved namespace (a scan
   on tasks, `Ix.Compile.checkOrdinaryConstants`, which also checks that each
   constant is listed once, under its own name) is used as it is. Any other
   list is resolved and decorated (`Ix.Compile.compileInputFromEnv`, then
   `Ix.Compile.CompileInput.prepare`), then checked
   (`Ix.CompileM.checkPreparedSource`: no binder contract left unresolved,
   every semantic contract inspects).
2. **Canonicalization** (`canonInput`): `Ix.CanonM.canonChunk` on consecutive
   slices (`Ix.CanonM.chunks`), on tasks. A chunk's value is `(nameS, constS)`
   of each of its constants (`Ix.Cert.Canon.canonChunkCorrect`), and the
   slices are joined in order, so the environment does not depend on the
   worker count.
3. **The compile**: `Ix.Cert.compileReport`, with its checks, at the default
   sharing limits, which it fixes. Execution runs through the
   `Ix.Compile.ReadyCompile.reportIO` subtype bridge
   (`{ result : ReportResult // result = Ix.Cert.compileReport env }` /
   `{ env : Ixon.Env // env = ... }`), which discharges the
   `ixe = (Ix.Compile.compileEnv rawEnv).1` / `compileReport` equality
   hypothesis of `Ix.Cert.checkReport_sound` and `Ix.Cert.CompileCorrect`
   directly from the parallel ready-queue execution without re-running
   sequential `compileEnv`.
4. **Accounting**: every failure it reports is an input constant's
   (`failureOutside`). With `compileReport`'s coverage check, every input
   constant is then published or reported as failed, and never both.
5. **Modes**: an input with semantic contracts compiles completely, and its
   artifact passes the mode checker the caller passes (`ModeChecker`; the
   compile commands pass the uncertified `Ix.ModeCheck.checkArtifact`, so this
   module, which `ix verify` reaches, does not import it), before `finalize` and
   after it (`validateFinalized`). With none, annotated source is refused.

The artifact's role support and certificates are compiled the same way
(`certifiedBackend`), by `Ix.RoleBinding.Compile.finalize`.
-/

namespace Ix.CompileM

/-- A mode checker for an annotated artifact: an accept's message, or the refusal. -/
abbrev ModeChecker := Ixon.Env → Except String String

/-- No mode checker: annotated source is refused. -/
def noModeChecker : ModeChecker := fun _ =>
  .error "annotated source is refused: this compile runs no mode checker"

/-- The selected constants, prepared: unchanged when none has a contract
registration or contract metadata, otherwise resolved, decorated and checked.
The flag says whether the prepared list carries semantic contracts. -/
def prepareCertified (source : Lean.Environment)
    (constants : List (Lean.Name × Lean.ConstantInfo)) :
    Except String (List (Lean.Name × Lean.ConstantInfo) × Bool) := do
  let registry := Ix.Compile.sourceContractExtension.getState source
  let assertsReg := Ix.Compile.sourceDefAssertsExtension.getState source
  let hints := Ix.Compile.sourceMeasureExtension.getState source
  if ← Ix.Compile.checkOrdinaryConstants constants
      (fun name => registry.contains name || assertsReg.contains name || hints.contains name) then
    return (constants, false)
  let input ← (Ix.Compile.compileInputFromEnv source constants).mapError toString
  let prepared ← input.prepare
  return (prepared, ← checkPreparedSource prepared)

/-- Prevent the compiler from dropping `x` before the enclosing `IO` action
runs, so its reference count is decremented inside `dropAsync`'s task. -/
@[noinline] private def keepAlive (α : Type) (x : α) : IO α :=
  pure x

/-- Drop a large arena or environment (`CompileState`, `Ixon.Env`,
`Ix.Environment`, `Lean.Environment`) on a background dedicated task and await
teardown so its memory is reclaimed before the next phase allocates. -/
private def dropSync (α : Type) (x : α) : IO Unit := do
  let task ← IO.asTask (prio := .dedicated) do
    let _ ← keepAlive α x
    pure ()
  let _ ← IO.wait task

private def isProofConstant : Lean.ConstantInfo → Bool
  | .thmInfo _ | .opaqueInfo _ => true
  | _ => false

/-- **The certified compiler's input**: the canonical environment of a prepared
list. For large inputs with multiple workers, builds a single shared `CanonBase`
backbone over non-theorem declarations (definitions, inductives, constructors,
recursors, axioms, quotients) so shared types and combinators are never duplicated
across workers, then canonicalizes theorem/opaque batches of bounded size in waves
against that read-only backbone while preserving exact insertion order. -/
def canonInput (consts : Array (Lean.Name × Lean.ConstantInfo)) (workers : Nat) :
    Ix.Environment := Id.run do
  if consts.size ≤ 4096 || workers ≤ 1 then
    let items := Ix.CanonM.canonChunk consts
    let mut m := Std.HashMap.emptyWithCapacity consts.size
    for (n, c) in items do
      m := m.insert n c
    return { consts := m }
  -- Phase 1: partition into shared code backbone and proof declarations.
  let mut codePositions : Array Nat := #[]
  let mut codeConsts : Array (Lean.Name × Lean.ConstantInfo) := #[]
  let mut proofPositions : Array Nat := #[]
  let mut proofConsts : Array (Lean.Name × Lean.ConstantInfo) := #[]
  for h : i in [:consts.size] do
    let entry := consts[i]
    if isProofConstant entry.2 then
      proofPositions := proofPositions.push i
      proofConsts := proofConsts.push entry
    else
      codePositions := codePositions.push i
      codeConsts := codeConsts.push entry
  let (codeCanon, codeState) :=
    Ix.CanonM.canonConstArray codeConsts (Ix.CanonM.CanonState.withCapacity codeConsts.size)
  let base := codeState.toBase
  -- Phase 2: canonicalize proof declarations in bounded waves against read-only `base`,
  -- interleaving already-canonicalized code entries in exact original index order.
  let mut m := Std.HashMap.emptyWithCapacity consts.size
  let mut codeIdx := 0
  let batchSize := 1024
  let waveWidth := max 1 (min workers 16)
  let totalProofs := proofConsts.size
  let mut proofOff := 0
  while proofOff < totalProofs do
    let mut tasks : Array (Nat × Task (Array (Ix.Name × Ix.ConstantInfo))) :=
      Array.emptyWithCapacity waveWidth
    for _ in [:waveWidth] do
      if proofOff ≥ totalProofs then break
      let hi := min totalProofs (proofOff + batchSize)
      let slice := proofConsts.extract proofOff hi
      let startOff := proofOff
      tasks := tasks.push (startOff, Task.spawn fun _ => Ix.CanonM.canonChunkWithBase base slice)
      proofOff := hi
    for (startOff, t) in tasks do
      let canonSlice := t.get
      for h : j in [:canonSlice.size] do
        let pos := proofPositions[startOff + j]!
        while codeIdx < codePositions.size && codePositions[codeIdx]! < pos do
          if let some (cn, cc) := codeCanon[codeIdx]? then
            m := m.insert cn cc
          codeIdx := codeIdx + 1
        let (pn, pc) := canonSlice[j]
        m := m.insert pn pc
  while codeIdx < codeCanon.size do
    if let some (cn, cc) := codeCanon[codeIdx]? then
      m := m.insert cn cc
    codeIdx := codeIdx + 1
  return { consts := m }

/-- A failure that `failures` reports for a name that is not an input constant. -/
def failureOutside (env : Ix.Environment) (failures : Ix.Cert.Failures) : Option Ix.Name :=
  (failures.toMap.toList.find? fun (n, _) => !env.consts.contains n).map (·.1)

/-- The first published role name whose address is not the default role table's
address of that role (`Ix.Cert.PublishedRolesBound`), if any. -/
def unboundPublishedRole (ixe : Ixon.Env)
    (existing? : Option (Std.HashMap Ix.Kernel.Name Address) := none) :
    Option (Ix.Name × Ix.Kernel.Role × Address) :=
  let bound : Std.HashMap Ix.Kernel.Role Address :=
    Ix.Cert.roleTableBound.foldl (fun m (r, a) => if m.contains r then m else m.insert r a) {}
  let hasMismatch := match existing? with
    | some existing =>
      Ix.Kernel.Role.all.any fun r =>
        match existing[r.leanName]? with
        | some addr => bound[r]? != some addr
        | none => false
    | none => true
  if !hasMismatch then none
  else
    (Ix.Compile.Parallel.map 32 (fun (n, named) =>
      match Ix.Kernel.Role.ofLeanName? (Ix.LeanIngress.ingressName n) with
      | some r =>
        if bound[r]? == some named.addr then none else some (n, r, named.addr)
      | none => none) ixe.named.toArray).findSome? id

/-- The certified compile's result. -/
structure CertifiedOut where
  /-- The prepared input. -/
  prepared : List (Lean.Name × Lean.ConstantInfo)
  /-- The input carries semantic contracts. -/
  annotated : Bool
  /-- The number of input constants. -/
  inputs : Nat
  /-- `Ix.Cert.compileReport`'s artifact. -/
  env : Ixon.Env
  /-- `Ix.Cert.compileReport`'s failures. -/
  failures : Ix.Cert.Failures
  /-- Pre-validated source-address map from `Ix.RoleBinding.sourceAddresses env`. -/
  existing? : Option (Std.HashMap Ix.Kernel.Name Address) := none
  /-- The binder-data annotator the compile ran with (`none` without binder data), for the
  definitions compiled later over the same input (`compilePhasesOf`). -/
  annotator? : Option Ix.BinderAnnotator := none
  /-- The safe records the annotator gave an undecided binder (their member names). -/
  undecided : Array String := #[]

/-- Whether the default role table binds the records the compiler writes: it binds the
records of the compile with binder data (the table is generated from that compile), so
the default-role check is made. -/
def defaultRoleTableCurrent : Bool := true

/-- **The certified compile of a prepared list**: its canonical environment
(`canonInput`), then `Ix.Cert.compileReport`, then the accounting and, for an
input with semantic contracts, the mode checker (uncertified). `log` receives each
phase's time.

With `defaultRoles`, every published role name must sit at the default role
table's address of its role (`unboundPublishedRole`): the input is ix's own
toolchain's, whose role constants the default table binds. An export of
another toolchain is compiled without it. Its role constants reach that
toolchain's `Init`, so they sit at other addresses (4.35.0's `Decidable` has
one constructor, so its `Int.decLt` does). `finalize` binds them in a table
generated from the export, and `checkFinalized` checks every published role
name against that table (`Ix.Cert.PublishedRolesBound` at the artifact's own
binding).

With `binderData`, IxCK installs the canonical environment in Source mode on a
task beside the compile (`Ix.Compile.KernelAnnotate.installTask`) and the
canonical environment carries the annotator over its input and that task
(`Ix.Compile.KernelAnnotate.annotator`): the compile writes every record's binder
data from it (`Ix.CompileM.withBinderSection`), only a record the reading leaves
waits for the install, and the certified result is the compile of that
environment. After the compile, the install is waited for whether or not a record read
it, so that whether the compile is refused does not depend on timing; it is abandoned
only when the compile itself throws. With `binderData`, binder data are
always present on safe records: a safe record with an undecided binder does not compile
(`Ix.CompileM.sectionFor`), and an install that left a safe declaration out (its ingest
failed, or it names a constant the install lacks: an incomplete input) refuses the compile.
A safe declaration whose check fails but which still enters leniently (a compiler-trust
axiom, a role whose evidence is another toolchain's, a deliberately ill-typed test case)
leaves no datum missing and does not. Without `binderData`, every record with a binder
carries the undecided section. The default role table binds records carrying
their binder data, so its check is made only with `binderData`, and only while that table is
current (`defaultRoleTableCurrent`). `installExtra` is installed beside the input and
never compiled (`compileCertified` passes the recursors the input lacks,
`installRecursors`). -/
def compileCertifiedPrepared (prepared : List (Lean.Name × Lean.ConstantInfo))
    (annotated : Bool) (workers : Nat := 32) (log : String → IO Unit := fun _ => pure ())
    (defaultRoles : Bool := true) (binderData : Bool := false) (keepAnnotator : Bool := false)
    (modeCheck : ModeChecker := noModeChecker) (deferModeCheck : Bool := false)
    (installExtra : List (Lean.Name × Lean.ConstantInfo) := [])
    (canonWorkers : Nat := workers) (installWorkers : Nat := workers) :
    IO (Except String CertifiedOut) := do
  let t0 ← IO.monoMsNow
  let env ← IO.lazyPure fun _ => canonInput prepared.toArray canonWorkers
  let inputs := env.consts.size
  unless inputs == prepared.length do
    return .error s!"source accounting: {prepared.length} prepared constants collapsed to {inputs} input entries"
  let t1 ← IO.monoMsNow
  log s!"canon ({inputs} constants): {t1 - t0}ms"
  let mut env := env
  let abandon ← IO.mkRef false
  let mut install? : Option (Task (Except String Ix.Compile.KernelAnnotate.Installed)) := none
  if binderData then
    match Ix.Compile.KernelAnnotate.prelude? with
    | .error e => return .error s!"binder data: IxCK's prelude is not installed: {e}"
    | .ok pre =>
      -- the install's environment: the input, with `installExtra` beside it (never compiled)
      let installEnv ← if installExtra.isEmpty then pure env else
        IO.lazyPure fun _ =>
          let extra := canonInput installExtra.toArray canonWorkers
          { env with consts := extra.consts.fold (fun m n c => m.insert n c) env.consts }
      unless installExtra.isEmpty do
        log s!"binder data: {installExtra.length} recursor(s) and their closure installed beside \
          the input"
      let task ← Ix.Compile.KernelAnnotate.installTask installEnv pre installWorkers abandon
      install? := some task
      env := { env with binderAnnotator? := some (Ix.Compile.KernelAnnotate.annotator env task) }
  else if annotated then
    env := { env with binderAnnotator? := some (Ix.Compile.BinderData.modeOnlyAnnotator env) }
  let t1 ← IO.monoMsNow
  let report ← try
    (·.1) <$> Ix.Compile.ReadyCompile.reportIO { workers } env
  catch e =>
    abandon.set true
    throw e
  let t2 ← IO.monoMsNow
  log s!"compileReport: {t2 - t1}ms"
  -- the install is always waited for, and a failed one refuses the compile whether or not a
  -- record read it: the outcome does not depend on how far the install got during the compile
  if let some task := install? then
    match ← IO.wait task with
    | .ok installed =>
      log s!"binder data: installed {installed.installed} declarations, {installed.failures.size} \
        refused ({installed.lenient} of them entered without their checks), phase A in \
        {installed.waves} waves; phases (ms) {installed.times}; \
        {installed.endMs - installed.startMs}ms, ready {installed.endMs - t1}ms into the compile"
      for (name, why) in installed.failures.extract 0 20 do
        log s!"binder data: the kernel refused {name}: {(why.replace "\n" " ").take 200}"
    | .error e => return .error s!"binder data: IxCK's environment is not installed: {e}"
  let (ixe, failures) ← match report.val with
    | .ok out => pure out
    | .error e => return .error e
  if let some n := failureOutside env failures then
    return .error s!"source accounting: failure name '{n.pretty}' is outside the original input"
  let annotator? := if keepAnnotator then env.binderAnnotator? else none
  dropSync _ env
  let existing ← match Ix.RoleBinding.sourceAddresses ixe with
    | .ok m => pure m
    | .error e => return .error e
  if defaultRoles && binderData && defaultRoleTableCurrent then
    if let some (n, r, addr) := unboundPublishedRole ixe (some existing) then
      return .error s!"role check failed: the published role {n.pretty} ({repr r}) is at {addr}, \
        not its bound address in the default role table"
  if annotated then
    unless failures.isEmpty do
      return .error "mode checking requires the complete requested closure"
    unless deferModeCheck do
      match modeCheck ixe with
      | .ok msg => log msg
      | .error e => return .error e
  let undecided := if binderData then
      (Ix.Compile.KernelAnnotate.undecidedSafe ixe workers).map toString
    else #[]
  return .ok { prepared, annotated, inputs, env := ixe, failures, existing? := some existing,
               annotator?,
               undecided }

/-- **The recursors an input lacks, for the binder-data install**: the recursors
(`Ix.EnvScope.recursorsOf`: `T.rec`, and `T.rec_j` on a nested block's first member)
of the inductives of `constants` that `constants` do not hold, with their closure in
`source` (`Ix.EnvScope.collectDeps`, recursors on), less `constants`.

IxCK installs an inductive block only with its recursors (the ingress declines a
block without them, `Ix.LeanIngress.inductiveGroupUsing`; the executable checker has
no route for one), so an input that reaches a family without its recursor (a closure
of single constants: `And`, `Eq`, `Nat`, `PProd`, …) cannot be installed for its binder
data. The install is the annotator's only: nothing is compiled from these constants,
no record of the input names them, and they complete the families the input holds, as
the selected closure of the same constants holds them. Empty for an input closed over
its recursors (a whole library, a selected closure), whose install is unchanged. -/
def installRecursors (source : Lean.Environment) (constants : List (Lean.Name × Lean.ConstantInfo)) :
    List (Lean.Name × Lean.ConstantInfo) :=
  let present : Std.HashSet Lean.Name := constants.foldl (fun s (n, _) => s.insert n) {}
  let missing : Std.HashSet Lean.Name := constants.foldl (init := {}) fun acc (n, ci) =>
    match ci with
    | .inductInfo _ =>
      (Ix.EnvScope.recursorsOf source.constants n).foldl
        (fun acc r => if present.contains r then acc else acc.insert r) acc
    | _ => acc
  if missing.isEmpty then []
  else (Ix.EnvScope.collectDeps source missing.toList { recursors := true }).filter
    (!present.contains ·.1)

/-- **The certified compile** of the constants `constants` of `source`:
`prepareCertified`, then `compileCertifiedPrepared` (with `defaultRoles`), with
the binder data from IxCK's pass over the input (`Ix.Compile.KernelAnnotate`), unless
`binderData` is off: then every record with a binder carries the undecided
section (preserving any source modes). The install the binder data are read from
holds, beside the input, the recursors the input lacks (`installRecursors`). -/
def compileCertified (source : Lean.Environment) (constants : List (Lean.Name × Lean.ConstantInfo))
    (workers : Nat := 32) (log : String → IO Unit := fun _ => pure ())
    (defaultRoles : Bool := true) (binderData : Bool := true) (keepAnnotator : Bool := false)
    (modeCheck : ModeChecker := noModeChecker) (deferModeCheck : Bool := false)
    (canonWorkers : Nat := workers) (installWorkers : Nat := workers) :
    IO (Except String CertifiedOut) := do
  let t0 ← IO.monoMsNow
  let (prepared, annotated) ← match prepareCertified source constants with
    | .ok p => pure p
    | .error e => return .error e
  log s!"source contracts ({if annotated then "semantic contracts" else "none"}): \
{(← IO.monoMsNow) - t0}ms"
  let installExtra := if binderData then installRecursors source prepared else []
  compileCertifiedPrepared prepared annotated workers log defaultRoles binderData keepAnnotator
    modeCheck deferModeCheck installExtra canonWorkers installWorkers

/-- Check that `addr` is a 32-byte address present in `artifact.consts`. -/
@[expose] def checkCircuitMetaAddr (artifact : Ixon.Env) (ctx : String) (addr : Address) :
    Except String Unit := do
  if addr.hash.size != 32 then
    throw s!"circuit_meta: {ctx} address must be 32 bytes, got {addr.hash.size}"
  unless artifact.consts.contains addr do
    throw s!"circuit_meta: {ctx} address {addr} is not present in artifact constants"

/-- Validate an Ixon §7 `CircuitMeta` payload against `artifact`: every address
referenced by `byAddress` and `guesses` (`subject`, `checker`, `theoremAddr`,
and optional `compAddr`) is 32 bytes and present in `artifact.consts`, and
`Ixon.CircuitMeta.serSection` round-trips canonically through
`Ixon.CircuitMeta.getSection` with exact EOF. -/
@[expose] def validateCircuitMeta (artifact : Ixon.Env) (cm : Ixon.CircuitMeta) :
    Except String Unit := do
  for (addr, _) in cm.byAddress do
    checkCircuitMetaAddr artifact "byAddress" addr
  for g in cm.guesses do
    checkCircuitMetaAddr artifact "guess.subject" g.subject
    checkCircuitMetaAddr artifact "guess.checker" g.checker
    checkCircuitMetaAddr artifact "guess.theorem" g.theoremAddr
    if let some ca := g.compAddr then
      checkCircuitMetaAddr artifact "guess.comp" ca
  let sec ← Ixon.CircuitMeta.serSection cm
  let cm' ← Ixon.runGetExact Ixon.CircuitMeta.getSection sec
  unless cm' == cm do
    throw "circuit_meta: §7 round-trip changed payload (non-canonical encoding)"
  let sec' ← Ixon.CircuitMeta.serSection cm'
  unless sec' == sec do
    throw "circuit_meta: §7 re-serialization is not canonical"

/-- Check anonymity consistency of optional §7 circuit metadata against a
post-`strip` artifact: an artifact with no named entries may not carry
diagnostic guess names. -/
@[expose] def checkCircuitMetaAnon (artifact : Ixon.Env) (cm? : Option Ixon.CircuitMeta) :
    Except String Unit :=
  match cm? with
  | none => .ok ()
  | some cm =>
    if artifact.named.isEmpty && cm.guesses.any (·.name.isSome) then
      .error "circuit_meta: anonymous artifact cannot carry diagnostic guess names"
    else
      .ok ()

/-- An input with semantic contracts is emitted only if its finalized artifact
validates too: `compileCertifiedPrepared` validates the compiled artifact, this
the finalized one. Whenever `circuitMeta? = some cm`, `validateCircuitMeta` runs
regardless of `annotated`. -/
@[expose] def validateFinalized (annotated : Bool) (modeCheck : ModeChecker) (artifact : Ixon.Env)
    (circuitMeta? : Option Ixon.CircuitMeta := none) :
    Except String Unit := do
  if annotated then
    let _ ← modeCheck artifact
  if let some cm := circuitMeta? then
    validateCircuitMeta artifact cm

/-- Whether `lc'` preserves the serialized bytes and decoded record of `lc`.
Identical uncached windows compare backing buffers directly without re-parsing;
all other representations compare both `rawBytes` and `get?`. -/
@[expose] def lazyConstantPreserved (lc lc' : Ixon.LazyConstant) : Bool :=
  if lc.off == lc'.off && lc.len == lc'.len &&
     lc.cache.isNone && lc'.cache.isNone &&
     lc.buf == lc'.buf then
    true
  else
    lc.rawBytes == lc'.rawBytes && lc.get? == lc'.get?

/-- Whether `artifact` preserves every constant (address, raw bytes, and decoded
record), blob, reducibility hint, root (`main`), assumption set, and existing
role binding of `ixe`. Applies to both finalized and `--anon`-stripped
artifacts. -/
@[expose] def finalizedExtendsAnon (ixe artifact : Ixon.Env) : Bool :=
  (ixe.consts.toList.all fun (a, lc) =>
    match artifact.consts.get? a with
    | some lc' => lazyConstantPreserved lc lc'
    | none => false) &&
  (ixe.blobs.toList.all fun (a, b) => artifact.blobs.get? a == some b) &&
  (ixe.anonHints.toList.all fun (a, h) => artifact.anonHints.get? a == some h) &&
  (artifact.main == ixe.main) &&
  (ixe.assumptions.toList.all fun a => artifact.assumptions.contains a) &&
  (artifact.assumptions.toList.all fun a => ixe.assumptions.contains a) &&
  (match ixe.roleBinding with
   | none => true
   | some b => artifact.roleBinding == some b)

/-- Whether `artifact` extends `ixe` while preserving every constant, blob,
reducibility hint, root (`main`), assumption set, existing role binding, and
every published entry's exact name and address in `named` (without altering
published addresses). For `--anon`-stripped artifacts, use
`finalizedExtendsAnon`. -/
@[expose] def finalizedExtends (ixe artifact : Ixon.Env) : Bool :=
  finalizedExtendsAnon ixe artifact &&
  (ixe.named.toList.all fun (n, d) =>
    match artifact.named.getKey? n, artifact.named.get? n with
    | some k, some d' => Ix.Name.beqRaw k n && d'.addr == d.addr
    | _, _ => false)

/-- Up to three recorded failures, root causes first (`Ix.Cli.rootCausesFirst`). -/
def recordedFailures (failures : Std.HashMap Ix.Name String) : String :=
  "; ".intercalate ((Ix.Cli.rootCausesFirst failures.toList).take 3 |>.map fun (n, e) =>
    s!"{n.pretty}: {(e.replace "\n" " ").take 200}")

/-- Compile `constList` with the certified Lean compiler and return its `CompilePhases`. -/
def compilePhasesOf (leanEnv : Lean.Environment)
    (constList : List (Lean.Name × Lean.ConstantInfo))
    (workers : Nat := 8) : IO CompilePhases := do
  let certOut ← IO.ofExcept (← compileCertified leanEnv constList workers (keepAnnotator := true))
  unless certOut.failures.isEmpty do
    let fMap := certOut.failures.toMap
    throw (IO.userError s!"compilePhasesOf: {fMap.size} constant(s) failed to compile: {recordedFailures fMap}")
  -- the compile's annotator, so that a definition compiled over the input later
  -- (`Ix.Commit.compileDef`) gets its binder data
  let rawEnv := { canonInput certOut.prepared.toArray workers with binderAnnotator? := certOut.annotator? }
  let condensed := Ix.Cert.blocksOf rawEnv
  return { rawEnv, condensed, compileEnv := certOut.env }

end Ix.CompileM

namespace Ix.RoleBinding.Compile

/-- The certified compiler as `finalize`'s backend: the role support and the
certificates are compiled with `Ix.Cert.compileReport`, and must compile
completely. `defaultRoles` as in `Ix.CompileM.compileCertifiedPrepared`; the binder
data come from IxCK's pass over the backend's prepared input, unless `binderData` is off. -/
def certifiedBackend (workers : Nat) (defaultRoles : Bool := true) (binderData : Bool := true)
    (modeCheck : Ix.CompileM.ModeChecker := Ix.CompileM.noModeChecker) : Backend := fun _source input => do
  let prepared ← IO.ofExcept input.prepare
  let annotated ← IO.ofExcept (Ix.CompileM.checkPreparedSource prepared)
  let out ← IO.ofExcept
    (← Ix.CompileM.compileCertifiedPrepared prepared annotated workers (defaultRoles := defaultRoles)
      (binderData := binderData) (modeCheck := modeCheck))
  unless out.failures.isEmpty do
    throw (IO.userError "artifact support: incomplete certified compilation")
  return out.env

end Ix.RoleBinding.Compile

namespace Ix.CompileM

/-- How `compileAndFinalize` gives records their binder data: while building each
record, from IxCK's pass over the input (`inline`, the default and what the compile
commands run: `Ix.CompileM.withBinderSection` with
`Ix.Compile.KernelAnnotate.annotator`); with every binder undecided (`off`, for
measurement); or as `off`, then by IxCK's pass over the finalized artifact, which is
then re-addressed (`post`, for comparison: `Ix.Compile.BinderData.apply`). -/
inductive BinderDataMode where
  | off | inline | post
  deriving BEq, Repr, Inhabited

/-- What `compileAndFinalize` made of a certified compile. -/
inductive Finalization where
  /-- Not finalized: a constant failed to compile, and a partial artifact was
  not allowed. -/
  | refused
  /-- `finalize`, `validateFinalized`, `checkCircuitMetaAnon`, or
  `Ixon.serEnvWithCircuitMeta` failed. -/
  | failed (error : String)
  /-- The finalized artifact, after `strip`, and its serialization (including
  any validated §7 circuit-metadata section). -/
  | done (artifact : Ixon.Env) (bytes : ByteArray)
  /-- The finalized artifact, after `strip`, streamed atomically to `outPath?`
  with its written byte count. -/
  | written (artifact : Ixon.Env) (bytesWritten : Nat)

/-- **The certified compile, finalized**, as the compile commands run it:
`compileCertified`; then, unless a constant failed and `allowPartial` is false,
the role support, certificates and binding (`Ix.RoleBinding.Compile.finalize`
with `certifiedBackend`, the certificate theorems from `certSource`), optional
§7 circuit-metadata production (`circuitMeta`), `validateFinalized`, `strip`,
`checkCircuitMetaAnon`, and `Ixon.serEnvWithCircuitMeta`. The outer error is the
compile's refusal. `log` receives each phase's time and the resident set size.
`defaultRoles` is off for another toolchain's export, as in
`compileCertifiedPrepared`; the finalized artifact's published role names are
then checked against its own binding (`checkFinalized`).

With `prefetch`, every role's certificate compile starts first, beside the
source compile (`Ix.RoleBinding.Compile.prefetchCertificates`): a compile of a
whole toolchain's library publishes every role, so `finalize` needs exactly
those certificates. The prefetch is always joined before returning, also on a
refusal or a failure, or when `finalize` needed other certificates: a task
still running when `main` returns would wait for subtasks that the runtime's
shutdown no longer runs.

Binder data (`binderData`): `inline` writes every record's section while the
record is built, and `finalize`'s generated theorem records get theirs from
IxCK's pass over the records before they are addressed. `post` finalizes
without data, then gives every record its section
(`Ix.Compile.BinderData.apply`, the artifact re-addressed) before
`validateFinalized`; `onBinders` receives the report and the artifact. A safe
record with an undecided binder (one whose datum the annotator cannot decide) fails
the compile; an unsafe or partial record keeps the undecided node.

With `defaultRoles`, `inline` and a current default table, a finalized artifact
whose table binds every role (a compile of the whole toolchain library) must be
bound at the default table's address: the default table is the one such a
compile generates. -/
def compileAndFinalize (source : Lean.Environment)
    (constants : List (Lean.Name × Lean.ConstantInfo)) (workers : Nat) (allowPartial : Bool)
    (log : String → IO Unit := fun _ => pure ())
    (certSource : IO Lean.Environment := Ix.RoleBinding.Compile.nativeCertSource)
    (strip : Ixon.Env → Ixon.Env := id) (defaultRoles : Bool := true)
    (prefetch : Bool := false) (binderData : BinderDataMode := .inline)
    (onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit := fun _ _ => pure ())
    (modeCheck : ModeChecker := noModeChecker)
    (limits : Ix.Kernel.Admission.Limits := Ix.Typing.typingLimits)
    (circuitMeta : CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta) :=
      fun _ _ => .ok none)
    (canonWorkers : Nat := workers)
    (installWorkers : Nat := workers)
    (outPath? : Option System.FilePath := none) :
    IO (Except String (CertifiedOut × Finalization)) := do
  let inline := binderData == .inline
  let backend := Ix.RoleBinding.Compile.certifiedBackend workers defaultRoles inline modeCheck
  let certificates? ← if prefetch then
      some <$> Ix.RoleBinding.Compile.prefetchCertificates backend certSource
    else pure none
  let run : IO (Except String (CertifiedOut × Finalization)) := do
    let out ← match ← compileCertified source constants workers log defaultRoles (binderData := inline)
        (modeCheck := modeCheck) (deferModeCheck := !inline || !defaultRoles)
        (canonWorkers := canonWorkers) (installWorkers := installWorkers) with
      | .ok out => pure out
      | .error e => return .error e
    log s!"rss after the compile: {← Ix.Cli.residentSetSize}"
    if !allowPartial && !out.failures.isEmpty then return .ok (out, .refused)
    try
      let t0 ← IO.monoMsNow
      let artifact ← Ix.RoleBinding.Compile.finalize backend source certSource
        (.plain constants) out.env limits (existing? := out.existing?)
        (prefetched? := certificates?) (binderData := inline)
      let tb ← IO.monoMsNow
      log s!"finalize: {tb - t0}ms, rss {← Ix.Cli.residentSetSize}"
      let artifact ← match binderData with
        | .post =>
          let (artifact, binders) ← IO.ofExcept (Ix.Compile.BinderData.apply artifact)
          log s!"binder data: {(← IO.monoMsNow) - tb}ms, rss {← Ix.Cli.residentSetSize}; \
            {binders.summary}"
          onBinders binders artifact
          let undecided := Ix.Compile.KernelAnnotate.undecidedSafe artifact workers
          unless undecided.isEmpty do
            throw (IO.userError s!"binder data: {undecided.size} safe record(s) with an undecided \
              binder")
          pure artifact
        | .inline =>
          -- the records `finalize` added (support, certificates, evidence) too
          let added : Array (Address × Ixon.LazyConstant) := artifact.consts.fold (init := #[])
            fun acc a lc => if out.env.consts.contains a then acc else acc.push (a, lc)
          let addedUndecided := added.filterMap fun (a, lc) => match lc.get? with
            | some c =>
              if !Ix.Compile.KernelAnnotate.unsafeOrPartial c &&
                  c.binders.any (·.nodes.any (·.isUndecided)) then some (toString a) else none
            | none => none
          let undecided := out.undecided ++ addedUndecided
          if defaultRoles && defaultRoleTableCurrent then
            if let some b := artifact.roleBinding then
              if let some t := Ix.Kernel.RoleTable.ofBytes b.bytes then
                if t.bound.size == Ix.Kernel.Role.all.length then
                  let d ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
                  unless b.address == d do
                    throw (IO.userError s!"role check failed: the compile binds every role in the \
                      table at {b.address}, not at the default table's address {d}")
          log s!"binder data: {undecided.size} safe record(s) with an undecided binder"
          for names in undecided.extract 0 20 do
            log s!"binder data: undecided binder in safe {names}"
          unless undecided.isEmpty do
            throw (IO.userError s!"binder data: {undecided.size} safe record(s) with an undecided \
              binder")
          pure artifact
        | .off => pure artifact
      let cm? ← IO.ofExcept (circuitMeta out artifact)
      IO.ofExcept (validateFinalized out.annotated modeCheck artifact cm?)
      let t1 ← IO.monoMsNow
      let artifact := strip artifact
      IO.ofExcept (checkCircuitMetaAnon artifact cm?)
      match outPath? with
      | none =>
        let bytes ← IO.ofExcept (Ixon.serEnvWithCircuitMeta artifact cm?)
        log s!"serialize ({bytes.size} bytes): {(← IO.monoMsNow) - t1}ms"
        return .ok (out, .done artifact bytes)
      | some outPath =>
        let writtenBytes ← IO.ofExcept (← Ix.RoleBinding.Compile.writeEnvAtomic outPath artifact cm? workers)
        log s!"serialize ({writtenBytes} bytes): {(← IO.monoMsNow) - t1}ms"
        return .ok (out, .written artifact writtenBytes)
    catch e => return .ok (out, .failed e.toString)
  try run
  finally
    if let some (_, task) := certificates? then
      let _ ← IO.wait task

end Ix.CompileM

end
