module
import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas
import all Init.Util
import all Ix.Common
import all Ix.Environment
import all IxCK.Kernel.Key
public import Ix.Cert.Compile
public import Ix.Compile.ReadyCompile
public import Ix.Typing
public import Ix.RoleBinding.Compile
public import Ix.Cli.Common
public import Ix.Compile.BinderData
public import Ix.Compile.KernelAnnotate
public import Ix.EnvScope
public import Ix.RoleEvidence
public import Ix.Address.Admission
public import IxCK.Kernel.Admission
public import IxCK.Kernel.Verify.Cached.Reference
public import Ix.LeanIngress.Collapse
public import IxCK.Kernel.Verify.Frontend.InModelProjRec
public import Ix.GraphM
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

/-- Release a large arena or environment (`CompileState`, `Ixon.Env`,
`Ix.Environment`, `Lean.Environment`) synchronously before returning an
already-completed task so freed pages return to the OS before the next
compilation or live-verification phase allocates on top of them. -/
private def dropAsync (α : Type) (x : α) : IO (Task (Except IO.Error Unit)) := do
  let _ ← keepAlive α x
  pure (Task.pure (.ok ()))

/-- **The certified compiler's input**: the canonical environment of a prepared
list, canonicalized on `workers` tasks over consecutive slices, joined in order. -/
def canonInput (consts : Array (Lean.Name × Lean.ConstantInfo)) (workers : Nat) :
    Ix.Environment :=
  let size := max 1 ((consts.size + workers - 1) / workers)
  let tasks := (Ix.CanonM.chunks consts size).map fun part =>
    Task.spawn fun _ => Ix.CanonM.canonChunk part
  { consts := tasks.foldl (init := Std.HashMap.emptyWithCapacity consts.size) fun m t =>
      t.get.foldl (fun m (n, c) => m.insert n c) m }

/-- Shared-names `canonInput`: pre-canonicalizes all `Lean.Name`s onto compact
contiguous pages before parallel `Ix.Expr` canonicalization so surviving
`Ix.Name`s never pin freed `Ix.Expr` pages in RSS (`canonInput_eq_shared`). -/
@[expose] def canonInputShared (consts : Array (Lean.Name × Lean.ConstantInfo)) (workers : Nat) :
    Ix.Environment :=
  let sharedNames := Ix.CanonM.preseedNames consts workers
  let size := max 1 ((consts.size + workers - 1) / workers)
  let tasks := (Ix.CanonM.chunks consts size).map fun part =>
    Task.spawn fun _ => Ix.CanonM.canonChunkWith sharedNames part
  { consts := tasks.foldl (init := Std.HashMap.emptyWithCapacity consts.size) fun m t =>
      t.get.foldl (fun m (n, c) => m.insert n c) m }

private theorem task_get_spawn_canon {α : Type} (fn : Unit → α) (prio : Task.Priority) :
    (Task.spawn fn prio).get = fn () := rfl

@[csimp] theorem canonInput_eq_shared : @canonInput = @canonInputShared := by
  funext consts workers
  unfold canonInput canonInputShared
  dsimp only
  congr 1
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, Array.toList_map,
      List.foldl_map, List.foldl_map]
  simp only [task_get_spawn_canon, Ix.CanonM.canonChunkWith_eq]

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
    (installExtra : List (Lean.Name × Lean.ConstantInfo) := []) :
    IO (Except String CertifiedOut) := do
  let t0 ← IO.monoMsNow
  let env ← IO.lazyPure fun _ => canonInput prepared.toArray workers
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
        IO.lazyPure fun _ => canonInput (prepared ++ installExtra).toArray workers
      unless installExtra.isEmpty do
        log s!"binder data: {installExtra.length} recursor(s) and their closure installed beside \
          the input"
      let task ← Ix.Compile.KernelAnnotate.installTask installEnv pre workers abandon
      install? := some task
      env := { env with binderAnnotator? := some (Ix.Compile.KernelAnnotate.annotator env task) }
  else if annotated then
    env := { env with binderAnnotator? := some (Ix.Compile.BinderData.modeOnlyAnnotator env) }
  let t1 ← IO.monoMsNow
  let report ← try
    (·.1) <$> Ix.Compile.ReadyCompile.reportIO { workers, lookahead := 8192 } env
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
  let _ ← dropAsync _ env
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
    (modeCheck : ModeChecker := noModeChecker) (deferModeCheck : Bool := false) :
    IO (Except String CertifiedOut) := do
  let t0 ← IO.monoMsNow
  let (prepared, annotated) ← match prepareCertified source constants with
    | .ok p => pure p
    | .error e => return .error e
  log s!"source contracts ({if annotated then "semantic contracts" else "none"}): \
{(← IO.monoMsNow) - t0}ms"
  let installExtra := if binderData then installRecursors source prepared else []
  compileCertifiedPrepared prepared annotated workers log defaultRoles binderData keepAnnotator
    modeCheck deferModeCheck installExtra

/-- Check that `addr` is a 64-byte address present in `artifact.consts`. -/
@[expose] def checkCircuitMetaAddr (artifact : Ixon.Env) (ctx : String) (addr : Address) :
    Except String Unit := do
  if addr.hash.size != 64 then
    throw s!"circuit_meta: {ctx} address must be 64 bytes, got {addr.hash.size}"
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

private theorem byteArray_beq_eq_ix (a b : ByteArray) :
    ByteArray.beq a b = (a == b) := by
  rcases a with ⟨ad⟩; rcases b with ⟨bd⟩; rfl

@[expose, inline] def optByteArrayBeq (x : Option ByteArray) (b : ByteArray) : Bool :=
  match x with
  | some a => ByteArray.beq a b
  | none => false

private theorem optByteArrayBeq_eq (x : Option ByteArray) (b : ByteArray) :
    optByteArrayBeq x b = (x == some b) := by
  cases x with
  | none => rfl
  | some a => exact byteArray_beq_eq_ix a b

/-- Zero-copy `lazyConstantPreserved`: uses `withPtrEq` + `ByteArray.beq` (`lean_sarray_dec_eq`)
instead of `instBEqByteArray_ix.beq` (which unpacked `.data` into boxed `Array UInt8` copies!)
(`lazyConstantPreserved_eq_fast`). -/
@[expose] def lazyConstantPreservedFast (lc lc' : Ixon.LazyConstant) : Bool :=
  if lc.off == lc'.off && lc.len == lc'.len &&
     lc.cache.isNone && lc'.cache.isNone &&
     withPtrEq lc.buf lc'.buf (fun _ => ByteArray.beq lc.buf lc'.buf)
       (fun h => by rw [h]; exact beq_self_eq_true lc'.buf.data) then
    true
  else
    ByteArray.beq lc.rawBytes lc'.rawBytes && lc.get? == lc'.get?

@[csimp] theorem lazyConstantPreserved_eq_fast :
    @lazyConstantPreserved = @lazyConstantPreservedFast := by
  funext lc lc'
  unfold lazyConstantPreserved lazyConstantPreservedFast
  show (if lc.off == lc'.off && lc.len == lc'.len &&
      lc.cache.isNone && lc'.cache.isNone &&
      lc.buf == lc'.buf then true
    else lc.rawBytes == lc'.rawBytes && lc.get? == lc'.get?) =
    (if lc.off == lc'.off && lc.len == lc'.len &&
      lc.cache.isNone && lc'.cache.isNone &&
      ByteArray.beq lc.buf lc'.buf then true
    else ByteArray.beq lc.rawBytes lc'.rawBytes && lc.get? == lc'.get?)
  simp only [byteArray_beq_eq_ix]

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

private theorem task_get_spawn_cc {α : Type} (fn : Unit → α) (prio : Task.Priority) :
    (Task.spawn fn prio).get = fn () := rfl

private theorem array_all_flatten_cc {α : Type} (p : α → Bool) (xss : Array (Array α)) :
    xss.flatten.all p = xss.all (fun xs => xs.all p) := by
  cases h : xss.all (fun xs => xs.all p) with
  | true =>
    rw [Array.all_eq_true_iff_forall_mem] at h ⊢
    intro x hx
    rw [Array.mem_flatten] at hx
    obtain ⟨xs, hxs, hx⟩ := hx
    exact (Array.all_eq_true_iff_forall_mem.mp (h xs hxs)) x hx
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have hall : xss.all (fun xs => xs.all p) = true := by
      rw [Array.all_eq_true_iff_forall_mem]
      intro xs hxs
      rw [Array.all_eq_true_iff_forall_mem]
      intro x hx
      exact (Array.all_eq_true_iff_forall_mem.mp ht) x (Array.mem_flatten.mpr ⟨xs, hxs, hx⟩)
    rw [hall] at h; cases h

/-- Parallel `xs.toList.all p` evaluated on `width` contiguous chunks. -/
@[expose] def parAll {α : Type} (width : Nat) (p : α → Bool) (xs : Array α) : Bool :=
  let width := max 1 width
  let n := xs.size
  let size := (n + width - 1) / width
  let chunks := if size == 0 then 0 else (n + size - 1) / size
  let tasks := (Array.range chunks).map fun c =>
    Task.spawn fun _ => (xs.extract (c * size) ((c + 1) * size)).all p
  tasks.all (·.get)

private theorem parAll_eq_array {α : Type} (width : Nat) (p : α → Bool) (xs : Array α) :
    parAll width p xs = xs.all p := by
  unfold parAll
  dsimp only
  have hw : 0 < max 1 width := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 width)
  have hcover := Ix.Compile.Parallel.chunks_cover xs.size (max 1 width) hw
  have hflat := Ix.Compile.Parallel.slices_flatten xs ((xs.size + max 1 width - 1) / max 1 width)
    (if ((xs.size + max 1 width - 1) / max 1 width == 0) = true then 0
     else (xs.size + (xs.size + max 1 width - 1) / max 1 width - 1) / ((xs.size + max 1 width - 1) / max 1 width))
  rw [Array.extract_eq_self_of_le hcover] at hflat
  conv => rhs; rw [← hflat, array_all_flatten_cc]
  simp only [Array.all_map, Function.comp_def, task_get_spawn_cc]

private theorem parAll_eq_toList {α : Type} (width : Nat) (p : α → Bool) (xs : Array α) :
    parAll width p xs = xs.toList.all p := by
  rw [parAll_eq_array]
  cases h : xs.toList.all p with
  | true =>
    rw [Array.all_eq_true_iff_forall_mem]
    intro x hx
    exact List.all_eq_true.mp h x (Array.mem_toList_iff.mpr hx)
  | false =>
    apply Bool.eq_false_iff.mpr
    intro ht
    have hl : xs.toList.all p = true := List.all_eq_true.mpr fun x hx =>
      (Array.all_eq_true_iff_forall_mem.mp ht) x (Array.mem_toList_iff.mp hx)
    rw [hl] at h; cases h

private theorem parAll_hashMap_eq_toList {α β : Type} [BEq α] [Hashable α]
    (width : Nat) (p : α × β → Bool) (m : Std.HashMap α β) :
    parAll width p m.toArray = m.toList.all p := by
  rw [parAll_eq_toList, ← Std.HashMap.toArray_toList, List.toList_toArray]

private theorem parAll_hashSet_eq_toList {α : Type} [BEq α] [Hashable α]
    (width : Nat) (p : α → Bool) (s : Std.HashSet α) :
    parAll width p s.toArray = s.toList.all p := by
  rw [parAll_eq_toList, ← Std.HashSet.toArray_toList, List.toList_toArray]

/-- Parallel `finalizedExtendsAnon` (`finalizedExtendsAnon_eq_par`). -/
@[expose] def finalizedExtendsAnonPar (ixe artifact : Ixon.Env) : Bool :=
  let constsTask := Task.spawn fun _ =>
    parAll 256 (fun (a, lc) =>
      match artifact.consts.get? a with
      | some lc' => lazyConstantPreserved lc lc'
      | none => false) ixe.consts.toArray
  let blobsTask := Task.spawn fun _ =>
    parAll 64 (fun (a, b) => optByteArrayBeq (artifact.blobs.get? a) b) ixe.blobs.toArray
  let hintsTask := Task.spawn fun _ =>
    parAll 64 (fun (a, h) => artifact.anonHints.get? a == some h) ixe.anonHints.toArray
  let rest :=
    (artifact.main == ixe.main) &&
    (ixe.assumptions.toList.all fun a => artifact.assumptions.contains a) &&
    (artifact.assumptions.toList.all fun a => ixe.assumptions.contains a) &&
    (match ixe.roleBinding with
     | none => true
     | some b => artifact.roleBinding == some b)
  constsTask.get && blobsTask.get && hintsTask.get && rest

@[csimp] theorem finalizedExtendsAnon_eq_par : @finalizedExtendsAnon = @finalizedExtendsAnonPar := by
  funext ixe artifact
  unfold finalizedExtendsAnon finalizedExtendsAnonPar
  simp only [task_get_spawn_cc, parAll_hashMap_eq_toList, optByteArrayBeq_eq, Bool.and_assoc]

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

/-- Parallel `finalizedExtends` (`finalizedExtends_eq_par`). -/
@[expose] def finalizedExtendsPar (ixe artifact : Ixon.Env) : Bool :=
  let namedTask := Task.spawn fun _ =>
    parAll 64 (fun (n, d) =>
      match artifact.named.getKey? n, artifact.named.get? n with
      | some k, some d' => Ix.Name.beqRaw k n && d'.addr == d.addr
      | _, _ => false) ixe.named.toArray
  finalizedExtendsAnon ixe artifact && namedTask.get

@[csimp] theorem finalizedExtends_eq_par : @finalizedExtends = @finalizedExtendsPar := by
  funext ixe artifact
  unfold finalizedExtends finalizedExtendsPar
  simp only [task_get_spawn_cc, parAll_hashMap_eq_toList]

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
  /-- `finalize`, `validateFinalized`, `checkCircuitMetaAnon`, live R56
  certification checks, `Ixon.serEnvWithCircuitMeta`, or decoded round-trip
  verification failed. -/
  | failed (error : String)
  /-- The finalized artifact, after `strip`, and its serialization (including
  any validated §7 circuit-metadata section). -/
  | done (artifact : Ixon.Env) (bytes : ByteArray)

/-! ## Live R56 certification checks (`module`-visible mirror of `Ix.Cert.*`)

`Ix.CompileCertified` is a `module` file (required by all CLI callers), whereas
`Ix.Cert.CompileCorrect` and `Ix.Cert.RoleClosure` are non-`module` proof files.
These pure, total definitions execute the exact same boolean/except checks live
inside `compileAndFinalize`, and `Ix.Cert.CompileWritten` proves their exact
equality with `Ix.Cert.artifactCheck`, `Ix.Cert.RoleClosure.roleEvidenceCheck`,
`Ix.Cert.aliasFiberAuditCheck`, and `Ix.Cert.finalizeExtendsCheck`. -/

namespace LiveChecks

open Ix.Kernel Ix.Kernel.Reader

@[expose] def recordAt (ixe : Ixon.Env) (a : Address) : Option Ixon.Constant :=
  (ixe.consts.get? a).bind (·.get?)

@[expose] def ownerOf (a : Address) (c : Ixon.Constant) : Address :=
  match c.info with
  | .dPrj p => p.block
  | .iPrj p => p.block
  | .rPrj p => p.block
  | .cPrj p => p.block
  | _ => a

@[expose] def keyRoles {md : Ix.Kernel.Mode} (ks : List (Ix.Kernel.Key md)) : List Ix.Kernel.Role :=
  ks.filterMap fun
    | .role r => some r
    | _ => none

@[expose] def groundRoles (r : Ix.Kernel.Role) : List Ix.Kernel.Role :=
  let k : Ix.Kernel.Key .anon := Ix.Kernel.roleKey r
  if Ix.Kernel.natOpNames.contains k || Ix.Kernel.natDivModNames.contains k then
    keyRoles (Ix.Kernel.natOpDeps k)
  else []

@[expose] def literalRoles (c : Ixon.Constant) : List Ix.Kernel.Role :=
  let kinds := Ix.Kernel.Reader.literalKinds c
  keyRoles (if kinds.2 then (Ix.Kernel.Reader.strLitSupportNames : List (Ix.Kernel.Key .anon))
    else if kinds.1 then Ix.Kernel.Reader.natLitSupportNames else [])

@[expose] def storedRecords (ixe : Ixon.Env) : Array (Address × Ixon.Constant) :=
  ixe.consts.toArray.filterMap fun (a, lc) => lc.get?.map (a, ·)

@[expose] def artifactRecIndex (ixe : Ixon.Env) : Ix.Kernel.Reader.RecIndex :=
  Ix.Kernel.Reader.buildIndex (recordAt ixe) (storedRecords ixe)

@[expose] def projAtOf (ixe : Ixon.Env) : Std.HashMap (Ix.Kernel.ConstRef Address) Address :=
  ixe.consts.fold (init := {}) fun m a lc =>
    match lc.get? with
    | some c =>
      match c.info with
      | .dPrj p => m.insert (.member p.block p.idx.toNat) a
      | _ => m
    | none => m

@[expose] def nameEq : Ix.Name → Ix.Name → Bool
  | .anonymous h, .anonymous h' => h == h'
  | .str p s h, .str p' s' h' => h == h' && s == s' && nameEq p p'
  | .num p i h, .num p' i' h' => h == h' && i == i' && nameEq p p'
  | _, _ => false

@[expose] def refsOf (ci : Ix.ConstantInfo) : Ix.Set Ix.Name :=
  (Ix.GraphM.run { consts := {} } .init (Ix.graphConst ci)).1

@[expose] def hasStrLit : Ix.Expr → Bool
  | .lit (.strVal _) _ => true
  | .app f a _ => hasStrLit f || hasStrLit a
  | .lam _ t b _ _ | .forallE _ t b _ _ => hasStrLit t || hasStrLit b
  | .letE _ t v b _ _ => hasStrLit t || hasStrLit v || hasStrLit b
  | .mdata _ e _ | .proj _ _ e _ => hasStrLit e
  | _ => false

@[expose] def hasStrLitGo (e : Ix.Expr) (seen : Std.HashSet Ix.Compile.ExactKey.ExprKey) :
    Bool × Std.HashSet Ix.Compile.ExactKey.ExprKey :=
  match e with
  | .lit (.strVal _) _ => (true, seen)
  | .app f a _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasStrLitGo f seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasStrLitGo a r1.2
        if r2.1 then (true, r2.2) else (false, r2.2.insert ⟨e⟩)
  | .lam _ t b _ _ | .forallE _ t b _ _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasStrLitGo t seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasStrLitGo b r1.2
        if r2.1 then (true, r2.2) else (false, r2.2.insert ⟨e⟩)
  | .letE _ t v b _ _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasStrLitGo t seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasStrLitGo v r1.2
        if r2.1 then (true, r2.2)
        else
          let r3 := hasStrLitGo b r2.2
          if r3.1 then (true, r3.2) else (false, r3.2.insert ⟨e⟩)
  | .mdata _ x _ | .proj _ _ x _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasStrLitGo x seen
      if r1.1 then (true, r1.2) else (false, r1.2.insert ⟨e⟩)
  | _ => (false, seen)

private theorem hasStrLitGo_spec (e : Ix.Expr) (seen : Std.HashSet Ix.Compile.ExactKey.ExprKey)
    (hseen : ∀ x, seen.contains ⟨x⟩ = true → hasStrLit x = false) :
    (hasStrLitGo e seen).1 = hasStrLit e ∧
    (∀ x, (hasStrLitGo e seen).2.contains ⟨x⟩ = true → hasStrLit x = false) := by
  induction e generalizing seen with
  | lit l _ => cases l <;> exact ⟨rfl, hseen⟩
  | bvar _ _ | fvar _ _ | mvar _ _ | sort _ _ | const _ _ _ => exact ⟨rfl, hseen⟩
  | app f a h ihf iha =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hf1, hf2⟩ := ihf seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasStrLit, hf1 ▸ h1], hf2⟩
      · rename_i h1
        have hfFalse : hasStrLit f = false := by cases hf : hasStrLit f <;> simp_all
        have ⟨ha1, ha2⟩ := iha (hasStrLitGo f seen).2 hf2
        split
        · rename_i h2
          exact ⟨by simp [hasStrLit, ha1 ▸ h2], ha2⟩
        · rename_i h2
          have haFalse : hasStrLit a = false := by cases ha : hasStrLit a <;> simp_all
          have heFalse : hasStrLit (.app f a h) = false := by simp [hasStrLit, hfFalse, haFalse]
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases Bool.or_eq_true _ _ |>.mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact ha2 x hold
  | lam n t b bi h iht ihb =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasStrLit, ht1 ▸ h1], ht2⟩
      · rename_i h1
        have htFalse : hasStrLit t = false := by cases ht : hasStrLit t <;> simp_all
        have ⟨hb1, hb2⟩ := ihb (hasStrLitGo t seen).2 ht2
        split
        · rename_i h2
          exact ⟨by simp [hasStrLit, hb1 ▸ h2], hb2⟩
        · rename_i h2
          have hbFalse : hasStrLit b = false := by cases hb : hasStrLit b <;> simp_all
          have heFalse : hasStrLit (.lam n t b bi h) = false := by simp [hasStrLit, htFalse, hbFalse]
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases Bool.or_eq_true _ _ |>.mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact hb2 x hold
  | forallE n t b bi h iht ihb =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasStrLit, ht1 ▸ h1], ht2⟩
      · rename_i h1
        have htFalse : hasStrLit t = false := by cases ht : hasStrLit t <;> simp_all
        have ⟨hb1, hb2⟩ := ihb (hasStrLitGo t seen).2 ht2
        split
        · rename_i h2
          exact ⟨by simp [hasStrLit, hb1 ▸ h2], hb2⟩
        · rename_i h2
          have hbFalse : hasStrLit b = false := by cases hb : hasStrLit b <;> simp_all
          have heFalse : hasStrLit (.forallE n t b bi h) = false := by simp [hasStrLit, htFalse, hbFalse]
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases Bool.or_eq_true _ _ |>.mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact hb2 x hold
  | letE n t v b nd h iht ihv ihb =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasStrLit, ht1 ▸ h1], ht2⟩
      · rename_i h1
        have htFalse : hasStrLit t = false := by cases ht : hasStrLit t <;> simp_all
        have ⟨hv1, hv2⟩ := ihv (hasStrLitGo t seen).2 ht2
        split
        · rename_i h2
          exact ⟨by simp [hasStrLit, hv1 ▸ h2], hv2⟩
        · rename_i h2
          have hvFalse : hasStrLit v = false := by cases hv : hasStrLit v <;> simp_all
          have ⟨hb1, hb2⟩ := ihb (hasStrLitGo v (hasStrLitGo t seen).2).2 hv2
          split
          · rename_i h3
            exact ⟨by simp [hasStrLit, hb1 ▸ h3], hb2⟩
          · rename_i h3
            have hbFalse : hasStrLit b = false := by cases hb : hasStrLit b <;> simp_all
            have heFalse : hasStrLit (.letE n t v b nd h) = false := by
              simp [hasStrLit, htFalse, hvFalse, hbFalse]
            refine ⟨heFalse.symm, fun x hx => ?_⟩
            rw [Std.HashSet.contains_insert] at hx
            rcases Bool.or_eq_true _ _ |>.mp hx with heq | hold
            · cases (eq_of_beq heq); exact heFalse
            · exact hb2 x hold
  | mdata md x h ihx =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hx1, hx2⟩ := ihx seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasStrLit, hx1 ▸ h1], hx2⟩
      · rename_i h1
        have hxFalse : hasStrLit x = false := by cases hxx : hasStrLit x <;> simp_all
        have heFalse : hasStrLit (.mdata md x h) = false := by simp [hasStrLit, hxFalse]
        refine ⟨heFalse.symm, fun y hy => ?_⟩
        rw [Std.HashSet.contains_insert] at hy
        rcases Bool.or_eq_true _ _ |>.mp hy with heq | hold
        · cases (eq_of_beq heq); exact heFalse
        · exact hx2 y hold
  | proj n i x h ihx =>
    unfold hasStrLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hx1, hx2⟩ := ihx seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasStrLit, hx1 ▸ h1], hx2⟩
      · rename_i h1
        have hxFalse : hasStrLit x = false := by cases hxx : hasStrLit x <;> simp_all
        have heFalse : hasStrLit (.proj n i x h) = false := by simp [hasStrLit, hxFalse]
        refine ⟨heFalse.symm, fun y hy => ?_⟩
        rw [Std.HashSet.contains_insert] at hy
        rcases Bool.or_eq_true _ _ |>.mp hy with heq | hold
        · cases (eq_of_beq heq); exact heFalse
        · exact hx2 y hold

@[expose] def hasStrLitFast (e : Ix.Expr) : Bool :=
  (hasStrLitGo e {}).1

@[csimp] theorem hasStrLit_eq_fast : @hasStrLit = @hasStrLitFast := by
  funext e
  exact ((hasStrLitGo_spec e {} (by intro x hx; simp at hx)).1).symm

@[expose] def hasNatLit : Ix.Expr → Bool
  | .lit (.natVal _) _ => true
  | .app f a _ => hasNatLit f || hasNatLit a
  | .lam _ t b _ _ | .forallE _ t b _ _ => hasNatLit t || hasNatLit b
  | .letE _ t v b _ _ => hasNatLit t || hasNatLit v || hasNatLit b
  | .mdata _ e _ | .proj _ _ e _ => hasNatLit e
  | _ => false

@[expose] def hasNatLitGo (e : Ix.Expr) (seen : Std.HashSet Ix.Compile.ExactKey.ExprKey) :
    Bool × Std.HashSet Ix.Compile.ExactKey.ExprKey :=
  match e with
  | .lit (.natVal _) _ => (true, seen)
  | .app f a _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasNatLitGo f seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasNatLitGo a r1.2
        if r2.1 then (true, r2.2) else (false, r2.2.insert ⟨e⟩)
  | .lam _ t b _ _ | .forallE _ t b _ _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasNatLitGo t seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasNatLitGo b r1.2
        if r2.1 then (true, r2.2) else (false, r2.2.insert ⟨e⟩)
  | .letE _ t v b _ _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasNatLitGo t seen
      if r1.1 then (true, r1.2)
      else
        let r2 := hasNatLitGo v r1.2
        if r2.1 then (true, r2.2)
        else
          let r3 := hasNatLitGo b r2.2
          if r3.1 then (true, r3.2) else (false, r3.2.insert ⟨e⟩)
  | .mdata _ x _ | .proj _ _ x _ =>
    if seen.contains ⟨e⟩ then (false, seen)
    else
      let r1 := hasNatLitGo x seen
      if r1.1 then (true, r1.2) else (false, r1.2.insert ⟨e⟩)
  | _ => (false, seen)

private theorem hasNatLitGo_spec (e : Ix.Expr) (seen : Std.HashSet Ix.Compile.ExactKey.ExprKey)
    (hseen : ∀ x, seen.contains ⟨x⟩ = true → hasNatLit x = false) :
    (hasNatLitGo e seen).1 = hasNatLit e ∧
    (∀ x, (hasNatLitGo e seen).2.contains ⟨x⟩ = true → hasNatLit x = false) := by
  induction e generalizing seen with
  | lit l _ => cases l <;> exact ⟨rfl, hseen⟩
  | bvar _ _ | fvar _ _ | mvar _ _ | sort _ _ | const _ _ _ => exact ⟨rfl, hseen⟩
  | app f a h ihf iha =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hf1, hf2⟩ := ihf seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasNatLit, hf1 ▸ h1], hf2⟩
      · rename_i h1
        have hfFalse : hasNatLit f = false := by cases hf : hasNatLit f <;> simp_all
        have ⟨ha1, ha2⟩ := iha (hasNatLitGo f seen).2 hf2
        split
        · rename_i h2
          exact ⟨by simp [hasNatLit, ha1 ▸ h2], ha2⟩
        · rename_i h2
          have haFalse : hasNatLit a = false := by cases ha : hasNatLit a <;> simp_all
          have heFalse : hasNatLit (.app f a h) = false := by simp [hasNatLit, hfFalse, haFalse]
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases Bool.or_eq_true _ _ |>.mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact ha2 x hold
  | lam n t b bi h iht ihb =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasNatLit, ht1 ▸ h1], ht2⟩
      · rename_i h1
        have htFalse : hasNatLit t = false := by cases ht : hasNatLit t <;> simp_all
        have ⟨hb1, hb2⟩ := ihb (hasNatLitGo t seen).2 ht2
        split
        · rename_i h2
          exact ⟨by simp [hasNatLit, hb1 ▸ h2], hb2⟩
        · rename_i h2
          have hbFalse : hasNatLit b = false := by cases hb : hasNatLit b <;> simp_all
          have heFalse : hasNatLit (.lam n t b bi h) = false := by simp [hasNatLit, htFalse, hbFalse]
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases Bool.or_eq_true _ _ |>.mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact hb2 x hold
  | forallE n t b bi h iht ihb =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasNatLit, ht1 ▸ h1], ht2⟩
      · rename_i h1
        have htFalse : hasNatLit t = false := by cases ht : hasNatLit t <;> simp_all
        have ⟨hb1, hb2⟩ := ihb (hasNatLitGo t seen).2 ht2
        split
        · rename_i h2
          exact ⟨by simp [hasNatLit, hb1 ▸ h2], hb2⟩
        · rename_i h2
          have hbFalse : hasNatLit b = false := by cases hb : hasNatLit b <;> simp_all
          have heFalse : hasNatLit (.forallE n t b bi h) = false := by simp [hasNatLit, htFalse, hbFalse]
          refine ⟨heFalse.symm, fun x hx => ?_⟩
          rw [Std.HashSet.contains_insert] at hx
          rcases Bool.or_eq_true _ _ |>.mp hx with heq | hold
          · cases (eq_of_beq heq); exact heFalse
          · exact hb2 x hold
  | letE n t v b nd h iht ihv ihb =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨ht1, ht2⟩ := iht seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasNatLit, ht1 ▸ h1], ht2⟩
      · rename_i h1
        have htFalse : hasNatLit t = false := by cases ht : hasNatLit t <;> simp_all
        have ⟨hv1, hv2⟩ := ihv (hasNatLitGo t seen).2 ht2
        split
        · rename_i h2
          exact ⟨by simp [hasNatLit, hv1 ▸ h2], hv2⟩
        · rename_i h2
          have hvFalse : hasNatLit v = false := by cases hv : hasNatLit v <;> simp_all
          have ⟨hb1, hb2⟩ := ihb (hasNatLitGo v (hasNatLitGo t seen).2).2 hv2
          split
          · rename_i h3
            exact ⟨by simp [hasNatLit, hb1 ▸ h3], hb2⟩
          · rename_i h3
            have hbFalse : hasNatLit b = false := by cases hb : hasNatLit b <;> simp_all
            have heFalse : hasNatLit (.letE n t v b nd h) = false := by
              simp [hasNatLit, htFalse, hvFalse, hbFalse]
            refine ⟨heFalse.symm, fun x hx => ?_⟩
            rw [Std.HashSet.contains_insert] at hx
            rcases Bool.or_eq_true _ _ |>.mp hx with heq | hold
            · cases (eq_of_beq heq); exact heFalse
            · exact hb2 x hold
  | mdata md x h ihx =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hx1, hx2⟩ := ihx seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasNatLit, hx1 ▸ h1], hx2⟩
      · rename_i h1
        have hxFalse : hasNatLit x = false := by cases hxx : hasNatLit x <;> simp_all
        have heFalse : hasNatLit (.mdata md x h) = false := by simp [hasNatLit, hxFalse]
        refine ⟨heFalse.symm, fun y hy => ?_⟩
        rw [Std.HashSet.contains_insert] at hy
        rcases Bool.or_eq_true _ _ |>.mp hy with heq | hold
        · cases (eq_of_beq heq); exact heFalse
        · exact hx2 y hold
  | proj n i x h ihx =>
    unfold hasNatLitGo
    dsimp only
    split
    · rename_i hmem
      exact ⟨(hseen _ hmem).symm, hseen⟩
    · have ⟨hx1, hx2⟩ := ihx seen hseen
      split
      · rename_i h1
        exact ⟨by simp [hasNatLit, hx1 ▸ h1], hx2⟩
      · rename_i h1
        have hxFalse : hasNatLit x = false := by cases hxx : hasNatLit x <;> simp_all
        have heFalse : hasNatLit (.proj n i x h) = false := by simp [hasNatLit, hxFalse]
        refine ⟨heFalse.symm, fun y hy => ?_⟩
        rw [Std.HashSet.contains_insert] at hy
        rcases Bool.or_eq_true _ _ |>.mp hy with heq | hold
        · cases (eq_of_beq heq); exact heFalse
        · exact hx2 y hold

@[expose] def hasNatLitFast (e : Ix.Expr) : Bool :=
  (hasNatLitGo e {}).1

@[csimp] theorem hasNatLit_eq_fast : @hasNatLit = @hasNatLitFast := by
  funext e
  exact ((hasNatLitGo_spec e {} (by intro x hx; simp at hx)).1).symm

@[expose] def termsOf : Ix.ConstantInfo → List Ix.Expr
  | .defnInfo v => [v.cnst.type, v.value]
  | .thmInfo v => [v.cnst.type, v.value]
  | .opaqueInfo v => [v.cnst.type, v.value]
  | .recInfo v => v.cnst.type :: v.rules.toList.map (·.rhs)
  | ci => [ci.getCnst.type]

@[expose] def supportNames (keys : List (Ix.Kernel.Key .source)) : Array Ix.Name :=
  keys.toArray.map fun k => Ix.Name.fromLeanName (Ix.RoleEvidence.toLeanName k)

@[expose] def literalSupport (ci : Ix.ConstantInfo) : Array Ix.Name :=
  if (termsOf ci).any hasStrLit then supportNames Ix.Kernel.Reader.strLitSupportNames
  else if (termsOf ci).any hasNatLit then supportNames Ix.Kernel.Reader.natLitSupportNames
  else #[]

@[expose] def recursorsByBlock (env : Ix.Environment) : Ix.Map Ix.Name (Array (Ix.Name × Ix.Name)) :=
  env.consts.fold (init := {}) fun m n ci =>
    match ci with
    | .recInfo rv =>
      match rv.all[0]? with
      | some first => m.insert first ((m.getD first #[]).push (first, n))
      | none => m
    | _ => m

@[expose] def dependencies (recursors : Ix.Map Ix.Name (Array (Ix.Name × Ix.Name)))
    (ci : Ix.ConstantInfo) : Array Ix.Name :=
  (refsOf ci).toArray ++ literalSupport ci ++
    match ci with
    | .inductInfo v =>
      v.all ++ match v.all[0]? with
        | some first => ((recursors.getD first #[]).filter (nameEq ·.1 first)).map (·.2)
        | none => #[]
    | .recInfo rv => rv.all
    | _ => #[]

@[expose] def closureStep (env : Ix.Environment) (recursors : Ix.Map Ix.Name (Array (Ix.Name × Ix.Name))) :
    Ix.Set Ix.Name × List Ix.Name → (Ix.Set Ix.Name × List Ix.Name) ⊕ Ix.Set Ix.Name
  | (seen, []) => .inr seen
  | (seen, n :: todo) =>
    if seen.contains n then .inl (seen, todo)
    else match env.consts.get? n with
      | none => .inl (seen, todo)
      | some ci => .inl (seen.insert n, (dependencies recursors ci).toList ++ todo)

@[expose] def closure (env : Ix.Environment) (roots : List Ix.Name) : Ix.Environment :=
  let seen := Id.run (repeatM (fun s => pure (closureStep env (recursorsByBlock env) s)) (∅, roots))
  { consts := env.consts.filter fun n _ => seen.contains n }

private local instance : EquivBEq Ix.Name where
  symm {a b} h := by
    have e : a.getHash = b.getHash := eq_of_beq (show (a.getHash == b.getHash) = true from h)
    show (b.getHash == a.getHash) = true
    exact beq_iff_eq.mpr e.symm
  trans {a b c} h1 h2 := by
    have e1 : a.getHash = b.getHash := eq_of_beq (show (a.getHash == b.getHash) = true from h1)
    have e2 : b.getHash = c.getHash := eq_of_beq (show (b.getHash == c.getHash) = true from h2)
    show (a.getHash == c.getHash) = true
    exact beq_iff_eq.mpr (e1.trans e2)
  rfl {a} := beq_self_eq_true a.getHash

private local instance : LawfulHashable Ix.Name where
  hash_eq a b h := by
    have e : a.getHash = b.getHash := eq_of_beq (show (a.getHash == b.getHash) = true from h)
    show hash a.getHash = hash b.getHash
    rw [e]

private theorem foldl_insert_map_get? {α β γ : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (f : β → γ) (l : List (α × β)) (m0 : Std.HashMap α γ) (m1 : Std.HashMap α β)
    (h0 : ∀ k, m0.get? k = (m1.get? k).map f) :
    ∀ k, (l.foldl (fun m p => m.insert p.1 (f p.2)) m0).get? k =
         ((l.foldl (fun m p => m.insert p.1 p.2) m1).get? k).map f := by
  induction l generalizing m0 m1 with
  | nil => exact h0
  | cons p l ih =>
    apply ih
    intro k
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
    split
    · rfl
    · exact h0 k

private theorem foldl_insert_get?_of_not_mem {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (l : List (α × β)) (k : α) (hnot : ∀ p ∈ l, (p.1 == k) = false) :
    ∀ (m0 : Std.HashMap α β), (l.foldl (fun acc p => acc.insert p.1 p.2) m0).get? k = m0.get? k := by
  induction l with
  | nil => intro m0; rfl
  | cons p l ih =>
    intro m0
    rw [List.foldl_cons, ih (fun q hq => hnot q (List.mem_cons_of_mem _ hq))]
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,
      hnot p List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]

private theorem foldl_insert_get?_of_mem {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (l : List (α × β)) (hpw : l.Pairwise (fun a b => (a.1 == b.1) = false))
    {k k' : α} {v : β} (hbeq : (k' == k) = true) (hmem : (k', v) ∈ l) :
    ∀ (m0 : Std.HashMap α β), (l.foldl (fun acc p => acc.insert p.1 p.2) m0).get? k = some v := by
  induction l with
  | nil => cases hmem
  | cons p l ih =>
    intro m0
    rw [List.pairwise_cons] at hpw
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · have hnot : ∀ q ∈ l, (q.1 == k) = false := by
        intro q hq
        have hpk : (k' == q.1) = false := hpw.1 q hq
        cases hqk : (q.1 == k) with
        | false => rfl
        | true =>
          have hkq : (k' == q.1) = true := BEq.trans hbeq (BEq.symm hqk)
          rw [hkq] at hpk; cases hpk
      rw [foldl_insert_get?_of_not_mem l k hnot]
      simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, hbeq, ↓reduceIte]
    · exact ih hpw.2 htail _

private theorem foldl_insert_toList_get? {α β : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (m : Std.HashMap α β) (k : α) :
    (m.toList.foldl (fun acc p => acc.insert p.1 p.2) ({} : Std.HashMap α β)).get? k = m.get? k := by
  cases h : m.get? k with
  | none =>
    have hm : m[k]? = none := by rwa [← Std.HashMap.get?_eq_getElem?]
    have hnot : ∀ p ∈ m.toList, (p.1 == k) = false := by
      intro p hp
      cases hpk : (p.1 == k) with
      | false => rfl
      | true =>
        have hsome : m[k]? = some p.2 :=
          Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mpr ⟨p.1, BEq.symm hpk, hp⟩
        rw [hm] at hsome; cases hsome
    rw [foldl_insert_get?_of_not_mem m.toList k hnot]
    simp [Std.HashMap.get?_eq_getElem?]
  | some v =>
    have hm : m[k]? = some v := by rwa [← Std.HashMap.get?_eq_getElem?]
    obtain ⟨k', hbeq, hmem⟩ := Std.HashMap.getElem?_eq_some_iff_exists_beq_and_mem_toList.mp hm
    exact foldl_insert_get?_of_mem m.toList Std.HashMap.distinct_keys_toList (BEq.symm hbeq) hmem {}

@[expose] def closureStepCached (depsMap : Ix.Map Ix.Name (Array Ix.Name)) :
    Ix.Set Ix.Name × List Ix.Name → (Ix.Set Ix.Name × List Ix.Name) ⊕ Ix.Set Ix.Name
  | (seen, []) => .inr seen
  | (seen, n :: todo) =>
    if seen.contains n then .inl (seen, todo)
    else match depsMap.get? n with
      | none => .inl (seen, todo)
      | some ds => .inl (seen.insert n, ds.toList ++ todo)

/-- Parallel `closure`: precomputes `dependencies recursors ci` across 64 parallel tasks,
then executes the exact worklist traversal against the precomputed adjacency table (`closure_eq_par`). -/
@[expose] def closurePar (env : Ix.Environment) (roots : List Ix.Name) : Ix.Environment :=
  let recursors := recursorsByBlock env
  let pairs := Ix.Compile.Parallel.map 64 (fun (n, ci) => (n, dependencies recursors ci)) env.consts.toArray
  let depsMap : Ix.Map Ix.Name (Array Ix.Name) :=
    pairs.foldl (init := Std.HashMap.emptyWithCapacity env.consts.size) fun m (n, ds) => m.insert n ds
  let seen := Id.run (repeatM (fun s => pure (closureStepCached depsMap s)) (∅, roots))
  { consts := env.consts.filter fun n _ => seen.contains n }

@[csimp] theorem closure_eq_par : @closure = @closurePar := by
  funext env roots
  unfold closure closurePar
  dsimp only
  rw [Ix.Compile.Parallel.map_eq]
  have hdeps : ∀ n,
      ((env.consts.toArray.map fun (n, ci) => (n, dependencies (recursorsByBlock env) ci)).foldl
        (init := Std.HashMap.emptyWithCapacity env.consts.size)
        fun m (n, ds) => m.insert n ds).get? n =
      (env.consts.get? n).map (dependencies (recursorsByBlock env)) := by
    intro n
    rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have htoList : env.consts.toArray.toList = env.consts.toList := by
      rw [← Std.HashMap.toArray_toList, List.toList_toArray]
    rw [htoList]
    have h0 : ∀ k, (Std.HashMap.emptyWithCapacity (α := Ix.Name) (β := Array Ix.Name) env.consts.size).get? k =
        (({} : Std.HashMap Ix.Name Ix.ConstantInfo).get? k).map (dependencies (recursorsByBlock env)) := by
      intro k; simp [Std.HashMap.get?_eq_getElem?]
    rw [foldl_insert_map_get? (dependencies (recursorsByBlock env)) env.consts.toList _ {} h0 n,
      foldl_insert_toList_get? env.consts n]
  have hstep : closureStep env (recursorsByBlock env) =
      closureStepCached
        ((env.consts.toArray.map fun (n, ci) => (n, dependencies (recursorsByBlock env) ci)).foldl
          (init := Std.HashMap.emptyWithCapacity env.consts.size)
          fun m (n, ds) => m.insert n ds) := by
    funext s
    rcases s with ⟨seen, todo⟩
    cases todo with
    | nil => rfl
    | cons n rest =>
      unfold closureStep closureStepCached
      dsimp only
      split
      · rfl
      · rw [hdeps n]
        cases env.consts.get? n <;> rfl
  rw [hstep]

/-! ### `publishedRolesBound`, `publishedAgree`, `evidenceCheck`, `artifactCheck` -/

@[expose] def publishedRolesBound (t : Ix.Kernel.RoleTable) (ixe : Ixon.Env) : Bool :=
  ixe.named.toList.all fun p =>
    let n := Ix.LeanIngress.ingressName p.1
    Ix.Kernel.Role.all.all fun r => if n = r.leanName then t.addressOf? r == some p.2.addr else true

private theorem role_byLeanName_spec (n : Ix.Kernel.Name) :
    (∀ r, Ix.Kernel.Role.byLeanName[n]? = some r → n = r.leanName ∧ r ∈ Ix.Kernel.Role.all) ∧
    (∀ r ∈ Ix.Kernel.Role.all, n = r.leanName → Ix.Kernel.Role.byLeanName[n]? = some r) := by
  have hfold : ∀ (l : List Ix.Kernel.Role) (m : Std.HashMap Ix.Kernel.Name Ix.Kernel.Role),
      (∀ k r, m[k]? = some r → k = r.leanName ∧ r ∈ Ix.Kernel.Role.all) →
      (∀ r ∈ l, r ∈ Ix.Kernel.Role.all) →
      l.Nodup →
      (∀ k r, (l.foldl (fun acc x => acc.insert x.leanName x) m)[k]? = some r →
        k = r.leanName ∧ r ∈ Ix.Kernel.Role.all) ∧
      (∀ r ∈ l, (l.foldl (fun acc x => acc.insert x.leanName x) m)[r.leanName]? = some r) := by
    intro l
    induction l with
    | nil =>
      intro m hm _ _
      exact ⟨hm, fun _ hr => by cases hr⟩
    | cons r rs ih =>
      intro m hm hsub hnd
      rw [List.nodup_cons] at hnd
      have hm' : ∀ k r0, (m.insert r.leanName r)[k]? = some r0 →
          k = r0.leanName ∧ r0 ∈ Ix.Kernel.Role.all := by
        intro k r0 hg
        rw [Std.HashMap.getElem?_insert] at hg
        split at hg
        · rename_i heq
          cases Option.some.inj hg
          exact ⟨(eq_of_beq heq).symm, hsub r List.mem_cons_self⟩
        · exact hm k r0 hg
      have ⟨h1, h2⟩ := ih (m.insert r.leanName r) hm' (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hnd.2
      refine ⟨h1, fun r0 hr0 => ?_⟩
      rcases List.mem_cons.mp hr0 with rfl | htail
      · have hkeep : ∀ (xs : List Ix.Kernel.Role) (acc : Std.HashMap Ix.Kernel.Name Ix.Kernel.Role),
            (∀ x ∈ xs, x ≠ r0) →
            (xs.foldl (fun a x => a.insert x.leanName x) acc)[r0.leanName]? = acc[r0.leanName]? := by
          intro xs
          induction xs with
          | nil => intro _ _; rfl
          | cons x xs' ihx =>
            intro acc hneq
            rw [List.foldl_cons, ihx _ (fun y hy => hneq y (List.mem_cons_of_mem _ hy))]
            rw [Std.HashMap.getElem?_insert]
            have hneN : x.leanName ≠ r0.leanName := fun h => hneq x List.mem_cons_self (Ix.Kernel.Role.leanName_inj.mp h)
            have hbf : (x.leanName == r0.leanName) = false := beq_false_of_ne hneN
            simp [hbf]
        rw [List.foldl_cons, hkeep rs _ (fun x hx h => hnd.1 (h ▸ hx)), Std.HashMap.getElem?_insert]
        simp
      · exact h2 r0 htail
  have hndAll : Ix.Kernel.Role.all.Nodup := by decide
  have ⟨h1, h2⟩ := hfold Ix.Kernel.Role.all {} (by intro k r hg; simp at hg) (fun _ hr => hr) hndAll
  refine ⟨fun r hr => h1 n r hr, fun r hr hnr => ?_⟩
  rw [hnr]
  exact h2 r hr

@[expose] def publishedRolesBoundPar (t : Ix.Kernel.RoleTable) (ixe : Ixon.Env) : Bool :=
  parAll 64 (fun p =>
    let n := Ix.LeanIngress.ingressName p.1
    match Ix.Kernel.Role.byLeanName[n]? with
    | some r => t.addressOf? r == some p.2.addr
    | none => true)
    ixe.named.toArray

@[csimp] theorem publishedRolesBound_eq_par : @publishedRolesBound = @publishedRolesBoundPar := by
  funext t ixe
  unfold publishedRolesBound publishedRolesBoundPar
  rw [parAll_hashMap_eq_toList]
  congr 1; funext p
  dsimp only
  have ⟨h1, h2⟩ := role_byLeanName_spec (Ix.LeanIngress.ingressName p.1)
  cases h : Ix.Kernel.Role.byLeanName[Ix.LeanIngress.ingressName p.1]? with
  | none =>
    dsimp only
    rw [List.all_eq_true]
    intro r hr
    by_cases heq : Ix.LeanIngress.ingressName p.1 = r.leanName
    · have hs := h2 r hr heq
      rw [h] at hs; cases hs
    · simp [heq]
  | some r0 =>
    dsimp only
    have ⟨hn, hr0⟩ := h1 r0 h
    cases hb : (t.addressOf? r0 == some p.2.addr) with
    | true =>
      rw [List.all_eq_true]
      intro r hr
      by_cases heq : Ix.LeanIngress.ingressName p.1 = r.leanName
      · have hrr : r0 = r := Ix.Kernel.Role.leanName_inj.mp (hn.symm.trans heq)
        subst hrr
        simp [heq, hb]
      · simp [heq]
    | false =>
      apply Bool.eq_false_iff.mpr
      intro hall
      have hspec := List.all_eq_true.mp hall r0 hr0
      simp [hn, hb] at hspec

@[expose] def publishedAgree (ixe : Ixon.Env) : Bool :=
  let addrs := Ix.LeanIngress.sourceAddrs ixe
  ixe.named.toList.all fun (m, d) => addrs[Ix.LeanIngress.ingressName m]? == some d.addr

@[expose] def publishedAgreePar (ixe : Ixon.Env) : Bool :=
  let addrs := Ix.LeanIngress.sourceAddrsFast ixe
  parAll 64 (fun (m, d) => addrs[Ix.LeanIngress.ingressName m]? == some d.addr) ixe.named.toArray

@[csimp] theorem publishedAgree_eq_par : @publishedAgree = @publishedAgreePar := by
  funext ixe
  unfold publishedAgree publishedAgreePar
  dsimp only
  rw [parAll_hashMap_eq_toList]
  congr 1; funext p
  rw [Ix.LeanIngress.sourceAddrsFast_getElem?]

@[expose] def tableOf (t : RoleTable) (r : Role) : List (Evidence Address) :=
  match t.evidence.toList.find? (·.1 == r) with
  | some (_, es) => es.toList
  | none => []

@[expose] def proofAddrs (t : RoleTable) (r : Role) : List Address :=
  (tableOf t r).filterMap fun
    | .proof a => some a
    | .defeq => none

@[expose] def bundleRecord (b : Ix.RoleEvidence.Bundle) (a : Address) : Option Ixon.Constant :=
  (b.records.find? (·.1 == a)).map (·.2)

@[expose] def opRoles : List Role :=
  [.natPred, .natAdd, .natSub, .natMul, .natPow, .natBeq, .natBle,
   .natDiv, .natMod, .natGcd, .natLand, .natLor, .natXor, .natShiftLeft, .natShiftRight]

@[expose] def renameKey (ρ : Ix.LeanIngress.FiberMap)
    (f : Ix.Kernel.Mode.Id .source → Ix.Kernel.Mode.Id .anon) (k : Ix.Kernel.Key .source) :
    Ix.Kernel.Key .anon :=
  (Ix.LeanIngress.Key.subst ρ k).map f

@[expose] def tableB (b : Ix.RoleEvidence.Bundle) (c : Ixon.Constant) (univs : Array CLevel) :
    Array (Except String (Ix.Kernel.Expr .source)) :=
  c.sharing.foldl (fun t e => t.push (b.conv c univs t e)) (Array.mkEmpty c.sharing.size)

@[expose] def typeOf (b : Ix.RoleEvidence.Bundle) (c : Ixon.Constant) :
    Except String (Ix.Kernel.Expr .source) :=
  match c.info with
  | .defn d =>
    b.conv c (c.univs.map (Ix.Kernel.Reader.convUniv id))
      (tableB b c (c.univs.map (Ix.Kernel.Reader.convUniv id))) d.typ
  | _ => .error "not a definition record"

@[expose] def expectedOf (b : Ix.RoleEvidence.Bundle) (t : RoleTable) (r : Role) :
    Option (List (Evidence (Key .source × Ix.Kernel.Expr .source))) :=
  (tableOf t r).mapM fun
    | .defeq => some .defeq
    | .proof a => do
      let c ← bundleRecord b a
      let n ← b.names[a]?
      let p ← (b.proofOf c).toOption
      pure (.proof (Ix.RoleEvidence.ofLeanName n, p))

@[expose] def fallbackStore (preA : Prelude .anon) : Store :=
  let fm := recordMap (preA.records ++ preA.evidence)
  fun a => fm[a]?

@[expose] def fullStore (ixe : Ixon.Env) (preA : Prelude .anon) : Store :=
  let fb := fallbackStore preA
  fun a => recordAt ixe a <|> fb a

@[expose] def firstBlob (blobs : List (Address × ByteArray)) (x : Address) : Option ByteArray :=
  (blobs.find? (·.1 == x)).map (·.2)

@[expose] def recordSuccs (ixe : Ixon.Env) (a : Address) : List Address :=
  match recordAt ixe a with
  | some c =>
    (if ownerOf a c = a then [] else [ownerOf a c]) ++
      c.refs.toList.filter (ixe.consts.contains ·)
  | none => []

@[expose] def reachStep (ixe : Ixon.Env) (s : Std.HashSet Address) (frontier : List Address) :
    Std.HashSet Address × List Address :=
  frontier.foldl (fun acc a =>
    (recordSuccs ixe a).foldl (fun (acc : Std.HashSet Address × List Address) x =>
      if acc.1.contains x then acc else (acc.1.insert x, x :: acc.2)) acc) (s, [])

@[expose] def reachLoop (ixe : Ixon.Env) : Nat → Std.HashSet Address → List Address → Std.HashSet Address
  | 0, s, _ => s
  | fuel + 1, s, frontier =>
    if frontier.isEmpty then s
    else
      let (s', frontier') := reachStep ixe s frontier
      reachLoop ixe fuel s' frontier'

@[expose] def reachSeeds (ixe : Ixon.Env) (t : RoleTable) (r : Role) (a : Address) : List Address :=
  a :: (groundRoles r).filterMap fun s => do
    let g ← t.addressOf? s
    if ixe.consts.contains g then some g else none

@[expose] def reachOf (ixe : Ixon.Env) (t : RoleTable) (r : Role) (a : Address) : Std.HashSet Address :=
  let seeds := reachSeeds ixe t r a
  reachLoop ixe (ixe.consts.size + 1) (seeds.foldl (·.insert ·) {}) seeds

@[expose] def citedOk (full fb : Store) (roles : Bindings .anon) (bound : List (Role × Address))
    (inReach : Address → Bool) (rename : Key .source → Key .anon) (x : Address) (n : Lean.Name) : Bool :=
  match resolve full x with
  | none => false
  | some R =>
    decide (keyOfAddress full roles x = some (rename (Ix.RoleEvidence.ofLeanName n))) &&
      bound.all (fun e => !decide (resolve full e.2 = some R) || decide (e.2 = x)) &&
      (inReach x || decide (resolve fb x = some R))

@[expose] def blobOk (ixe : Ixon.Env) (fbBlobs : List (Address × ByteArray)) (x : Address) (bs : ByteArray) : Bool :=
  (match ixe.blobs.get? x with
    | none => true
    | some bs' => decide (bs' = bs)) &&
    decide (firstBlob fbBlobs x = some bs)

@[expose] def recordOk (ixe : Ixon.Env) (b : Ix.RoleEvidence.Bundle) (full fb : Store)
    (roles : Bindings .anon) (bound : List (Role × Address)) (fbBlobs : List (Address × ByteArray))
    (inReach : Address → Bool) (rename : Key .source → Key .anon) (a : Address) : Bool :=
  match bundleRecord b a with
  | none => false
  | some c =>
    match c.info with
    | .defn d =>
      decide (d.kind = .thm) && (fb a == some c) &&
        (match recordAt ixe a with
          | none => true
          | some c' => c' == c) &&
        (match b.proofOf c, typeOf b c with
          | .ok p, .ok _ =>
            match Ix.Kernel.Frontend.lamBody p with
            | .proj _ _ (.bvar 0) => false
            | _ => true
          | _, _ => false) &&
        c.refs.toList.all (fun x =>
          (match b.names[x]? with
            | some n => citedOk full fb roles bound inReach rename x n
            | none => true) &&
          (match b.blobs[x]? with
            | some bs => blobOk ixe fbBlobs x bs
            | none => true))
    | _ => false

@[expose] def evidenceCheckB (ixe : Ixon.Env) (t : RoleTable) (b : Ix.RoleEvidence.Bundle)
    (tA : RoleTable) (preA : Prelude .anon) : Bool :=
  let fb := fallbackStore preA
  let full := fullStore ixe preA
  let roles : Bindings .anon := bindingsOf full tA
  let bound := tA.bound.toList
  let ρ := Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
  let src := Ix.LeanIngress.sourceAddrs ixe
  let ba := Ix.LeanIngress.bundleAddrs b
  let f : Mode.Id .source → Mode.Id .anon := fun n =>
    match src[n]? with
    | some a => a
    | none => (ba[n]?).getD default
  let rename := renameKey ρ f
  let ev := Ix.RoleEvidence.quotientEvidence ()
  Role.all.all (fun r => decide (t.addressOf? r = tA.addressOf? r)) &&
    opRoles.all (fun r =>
      decide (expectedOf b tA r = some (ev.of r)) &&
        (match tA.addressOf? r with
          | some a => decide (fb a = none) &&
            (if (recordAt ixe a).isSome then
              let reach := reachOf ixe t r a
              let inReach := fun x => reach.contains x && (recordAt ixe x).isSome
              (proofAddrs tA r).all (recordOk ixe b full fb roles bound preA.blobs inReach rename)
            else true)
          | none => true)) &&
    (preA.records ++ preA.evidence).toList.all (fun (a, _) =>
      match recordAt ixe a, fb a with
      | some c', some c => c' == c
      | _, _ => true)

@[expose] def evidenceCheckOf (bundle : Except String Ix.RoleEvidence.Bundle)
    (binding : Except String Ix.Kernel.Admission.Binding) (t : RoleTable) (ixe : Ixon.Env) :
    Except String Unit :=
  match bundle, binding with
  | .ok b, .ok bd =>
    match Ix.Kernel.Admission.admitBinding Address.admissionHash bd with
    | .ok tA =>
      match preludeFor tA with
      | .ok preA =>
        if evidenceCheckB ixe t b tA preA then .ok ()
        else .error "evidence check: the quotient bundle does not agree with the role table's evidence on the artifact"
      | .error e => .error e
    | .error _ => .error "evidence check: the default binding does not admit"
  | .error e, _ => .error e
  | _, .error e => .error e

@[expose] def evidenceCheck (t : RoleTable) (ixe : Ixon.Env) : Except String Unit :=
  evidenceCheckOf (Ix.RoleEvidence.quotientBundle ()) Ix.Kernel.Admission.defaultBinding t ixe

@[expose] def artifactCheck (t : RoleTable) (ixe : Ixon.Env) : Except String Unit :=
  if publishedRolesBound t ixe then
    if publishedAgree ixe then evidenceCheck t ixe
    else .error "artifact check: two published names with one ingress name are at different addresses"
  else
    .error "artifact check: a published role name is not at its role's address in the role table"

/-! ### `roleEvidenceCheck` -/

@[expose] def hintOfString (s : String) : Option ReducibilityHint :=
  if s = "opaque" then some .opaque
  else if s = "abbrev" then some .abbrev
  else ReducibilityHint.regular <$> s.toNat?

@[expose] def hintLookup (records : Array (Address × Ixon.Constant)) (hints : Array (Address × ReducibilityHint)) :
    ConstRef Address → Option ReducibilityHint :=
  let projAt : Std.HashMap (ConstRef Address) Address := records.foldl (init := {}) fun m (a, c) =>
    match c.info with
    | .dPrj p => m.insert (.member p.block p.idx.toNat) a
    | _ => m
  let hintAt : Std.HashMap Address ReducibilityHint := hints.foldl (init := {}) fun m (a, h) => m.insert a h
  fun r => hintAt[(projAt[r]?).getD r.block]?

@[expose] def prepareClosure (t : RoleTable) (pre : Prelude .anon) (records : Array (Address × Ixon.Constant))
    (blobs : List (Address × ByteArray)) (hints : Array (Address × ReducibilityHint)) :
    Except String (Evidences .anon × List (Declaration .anon)) :=
  match Admission.readStream Address.admissionHash t pre records.toList blobs (hintLookup records hints) with
  | .ok (ev, decls) => .ok (ev, (Frontend.preparePrelude pre.ix decls).toList)
  | .error e => .error s!"the role closure does not read: {e}"

@[expose] def definesAll (ds : List (Declaration .anon)) : Bool :=
  (natDivModNames : List (Key .anon)).all fun k => ds.any fun
    | .defnDecl cv _ _ => cv.name == k
    | _ => false

@[expose] def closureCheck (prepared : Except String (Evidences .anon × List (Declaration .anon))) : Bool :=
  match prepared with
  | .ok (ev, ds) => definesAll ds && (Cached.checkDecls .verified ev ds.toArray).isOk
  | .error _ => false

@[expose] def closureRecords : Except String (Array (Address × Ixon.Constant)) :=
  decodeCommitted "closure" RoleData.closure

@[expose] def closureBlobs : Except String (List (Address × ByteArray)) :=
  RoleData.closureBlobs.toList.mapM fun (hex, bytes) => do
    let some a := addressOfHex hex | throw s!"closure blob: bad address {hex}"
    let some b := bytesOfHex bytes | throw s!"closure blob: bad bytes at {hex}"
    pure (a, b)

@[expose] def closureHints : Except String (Array (Address × ReducibilityHint)) :=
  RoleData.closureHints.mapM fun (hex, s) => do
    let some a := addressOfHex hex | throw s!"closure hint: bad address {hex}"
    let some h := hintOfString s | throw s!"closure hint: bad hint {s} at {hex}"
    pure (a, h)

@[expose] def preparedDefault : Except String (Evidences .anon × List (Declaration .anon)) := do
  let t ← defaultTable
  let pre ← preludeFor t
  prepareClosure t pre (← closureRecords) (← closureBlobs) (← closureHints)

@[expose] def fallbackHashed : Bool :=
  (RoleData.prelude ++ RoleData.evidence).all fun row =>
    (bytesOfHex row.2).map Address.admissionHash == addressOfHex row.1

@[expose] def admitsOf (bd : Except String Admission.Binding) : Bool :=
  match bd with
  | .ok binding => (Admission.admitBinding Address.admissionHash binding).isOk
  | .error _ => false

@[expose] def defaultAdmits : Bool := admitsOf Admission.defaultBinding

@[expose] def noId : Mode.Id .source → Bool := fun _ => false

@[expose] def exprOk (e : Ix.Kernel.Expr .source) : Bool := (Ix.LeanIngress.Expr.goodBGo noId {} e).1

@[expose] def cvalOk (cv : Ix.Kernel.ConstantVal .source) : Bool :=
  Ix.LeanIngress.Key.goodB noId cv.name && exprOk cv.type

@[expose] def ruleOk (r : RecRule .source) : Bool :=
  Ix.LeanIngress.Key.goodB noId r.ctor && exprOk r.rhs &&
    match r.fire with
    | .nested _ pins => pins.all exprOk
    | _ => true

@[expose] def blockOk (b : Ix.Kernel.Frontend.InModel.BlockRec .source) : Bool :=
  b.types.all (fun t => cvalOk t.cv && t.ctors.all (Ix.LeanIngress.Key.goodB noId)) &&
    b.ctors.all (fun c => cvalOk c.cv) && b.recs.all (fun r => cvalOk r.cv && r.rules.all ruleOk)

@[expose] def ownerOk (o : Ix.Kernel.Frontend.ProjRecOwner .source) : Bool :=
  Ix.LeanIngress.Key.goodB noId o.T && Ix.LeanIngress.Key.goodB noId o.ctor &&
    Ix.LeanIngress.Key.goodB noId o.recName && exprOk o.recType

@[expose] def eraseId : Mode.Id .source → Mode.Id .anon := fun _ => default

@[expose] def fieldAgreeB {α β : Type} [BEq β] (mS : Std.HashMap (Key .source) α) (mA : Std.HashMap (Key .anon) β)
    (ok : α → Bool) (erase : α → β) : Bool :=
  mS.toList.all (fun p => Ix.LeanIngress.Key.goodB noId p.1 && ok p.2 && mA[p.1.map eraseId]? == some (erase p.2)) &&
    mA.toList.all (fun q => mS.toList.any fun p => p.1.map eraseId == q.1)

@[expose] def stateAgreeB (stS : State .source) (stA : State .anon) : Bool :=
  fieldAgreeB stS.constTypes stA.constTypes (fun v => exprOk v.2) (fun v => (v.1, v.2.mapKeys eraseId)) &&
    fieldAgreeB stS.heights stA.heights (fun _ => true) id &&
    fieldAgreeB stS.indBlocks stA.indBlocks blockOk (Ix.Kernel.Frontend.InModel.BlockRec.mapKeys eraseId) &&
    fieldAgreeB stS.projOwners stA.projOwners ownerOk (Ix.Kernel.Frontend.ProjRecOwner.mapKeys eraseId) &&
    fieldAgreeB stS.projLevels stA.projLevels (fun _ => true) id &&
    fieldAgreeB stS.defValues stA.defValues (fun v => exprOk v.2) (fun v => (v.1, v.2.mapKeys eraseId))

@[expose] def preludeAgreeB (preS : Prelude .source) (preA : Prelude .anon) : Bool :=
  Ix.LeanIngress.declsGoodB noId preS.ix.decls &&
    preA.ix.decls == preS.ix.decls.map (Ix.Kernel.Declaration.mapKeys eraseId) &&
    stateAgreeB preS.state preA.state

@[expose] def preludeAgreesOf (tbl : Except String RoleTable) : Bool :=
  match tbl with
  | .ok t =>
    match preludeFor (md := .source) t, preludeFor (md := .anon) t with
    | .ok preS, .ok preA => preludeAgreeB preS preA
    | _, _ => false
  | .error _ => false

@[expose] def preludeAgrees : Bool := preludeAgreesOf defaultTable

@[expose] def roleEvidenceCheck : Bool :=
  closureCheck preparedDefault && fallbackHashed && defaultAdmits && preludeAgrees

/-! ### `aliasFiberAuditCheck` and `finalizeExtendsCheck` -/

@[expose] def pairAllowedB (allowed : List (Ix.Name × Ix.Name)) (n₁ n₂ : Ix.Name) : Bool :=
  allowed.any fun p => decide (p.1 = n₁ ∧ p.2 = n₂) || decide (p.1 = n₂ ∧ p.2 = n₁)

@[expose] def optAddrEqB : Option Address → Option Address → Bool
  | some a₁, some a₂ => a₁.hash.data == a₂.hash.data
  | _, _ => false

@[expose] def checkStep (b : Bool) (msg : String) : Except String Unit :=
  if b then .ok () else .error msg

@[expose] def aliasFiberAuditCheck (ixe : Ixon.Env) (sub : Ix.Environment)
    (allowed : List (Ix.Name × Ix.Name)) : Except String Unit := do
  let entries := sub.consts.toList
  checkStep (entries.all fun p₁ =>
      entries.all fun p₂ =>
        decide (p₁.1 = p₂.1) ||
        !optAddrEqB ((ixe.named.get? p₁.1).map (·.addr)) ((ixe.named.get? p₂.1).map (·.addr)) ||
        pairAllowedB allowed p₁.1 p₂.1)
    "alias-fiber audit: unrecorded alias-fiber collapse in compiled artifact"
  checkStep (allowed.all fun p =>
      !decide (p.1 = p.2) &&
      entries.any (fun e => decide (e.1 = p.1)) &&
      entries.any (fun e => decide (e.1 = p.2)) &&
      optAddrEqB ((ixe.named.get? p.1).map (·.addr)) ((ixe.named.get? p.2).map (·.addr)))
    "alias-fiber audit: audit entry does not witness an active alias-fiber collapse"

@[expose] def finalizeExtendsCheck (t : Ix.Kernel.RoleTable) (ixe ixeFinal : Ixon.Env) : Except String Unit := do
  checkStep (ixe.consts.toList.all fun (a, lc) =>
      match ixeFinal.consts.get? a with
      | some lc' => lc'.rawBytes.data == lc.rawBytes.data && (lc'.get? == lc.get?)
      | none => false)
    "finalize check: an original constant record changed or disappeared"
  checkStep (ixe.named.toList.all fun (_, d) =>
      !ixeFinal.consts.contains d.addr || ixe.consts.contains d.addr)
    "finalize check: a published address absent from original consts was added"
  checkStep (ixe.consts.toList.all fun (a, lc) =>
      match lc.get? with
      | some c => ownerOf a c == a || ixe.consts.contains (ownerOf a c)
      | none => true)
    "finalize check: an original projection record's block is missing from original consts"
  checkStep (ixe.consts.toList.all fun (_, lc) =>
      match lc.get? with
      | some c => c.refs.toList.all fun b => !ixeFinal.consts.contains b || ixe.consts.contains b
      | none => true)
    "finalize check: an original record references a newly added constant"
  checkStep (ixeFinal.consts.toList.all fun (p, lc) =>
      if ixe.consts.contains p then true
      else match lc.get? with
        | some c => !ixe.consts.contains (ownerOf p c)
        | none => true)
    "finalize check: a newly added projection targets an original block"
  checkStep (Ix.Kernel.Role.all.all fun s =>
      match t.addressOf? s with
      | some b =>
        if ixeFinal.consts.contains b && !ixe.consts.contains b then
          (Ix.Kernel.Role.all.all fun r =>
            if (groundRoles r).contains s then
              match t.addressOf? r with
              | some p =>
                !ixe.consts.contains p &&
                match recordAt ixeFinal p with
                | some c => !ixe.consts.contains (ownerOf p c)
                | none => true
              | none => true
            else true) &&
          (ixe.consts.toList.all fun (_, lc) =>
            match lc.get? with
            | some c => !(literalRoles c).contains s
            | none => true)
        else true
      | none => true)
    "finalize check: a newly added role record introduces a new ground edge from original consts"
  let idxOld := artifactRecIndex ixe
  let idxNew := artifactRecIndex ixeFinal
  checkStep (idxNew.blocks.toList.all fun (a, shapeNew) =>
      if ixe.consts.contains a then
        shapeNew.recs.toList.all fun r =>
          r.block == a ||
          (ixe.consts.contains r.block &&
            match idxOld.blocks[a]? with
            | some shapeOld => shapeOld.recs.toList.any fun r0 => r0.block == r.block
            | none => false)
      else true)
    "finalize check: a newly added recursor attaches to an original inductive block"
  checkStep (idxOld.blocks.toList.all fun (a, shapeOld) =>
      if ixe.consts.contains a then
        shapeOld.recs.toList.all fun r =>
          r.block == a ||
          (ixeFinal.consts.contains r.block &&
            match idxNew.blocks[a]? with
            | some shapeNew => shapeNew.recs.toList.any fun r0 => r0.block == r.block
            | none => false)
      else true)
    "finalize check: an original recursor edge disappeared"
  checkStep (ixe.blobs.toList.all fun (a, bs) =>
      match ixeFinal.blobs.get? a with
      | some bs' => bs'.data == bs.data
      | none => false)
    "finalize check: an original blob changed or disappeared"
  checkStep (ixe.consts.toList.all fun (_, lc) =>
      match lc.get? with
      | some c => c.refs.toList.all fun b => !ixeFinal.blobs.contains b || ixe.blobs.contains b
      | none => true)
    "finalize check: an original record references a newly added blob"
  checkStep (ixe.consts.toList.all fun (a, _) =>
      ixeFinal.anonHints.get? a == ixe.anonHints.get? a)
    "finalize check: an original record's reducibility hint changed"
  let pOld := projAtOf ixe
  let pNew := projAtOf ixeFinal
  checkStep (pOld.toList.all fun (r, aOld) =>
      if ixe.consts.contains r.block then
        (pNew.get? r == some aOld) &&
        (ixeFinal.anonHints.get? aOld == ixe.anonHints.get? aOld)
      else true)
    "finalize check: an original definition projection hint changed"
  checkStep (pNew.toList.all fun (r, _) =>
      if ixe.consts.contains r.block then pOld.contains r else true)
    "finalize check: a newly added definition projection attaches to an original block"
  checkStep (ixe.named.toList.all fun (n, d) =>
      match ixeFinal.named.get? n with
      | some d' => d'.addr == d.addr
      | none => false)
    "finalize check: an original published name changed address or disappeared"
  let saOld := Ix.LeanIngress.sourceAddrs ixe
  let saNew := Ix.LeanIngress.sourceAddrs ixeFinal
  let faOld := Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
  let faNew := Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)
  checkStep (saOld.toList.all fun (x, a) =>
      (saNew[x]? == some a) &&
      (Ix.LeanIngress.Key.subst faNew (.id x) == Ix.LeanIngress.Key.subst faOld (.id x)))
    "finalize check: sourceAddrs or fiberAliasAt changed on an original name"
  checkStep (publishedRolesBound t ixeFinal)
    "finalize check: finalized artifact violates PublishedRolesBound"
  match Ix.RoleEvidence.quotientBundle () with
  | .error _ => pure ()
  | .ok b => do
    checkStep (Ix.LeanIngress.bundleDisjointB ixeFinal b)
      "finalize check: finalized artifact is not disjoint from the quotient bundle"
    pure ()

@[expose] def projAtDecStep (m : Std.HashMap (Ix.Kernel.ConstRef Address) Address)
    (x : Address × Ixon.LazyConstant × Option Ixon.Constant) :
    Std.HashMap (Ix.Kernel.ConstRef Address) Address :=
  match x.2.2 with
  | some c =>
    match c.info with
    | .dPrj p => m.insert (.member p.block p.idx.toNat) x.1
    | _ => m
  | none => m

private theorem foldl_projAt_eq (m : Std.HashMap Address Ixon.LazyConstant) :
    m.fold (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) (fun acc a lc =>
      match lc.get? with
      | some c =>
        match c.info with
        | .dPrj p => acc.insert (.member p.block p.idx.toNat) a
        | _ => acc
      | none => acc) =
    (m.toArray.map fun (a, lc) => (a, lc, lc.get?)).foldl
      (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) projAtDecStep := by
  rw [Std.HashMap.fold_eq_foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  have htoList : m.toArray.toList = m.toList := by
    rw [← Std.HashMap.toArray_toList, List.toList_toArray]
  rw [htoList]
  rfl

private theorem storedRecords_eq_dec (ixe : Ixon.Env) :
    storedRecords ixe =
      (ixe.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)).filterMap fun (a, _, c?) =>
        c?.map (a, ·) := by
  unfold storedRecords
  rw [← Array.toList_inj, Array.toList_filterMap, Array.toList_filterMap, Array.toList_map,
    List.filterMap_map]
  rfl

private theorem parAll_map_dec_eq_toList (width : Nat) (m : Std.HashMap Address Ixon.LazyConstant)
    (p : Address × Ixon.LazyConstant × Option Ixon.Constant → Bool) :
    parAll width p (m.toArray.map fun (a, lc) => (a, lc, lc.get?)) =
      (m.toList.all fun (a, lc) => p (a, lc, lc.get?)) := by
  rw [parAll_eq_toList, Array.toList_map, List.all_map]
  have htoList : m.toArray.toList = m.toList := by
    rw [← Std.HashMap.toArray_toList, List.toList_toArray]
  rw [htoList]
  rfl

/-- Reuse `lc.get?` from `ixeDecMap` when `lc'` has the exact same uncached `(buf, off, len)`
as `lc` (checked in O(1) via `withPtrEq lc'.buf lc.buf` for all unchanged constants in `ixeFinal`). -/
@[expose, inline] def decodeReuse
    (ixeDecMap : Std.HashMap Address (Ixon.LazyConstant × Option Ixon.Constant))
    (a : Address) (lc' : Ixon.LazyConstant) : Option Ixon.Constant :=
  match ixeDecMap.get? a with
  | some (lc, c?) =>
    if lc'.cache.isNone && lc.cache.isNone &&
       lc'.off == lc.off && lc'.len == lc.len &&
       withPtrEq lc'.buf lc.buf (fun _ => ByteArray.beq lc'.buf lc.buf)
         (fun h => by rw [h]; exact beq_self_eq_true lc.buf.data) then
      c?
    else lc'.get?
  | none => lc'.get?

private theorem decodeReuse_eq
    (ixeDecMap : Std.HashMap Address (Ixon.LazyConstant × Option Ixon.Constant))
    (hMap : ∀ a lc c?, ixeDecMap.get? a = some (lc, c?) → c? = lc.get?)
    (a : Address) (lc' : Ixon.LazyConstant) :
    decodeReuse ixeDecMap a lc' = lc'.get? := by
  unfold decodeReuse
  cases h : ixeDecMap.get? a with
  | none => rfl
  | some p =>
    rcases p with ⟨lc, c?⟩
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨⟨hc1, hc2⟩, hoff⟩, hlen⟩, hbuf⟩ := hcond
      have hcn1 : lc'.cache = none := by cases h1 : lc'.cache <;> simp_all
      have hcn2 : lc.cache = none := by cases h2 : lc.cache <;> simp_all
      have hbufEq : lc'.buf = lc.buf := ByteArray.ext (eq_of_beq (show (lc'.buf.data == lc.buf.data) = true from hbuf))
      have hlcEq : lc' = lc := by
        cases lc'; cases lc
        dsimp only at hcn1 hcn2 hoff hlen hbufEq
        subst hcn1 hcn2 hoff hlen hbufEq
        rfl
      rw [hMap a lc c? h, hlcEq]
    · rfl

/-- Parallel decode-once `finalizeExtendsCheck`: decodes each `LazyConstant` of `ixe` once on
256 tasks, reuses decoded `Option Ixon.Constant` for pointer-identical constants in `ixeFinal`,
uses `ByteArray.beq` (`lean_sarray_dec_eq`), and runs independent sub-checks concurrently
(`finalizeExtendsCheck_eq_par`). -/
@[expose] def finalizeExtendsCheckPar (t : Ix.Kernel.RoleTable) (ixe ixeFinal : Ixon.Env) :
    Except String Unit := do
  let saOldTask := Task.spawn fun _ => Ix.LeanIngress.sourceAddrsFast ixe
  let saNewTask := Task.spawn fun _ => Ix.LeanIngress.sourceAddrsFast ixeFinal
  let faOldTask := Task.spawn fun _ => Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)
  let faNewTask := Task.spawn fun _ => Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)
  let pubRolesTask := Task.spawn fun _ => publishedRolesBound t ixeFinal
  let ixeDec := Ix.Compile.Parallel.map 256 (fun (a, lc) => (a, lc, lc.get?)) ixe.consts.toArray
  let ixeDecMap : Std.HashMap Address (Ixon.LazyConstant × Option Ixon.Constant) :=
    ixeDec.foldl (init := Std.HashMap.emptyWithCapacity ixe.consts.size) fun m (a, lc, c?) =>
      m.insert a (lc, c?)
  let finDec := Ix.Compile.Parallel.map 256 (fun (a, lc') =>
    (a, lc', decodeReuse ixeDecMap a lc')) ixeFinal.consts.toArray
  let finDecMap : Std.HashMap Address (Ixon.LazyConstant × Option Ixon.Constant) :=
    finDec.foldl (init := Std.HashMap.emptyWithCapacity ixeFinal.consts.size) fun m (a, lc, c?) =>
      m.insert a (lc, c?)
  let recOldTask := Task.spawn fun _ =>
    Ix.Kernel.Reader.buildIndex (recordAt ixe) (ixeDec.filterMap fun (a, _, c?) => c?.map (a, ·))
  let recNewTask := Task.spawn fun _ =>
    Ix.Kernel.Reader.buildIndex (recordAt ixeFinal) (finDec.filterMap fun (a, _, c?) => c?.map (a, ·))
  let pOldTask := Task.spawn fun _ =>
    ixeDec.foldl (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) projAtDecStep
  let pNewTask := Task.spawn fun _ =>
    finDec.foldl (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) projAtDecStep
  checkStep (parAll 256 (fun (a, lc, c?) =>
      match finDecMap.get? a with
      | some (lc', c'?) => ByteArray.beq lc'.rawBytes lc.rawBytes && (c'? == c?)
      | none => false) ixeDec)
    "finalize check: an original constant record changed or disappeared"
  checkStep (parAll 64 (fun (_, d) =>
      !ixeFinal.consts.contains d.addr || ixe.consts.contains d.addr) ixe.named.toArray)
    "finalize check: a published address absent from original consts was added"
  checkStep (parAll 64 (fun (a, _, c?) =>
      match c? with
      | some c => ownerOf a c == a || ixe.consts.contains (ownerOf a c)
      | none => true) ixeDec)
    "finalize check: an original projection record's block is missing from original consts"
  checkStep (parAll 64 (fun (_, _, c?) =>
      match c? with
      | some c => c.refs.toList.all fun b => !ixeFinal.consts.contains b || ixe.consts.contains b
      | none => true) ixeDec)
    "finalize check: an original record references a newly added constant"
  checkStep (parAll 64 (fun (p, _, c?) =>
      if ixe.consts.contains p then true
      else match c? with
        | some c => !ixe.consts.contains (ownerOf p c)
        | none => true) finDec)
    "finalize check: a newly added projection targets an original block"
  checkStep (Ix.Kernel.Role.all.all fun s =>
      match t.addressOf? s with
      | some b =>
        if ixeFinal.consts.contains b && !ixe.consts.contains b then
          (Ix.Kernel.Role.all.all fun r =>
            if (groundRoles r).contains s then
              match t.addressOf? r with
              | some p =>
                !ixe.consts.contains p &&
                match recordAt ixeFinal p with
                | some c => !ixe.consts.contains (ownerOf p c)
                | none => true
              | none => true
            else true) &&
          (parAll 64 (fun (_, _, c?) =>
            match c? with
            | some c => !(literalRoles c).contains s
            | none => true) ixeDec)
        else true
      | none => true)
    "finalize check: a newly added role record introduces a new ground edge from original consts"
  let idxOld := recOldTask.get
  let idxNew := recNewTask.get
  checkStep (parAll 64 (fun (a, shapeNew) =>
      if ixe.consts.contains a then
        shapeNew.recs.toList.all fun r =>
          r.block == a ||
          (ixe.consts.contains r.block &&
            match idxOld.blocks[a]? with
            | some shapeOld => shapeOld.recs.toList.any fun r0 => r0.block == r.block
            | none => false)
      else true) idxNew.blocks.toArray)
    "finalize check: a newly added recursor attaches to an original inductive block"
  checkStep (parAll 64 (fun (a, shapeOld) =>
      if ixe.consts.contains a then
        shapeOld.recs.toList.all fun r =>
          r.block == a ||
          (ixeFinal.consts.contains r.block &&
            match idxNew.blocks[a]? with
            | some shapeNew => shapeNew.recs.toList.any fun r0 => r0.block == r.block
            | none => false)
      else true) idxOld.blocks.toArray)
    "finalize check: an original recursor edge disappeared"
  checkStep (parAll 64 (fun (a, bs) =>
      match ixeFinal.blobs.get? a with
      | some bs' => ByteArray.beq bs' bs
      | none => false) ixe.blobs.toArray)
    "finalize check: an original blob changed or disappeared"
  checkStep (parAll 64 (fun (_, _, c?) =>
      match c? with
      | some c => c.refs.toList.all fun b => !ixeFinal.blobs.contains b || ixe.blobs.contains b
      | none => true) ixeDec)
    "finalize check: an original record references a newly added blob"
  checkStep (parAll 64 (fun (a, _) =>
      ixeFinal.anonHints.get? a == ixe.anonHints.get? a) ixe.consts.toArray)
    "finalize check: an original record's reducibility hint changed"
  let pOld := pOldTask.get
  let pNew := pNewTask.get
  checkStep (parAll 64 (fun (r, aOld) =>
      if ixe.consts.contains r.block then
        (pNew.get? r == some aOld) &&
        (ixeFinal.anonHints.get? aOld == ixe.anonHints.get? aOld)
      else true) pOld.toArray)
    "finalize check: an original definition projection hint changed"
  checkStep (parAll 64 (fun (r, _) =>
      if ixe.consts.contains r.block then pOld.contains r else true) pNew.toArray)
    "finalize check: a newly added definition projection attaches to an original block"
  checkStep (parAll 64 (fun (n, d) =>
      match ixeFinal.named.get? n with
      | some d' => d'.addr == d.addr
      | none => false) ixe.named.toArray)
    "finalize check: an original published name changed address or disappeared"
  let saOld := saOldTask.get
  let saNew := saNewTask.get
  let faOld := faOldTask.get
  let faNew := faNewTask.get
  checkStep (parAll 64 (fun (x, a) =>
      (saNew[x]? == some a) &&
      (Ix.LeanIngress.Key.subst faNew (.id x) == Ix.LeanIngress.Key.subst faOld (.id x))) saOld.toArray)
    "finalize check: sourceAddrs or fiberAliasAt changed on an original name"
  checkStep pubRolesTask.get
    "finalize check: finalized artifact violates PublishedRolesBound"
  match Ix.RoleEvidence.quotientBundle () with
  | .error _ => pure ()
  | .ok b => do
    checkStep (Ix.LeanIngress.bundleDisjointBWithSrc saNew b)
      "finalize check: finalized artifact is not disjoint from the quotient bundle"
    pure ()

private theorem checkStep_bind_congr {b1 b2 : Bool} {msg : String} {r1 r2 : Except String Unit}
    (hb : b1 = b2) (hr : r1 = r2) :
    (do checkStep b1 msg; r1) = (do checkStep b2 msg; r2) := by
  subst hb; subst hr; rfl

set_option maxRecDepth 2048 in
@[csimp] theorem finalizeExtendsCheck_eq_par :
    @finalizeExtendsCheck = @finalizeExtendsCheckPar := by
  funext t ixe ixeFinal
  unfold finalizeExtendsCheck finalizeExtendsCheckPar
  dsimp only
  simp only [Ix.Compile.Parallel.map_eq, task_get_spawn_cc]
  have hixeMap : ∀ a,
      ((ixe.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)).foldl
        (init := Std.HashMap.emptyWithCapacity ixe.consts.size)
        fun m (a, lc, c?) => m.insert a (lc, c?)).get? a =
      (ixe.consts.get? a).map (fun lc => (lc, lc.get?)) := by
    intro a
    rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have htoList : ixe.consts.toArray.toList = ixe.consts.toList := by
      rw [← Std.HashMap.toArray_toList, List.toList_toArray]
    rw [htoList]
    have h0 : ∀ k, (Std.HashMap.emptyWithCapacity (α := Address)
        (β := Ixon.LazyConstant × Option Ixon.Constant) ixe.consts.size).get? k =
        (({} : Std.HashMap Address Ixon.LazyConstant).get? k).map (fun lc => (lc, lc.get?)) := by
      intro k; simp [Std.HashMap.get?_eq_getElem?]
    rw [foldl_insert_map_get? (fun lc : Ixon.LazyConstant => (lc, lc.get?)) ixe.consts.toList _ {} h0 a,
      foldl_insert_toList_get? ixe.consts a]
  have hixeMapSpec : ∀ a lc c?,
      ((ixe.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)).foldl
        (init := Std.HashMap.emptyWithCapacity ixe.consts.size)
        fun m (a, lc, c?) => m.insert a (lc, c?)).get? a = some (lc, c?) →
      c? = lc.get? := by
    intro a lc c? h
    rw [hixeMap a] at h
    cases hg : ixe.consts.get? a with
    | none => rw [hg] at h; cases h
    | some lc0 =>
      rw [hg] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, h.2]
  have hfinDec :
      (ixeFinal.consts.toArray.map fun (a, lc') =>
        (a, lc', decodeReuse
          ((ixe.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)).foldl
            (init := Std.HashMap.emptyWithCapacity ixe.consts.size)
            fun m (a, lc, c?) => m.insert a (lc, c?)) a lc')) =
      (ixeFinal.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)) := by
    congr 1; funext p; rcases p with ⟨a, lc'⟩
    dsimp only
    rw [decodeReuse_eq _ hixeMapSpec]
  rw [hfinDec]
  have hfinMap : ∀ a,
      ((ixeFinal.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)).foldl
        (init := Std.HashMap.emptyWithCapacity ixeFinal.consts.size)
        fun m (a, lc, c?) => m.insert a (lc, c?)).get? a =
      (ixeFinal.consts.get? a).map (fun lc => (lc, lc.get?)) := by
    intro a
    rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have htoList : ixeFinal.consts.toArray.toList = ixeFinal.consts.toList := by
      rw [← Std.HashMap.toArray_toList, List.toList_toArray]
    rw [htoList]
    have h0 : ∀ k, (Std.HashMap.emptyWithCapacity (α := Address)
        (β := Ixon.LazyConstant × Option Ixon.Constant) ixeFinal.consts.size).get? k =
        (({} : Std.HashMap Address Ixon.LazyConstant).get? k).map (fun lc => (lc, lc.get?)) := by
      intro k; simp [Std.HashMap.get?_eq_getElem?]
    rw [foldl_insert_map_get? (fun lc : Ixon.LazyConstant => (lc, lc.get?)) ixeFinal.consts.toList _ {} h0 a,
      foldl_insert_toList_get? ixeFinal.consts a]
  have h1 :
      parAll 256 (fun (a, lc, c?) =>
        match ((ixeFinal.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)).foldl
          (init := Std.HashMap.emptyWithCapacity ixeFinal.consts.size)
          fun m (a, lc, c?) => m.insert a (lc, c?)).get? a with
        | some (lc', c'?) => ByteArray.beq lc'.rawBytes lc.rawBytes && (c'? == c?)
        | none => false) (ixe.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)) =
      (ixe.consts.toList.all fun (a, lc) =>
        match ixeFinal.consts.get? a with
        | some lc' => lc'.rawBytes.data == lc.rawBytes.data && (lc'.get? == lc.get?)
        | none => false) := by
    rw [parAll_map_dec_eq_toList]
    congr 1; funext p; rcases p with ⟨a, lc⟩
    dsimp only
    rw [hfinMap a]
    cases ixeFinal.consts.get? a <;> rfl
  have hidxOld :
      Ix.Kernel.Reader.buildIndex (recordAt ixe)
        ((ixe.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)).filterMap fun (a, _, c?) => c?.map (a, ·)) =
      artifactRecIndex ixe := by
    unfold artifactRecIndex
    rw [storedRecords_eq_dec]
  have hidxNew :
      Ix.Kernel.Reader.buildIndex (recordAt ixeFinal)
        ((ixeFinal.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)).filterMap fun (a, _, c?) => c?.map (a, ·)) =
      artifactRecIndex ixeFinal := by
    unfold artifactRecIndex
    rw [storedRecords_eq_dec]
  have hpOld :
      (ixe.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)).foldl
        (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) projAtDecStep =
      projAtOf ixe := (foldl_projAt_eq ixe.consts).symm
  have hpNew :
      (ixeFinal.consts.toArray.map fun (a, lc) => (a, lc, lc.get?)).foldl
        (init := ({} : Std.HashMap (Ix.Kernel.ConstRef Address) Address)) projAtDecStep =
      projAtOf ixeFinal := (foldl_projAt_eq ixeFinal.consts).symm
  have hsa :
      parAll 64 (fun (x, a) =>
        ((Ix.LeanIngress.sourceAddrsFast ixeFinal)[x]? == some a) &&
        (Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)) (.id x) ==
         Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) (.id x)))
        (Ix.LeanIngress.sourceAddrsFast ixe).toArray =
      ((Ix.LeanIngress.sourceAddrs ixe).toList.all fun (x, a) =>
        ((Ix.LeanIngress.sourceAddrs ixeFinal)[x]? == some a) &&
        (Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixeFinal (Ix.LeanIngress.roleAtMap t)) (.id x) ==
         Ix.LeanIngress.Key.subst (Ix.LeanIngress.fiberAliasAt ixe (Ix.LeanIngress.roleAtMap t)) (.id x))) := by
    rw [parAll_hashMap_eq_toList]
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    constructor
    · intro h p hp
      have hg : (Ix.LeanIngress.sourceAddrs ixe)[p.1]? = some p.2 :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
      have hp' : p ∈ (Ix.LeanIngress.sourceAddrsFast ixe).toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ((Ix.LeanIngress.sourceAddrsFast_getElem? ixe p.1).trans hg)
      simpa [Ix.LeanIngress.sourceAddrsFast_getElem?] using h p hp'
    · intro h p hp
      have hg : (Ix.LeanIngress.sourceAddrsFast ixe)[p.1]? = some p.2 :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp
      have hp' : p ∈ (Ix.LeanIngress.sourceAddrs ixe).toList :=
        Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ((Ix.LeanIngress.sourceAddrsFast_getElem? ixe p.1).symm.trans hg)
      simpa [Ix.LeanIngress.sourceAddrsFast_getElem?] using h p hp'
  have hbd : ∀ b,
      Ix.LeanIngress.bundleDisjointBWithSrc (Ix.LeanIngress.sourceAddrsFast ixeFinal) b =
      Ix.LeanIngress.bundleDisjointB ixeFinal b :=
    fun b => Ix.LeanIngress.bundleDisjointBWithSrc_eq ixeFinal (Ix.LeanIngress.sourceAddrsFast ixeFinal) b
      (Ix.LeanIngress.sourceAddrsFast_getElem? ixeFinal)
  refine checkStep_bind_congr h1.symm ?_
  refine checkStep_bind_congr (by rw [parAll_hashMap_eq_toList]) ?_
  refine checkStep_bind_congr (by rw [parAll_map_dec_eq_toList]) ?_
  refine checkStep_bind_congr (by rw [parAll_map_dec_eq_toList]) ?_
  refine checkStep_bind_congr (by rw [parAll_map_dec_eq_toList]) ?_
  refine checkStep_bind_congr (by congr 1; funext s; cases t.addressOf? s <;> simp [parAll_map_dec_eq_toList]) ?_
  refine checkStep_bind_congr (by rw [hidxNew, hidxOld, parAll_hashMap_eq_toList]) ?_
  refine checkStep_bind_congr (by rw [hidxOld, hidxNew, parAll_hashMap_eq_toList]) ?_
  refine checkStep_bind_congr (by rw [parAll_hashMap_eq_toList]; rfl) ?_
  refine checkStep_bind_congr (by rw [parAll_map_dec_eq_toList]) ?_
  refine checkStep_bind_congr (by rw [parAll_hashMap_eq_toList]) ?_
  refine checkStep_bind_congr (by rw [hpOld, hpNew, parAll_hashMap_eq_toList]) ?_
  refine checkStep_bind_congr (by rw [hpNew, hpOld, parAll_hashMap_eq_toList]) ?_
  refine checkStep_bind_congr (by rw [parAll_hashMap_eq_toList]) ?_
  refine checkStep_bind_congr hsa.symm ?_
  refine checkStep_bind_congr rfl ?_
  generalize Ix.RoleEvidence.quotientBundle () = qb
  cases qb with
  | error _ => rfl
  | ok b => exact checkStep_bind_congr (hbd b).symm rfl

/-- Safe/logical declarations accepted by the logical-tier quotient checker
(`checkSourceCollapsedBundledAt`): excludes `partial` (`*_unsafe_rec`) and
`unsafe` (`*.ctorIdx._impl`, `getObjTagNat`, `unsafeCast`) runtime auxiliaries
pulled in by `collectSelectedDeps`. Any safe declaration referencing an unsafe
or partial constant still pulls that dependency into `LiveChecks.closure` and
fails closed in `checkSourceCollapsedBundledAt`. -/
@[expose] def isLogicalDecl : Lean.ConstantInfo → Bool
  | .defnInfo v => v.safety == .safe
  | .opaqueInfo v => !v.isUnsafe
  | .axiomInfo v => !v.isUnsafe
  | .inductInfo v => !v.isUnsafe
  | .ctorInfo v => !v.isUnsafe
  | .recInfo v => !v.isUnsafe
  | .thmInfo _ => true
  | .quotInfo _ => true

@[expose] def logicalRoots (prepared : List (Lean.Name × Lean.ConstantInfo)) : List Ix.Name :=
  prepared.filterMap fun (n, ci) =>
    if isLogicalDecl ci then some (Ix.Name.fromLeanName n) else none

@[expose] def logicalRootsPar (prepared : List (Lean.Name × Lean.ConstantInfo)) : List Ix.Name :=
  let arr := prepared.toArray
  let width := 64
  let n := arr.size
  let size := (n + width - 1) / width
  let chunks := if size == 0 then 0 else (n + size - 1) / size
  let tasks := (Array.range chunks).map fun c =>
    Task.spawn fun _ =>
      (arr.extract (c * size) ((c + 1) * size)).filterMap fun (nm, ci) =>
        if isLogicalDecl ci then some (Ix.Name.fromLeanName nm) else none
  (tasks.map (·.get)).flatten.toList

@[csimp] theorem logicalRoots_eq_par : @logicalRoots = @logicalRootsPar := by
  funext prepared
  unfold logicalRoots logicalRootsPar
  dsimp only
  simp only [Array.map_map, Function.comp_def, task_get_spawn_cc]
  have hcover := Ix.Compile.Parallel.chunks_cover prepared.toArray.size 64 (by decide)
  have hflat := Ix.Compile.Parallel.slices_flatten prepared.toArray
    ((prepared.toArray.size + 64 - 1) / 64)
    (if ((prepared.toArray.size + 64 - 1) / 64 == 0) = true then 0
     else (prepared.toArray.size + (prepared.toArray.size + 64 - 1) / 64 - 1) /
       ((prepared.toArray.size + 64 - 1) / 64))
  rw [Array.extract_eq_self_of_le hcover] at hflat
  have hf := congrArg (fun (xs : Array (Lean.Name × Lean.ConstantInfo)) =>
    xs.toList.filterMap fun (nm, ci) =>
      if isLogicalDecl ci then some (Ix.Name.fromLeanName nm) else none) hflat
  rw [Array.toList_flatten, List.filterMap_flatten, List.map_map] at hf
  rw [List.toList_toArray] at hf
  rw [← hf, Array.toList_flatten, Array.toList_map, Array.toList_map, List.map_map, List.map_map]
  congr 1
  congr 1
  funext c
  simp [Function.comp_def]

/-! ### Live decoded round-trip equality (`Ixon.deEnvWithCircuitMeta`) -/

@[expose] def envWireEqB (a b : Ixon.Env) : Bool :=
  a.consts.size == b.consts.size &&
  a.consts.toList.all (fun (k, lc) =>
    match b.consts.get? k with
    | some lc' => lazyConstantPreserved lc lc'
    | none => false) &&
  a.blobs.size == b.blobs.size &&
  a.blobs.toList.all (fun (k, v) => b.blobs.get? k == some v) &&
  a.anonHints.size == b.anonHints.size &&
  a.anonHints.toList.all (fun (k, v) => b.anonHints.get? k == some v) &&
  a.names.size == b.names.size &&
  a.names.toList.all (fun (k, n) =>
    match b.names.get? k with
    | some n' => Ix.Name.beqRaw n n'
    | none => false) &&
  a.named.size == b.named.size &&
  a.named.toList.all (fun (k, d) =>
    match b.named.getKey? k, b.named.get? k with
    | some k', some d' => Ix.Name.beqRaw k' k && d' == d
    | _, _ => false) &&
  a.comms.size == b.comms.size &&
  a.comms.toList.all (fun (k, v) => b.comms.get? k == some v) &&
  a.main == b.main &&
  a.assumptions.size == b.assumptions.size &&
  a.assumptions.toList.all (fun x => b.assumptions.contains x) &&
  a.roleBinding == b.roleBinding &&
  a.envelopeVersion == b.envelopeVersion

@[inline] def envWireEqBPar32 (a b : Ixon.Env) : Bool :=
  Ixon.envWireEqBPar a b 32

private theorem envWireEqB_eq_spec (a b : Ixon.Env) :
    envWireEqB a b = Ixon.envWireEqBSpec a b := rfl

/-- Parallel `envWireEqB` wired to `Ixon.envWireEqBPar` (`Ix/Ixon.lean`, proved via `Ixon.envWireEqBPar_eq`). -/
@[csimp] theorem envWireEqB_eq_par : @envWireEqB = @envWireEqBPar32 := by
  funext a b
  rw [envWireEqB_eq_spec a b, envWireEqBPar32, ← Ixon.envWireEqBPar_eq a b 32]

@[expose] def checkDecodedRoundTrip (artifact : Ixon.Env) (cm? : Option Ixon.CircuitMeta)
    (bytes : ByteArray) : Except String Unit := do
  let (decoded, cm?') ← Ixon.deEnvWithCircuitMeta bytes
  unless envWireEqB artifact decoded do
    throw "live cert check: deEnvWithCircuitMeta env mismatch after serialization"
  unless cm?' == cm? do
    throw "live cert check: deEnvWithCircuitMeta §7 circuit_meta mismatch after serialization"

@[inline] def checkDecodedRoundTripPar32 (artifact : Ixon.Env) (cm? : Option Ixon.CircuitMeta)
    (bytes : ByteArray) : Except String Unit :=
  Ixon.checkDecodedRoundTripPar artifact cm? bytes 32

private theorem checkDecodedRoundTrip_eq_spec (art : Ixon.Env) (cm? : Option Ixon.CircuitMeta)
    (bs : ByteArray) :
    checkDecodedRoundTrip art cm? bs = Ixon.checkDecodedRoundTripSpec art cm? bs := rfl

/-- Parallel decoded round-trip check (`Ixon.checkDecodedRoundTripPar`: parallel `envWireEqBPar`
+ 2-phase bucket-sliced `Ixon.parallelDropEnv`), proved via `Ixon.checkDecodedRoundTripPar_eq`. -/
@[csimp] theorem checkDecodedRoundTrip_eq_par :
    @checkDecodedRoundTrip = @checkDecodedRoundTripPar32 := by
  funext art cm? bs
  rw [checkDecodedRoundTrip_eq_spec art cm? bs, checkDecodedRoundTripPar32,
    ← Ixon.checkDecodedRoundTripPar_eq art cm? bs 32]

end LiveChecks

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
    (allowedAliases : Option (List (Ix.Name × Ix.Name)) := none) :
    IO (Except String (CertifiedOut × Finalization)) := do
  let inline := binderData == .inline
  let backend := Ix.RoleBinding.Compile.certifiedBackend workers defaultRoles inline modeCheck
  let certificates? ← if prefetch then
      some <$> Ix.RoleBinding.Compile.prefetchCertificates backend certSource
    else pure none
  let run : IO (Except String (CertifiedOut × Finalization)) := do
    let out ← match ← compileCertified source constants workers log defaultRoles (binderData := inline)
        (modeCheck := modeCheck) (deferModeCheck := !inline || !defaultRoles) with
      | .ok out => pure out
      | .error e => return .error e
    log s!"rss after the compile: {← Ix.Cli.residentSetSize}"
    if !allowPartial && !out.failures.isEmpty then return .ok (out, .refused)
    try
      let t0 ← IO.monoMsNow
      let baseEnv ← match binderData with
        | .post =>
          -- Run `BinderData.apply` BEFORE `finalize` so `finalize` extends the
          -- already-annotated environment without post-`finalize` re-addressing.
          let prelim ← if out.env.roleBinding.isSome then pure out.env else
            Ix.RoleBinding.Compile.finalize backend source certSource
              (.plain constants) out.env limits (existing? := out.existing?)
              (prefetched? := certificates?) (binderData := false)
          let (annotated, binders) ← IO.ofExcept (Ix.Compile.BinderData.apply prelim)
          log s!"binder data: {(← IO.monoMsNow) - t0}ms, rss {← Ix.Cli.residentSetSize}; \
            {binders.summary}"
          onBinders binders annotated
          let undecided := Ix.Compile.KernelAnnotate.undecidedSafe annotated workers
          unless undecided.isEmpty do
            throw (IO.userError s!"binder data: {undecided.size} safe record(s) with an undecided \
              binder")
          pure annotated
        | _ => pure out.env
      let tf ← IO.monoMsNow
      let artifact ← Ix.RoleBinding.Compile.finalize backend source certSource
        (.plain constants) baseEnv limits
        (existing? := if binderData == .post then none else out.existing?)
        (prefetched? := certificates?) (binderData := inline)
      let tb ← IO.monoMsNow
      log s!"finalize: {tb - tf}ms, rss {← Ix.Cli.residentSetSize}"
      let artifact ← match binderData with
        | .post => pure artifact
        | .inline =>
          -- the records `finalize` added (support, certificates, evidence) too
          let added : Array (Address × Ixon.LazyConstant) := artifact.consts.fold (init := #[])
            fun acc a lc => if baseEnv.consts.contains a then acc else acc.push (a, lc)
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
      -- Live R56 `CompileCorrect.finalizedCheckedFull` checks before `strip` and serialization.
      unless finalizedExtends baseEnv artifact do
        throw (IO.userError "live cert check: finalizedExtends failed")
      if !allowPartial && defaultRoles && binderData != .off then
        let t ← IO.ofExcept Ix.Kernel.Reader.defaultTable
        unless LiveChecks.roleEvidenceCheck do
          throw (IO.userError "live cert check: roleEvidenceCheck failed")
        IO.ofExcept (LiveChecks.artifactCheck t baseEnv)
        let canon := canonInput out.prepared.toArray workers
        let roots := LiveChecks.logicalRoots out.prepared
        let sub := LiveChecks.closure canon roots
        match Ix.LeanIngress.checkSourceCollapsedBundledAt baseEnv t sub (Ix.Cert.blocksOf sub) with
        | .ok _ => pure ()
        | .error e =>
          throw (IO.userError s!"live cert check: checkSourceCollapsedBundledAt failed: {e}")
        if let some allowed := allowedAliases then
          IO.ofExcept (LiveChecks.aliasFiberAuditCheck artifact sub allowed)
        IO.ofExcept (LiveChecks.finalizeExtendsCheck t baseEnv artifact)
      let cm? ← IO.ofExcept (circuitMeta out artifact)
      IO.ofExcept (validateFinalized out.annotated modeCheck artifact cm?)
      let t1 ← IO.monoMsNow
      let artifact := strip artifact
      IO.ofExcept (checkCircuitMetaAnon artifact cm?)
      let bytes ← IO.ofExcept (Ixon.serEnvWithCircuitMeta artifact cm?)
      IO.ofExcept (LiveChecks.checkDecodedRoundTrip artifact cm? bytes)
      log s!"serialize ({bytes.size} bytes): {(← IO.monoMsNow) - t1}ms"
      return .ok (out, .done artifact bytes)
    catch e => return .ok (out, .failed e.toString)
  try run
  finally
    if let some (_, task) := certificates? then
      let _ ← IO.wait task

end Ix.CompileM

end
