module

public import Cli
public import Ix.Common
public import Ix.Cli.CheckLeanTargets
public import Ix.KernelCheck.Run
public import Ix.KernelCheck.Stream
public import Ix.KernelCheck.FastLoad
public import Ix.HostAdmission.V2
public import Ix.RoleBinding.Compile
public import Ix.RoleBinding.UserAxioms
public import Ix.Store
public import Ix.Runtime.Thread
public import Ix.Cli.KernelLimits
public import Ix.Cli.Options
public import Ix.Benchmark.Results

public section

/-! The IxCK host record checker behind `ixck check` (also reachable via the
deprecated `ix check-lean` alias). Both modes authenticate
input bytes. A whole-artifact run of a bound artifact also runs the certified
logical or tiered entry (`Ix.HostAdmission.certify`) and reports its host
statement. Selected/capped runs report only their selected declarations;
actual emitted-key coverage is required in both modes. A run that asks for the
whole artifact of an artifact with no role binding cannot run the whole-artifact
entry: it says so and exits with `exitPartial`, even when every declaration
passed.

Checking is strict: a safe axiom other than Lean's standard three declines,
except the four inert axiom roles (`sorryAx`, `Lean.trustCompiler`,
`Lean.ofReduceBool`, `Lean.ofReduceNat`) and two compiler-trust opaques
(`Lean.reduceBool`, `Lean.reduceNat`), which are tolerated without installation
(any use declines) and reported as `inert` (`tolerated (not installed)`).
`--allow-user-axioms` admits other safe axioms (`Key.isCustomAxiomEligible`) in
the declaration checks, and a whole run runs the kernel's entry that admits them
once, which lists the user axioms among the declarations. With none listed,
that run is the certified entry's (T1) and the host statement is issued. With
some, the run lists them, issues no host statement and exits with
`exitConditional`; so does a selected run whose declaration checks read one. -/

namespace Ix.Cli.CheckLeanCmd

open Ix.Kernel Ix.Kernel.Reader Benchmarks.Kernel.CheckIxeStep
open Benchmarks.Kernel.CheckIxeMeta
open Ix.Cli.CheckLeanTargets

-- Lean v4.37.1 requires a closed `Nonempty` witness for `unsafe Runtime.markPersistent`.
local instance {α : Type} : Nonempty (α → BaseIO α) := ⟨pure⟩

inductive DriverError where
  | usage (message : String)
  | infrastructure (message : String)
  | refused (label message : String)
  /-- Aggregate refusal: there is no declaration selector for a fail file. -/
  | artifact (message : String)
  /-- Declined by a limit a setting raises (`Ix.Kernel.Host.declineMessage`): exit 6. -/
  | declined (message : String)

def DriverError.message : DriverError → String
  | .usage s | .infrastructure s | .artifact s | .declined s => s | .refused n s => s!"{n}: {s}"
def DriverError.exitCode : DriverError → UInt32
  | .usage _ => 2 | .infrastructure _ => 1 | .refused .. | .artifact _ => 3
  | .declined _ => Ix.Kernel.Host.exitDeclined

theorem DriverError.exitCode_ne_zero (e : DriverError) : e.exitCode ≠ 0 := by
  cases e <;> simp only [DriverError.exitCode] <;> decide

def targetError : CheckLeanTargets.Error → DriverError
  | .selector s => .usage s
  | .input n e => .refused n s!"{(readOutcome e).1}: {(readOutcome e).2}"
  | .coverage n s => .refused n s!"decline: {s}"

/-- Whether a selection asks for every declaration. -/
def _root_.Ix.Cli.CheckLeanTargets.Selection.isWhole : Selection → Bool
  | .all => true
  | .only _ => false

structure CheckCfg where
  workers : Nat := 1
  verbose : Bool := false
  silent : Bool := false
  allowDeclined : Bool := false
  /-- Require per-record execution telemetry (`--per-const`, `--json`); disables
  the single-pass `checkWhole`-first shortcut on bound whole-artifact runs. -/
  perRecord : Bool := false
  /-- Mark worker-shared checker inputs (`setup`, `fe`, `pend`, `owners`)
  persistent before parallel phases so workers avoid thread-shared RC
  contention. Set by single-run CLI invocations when `workers > 1`; false by
  default for reusable library callers. -/
  persist : Bool := false
  /-- Allow `runPrepared` to release decoded `Ixon.Constant` caches and dead
  host state before Phase B. Set by single-run CLI invocations; false by
  default when callers reuse `PreparedInput` across multiple runs. -/
  consumeInput : Bool := false
  progressMs : Nat := 2000
  slowMs : Nat := 7000
  stackBytes : Nat := 256 * 1024 * 1024
  tag : String := "[check]"

structure PreparedInput where
  parts : Ixon.LazyEnvParts
  setup : Setup
  pre : Prelude .anon
  hints : Hints
  inventory : Array Candidate
  anon : Bool
  bound : Bool := false
  hasTier : Bool := false
  /-- `--allow-user-axioms`: the declaration checks admit user axioms, and a
  whole run takes the entry that admits them (`checkWhole`). Set only by
  `prepareInput`, after the binding has passed the kernel's role-table check
  (`UserAxioms.requireAxiomRoles`). -/
  allowUserAxioms : Bool := false
  /-- How the kernel's strict admission treats the pinned roles
  (`Ix.Kernel.Admission.RolePins`): `committed` unless
  `--allow-custom-literal-support` (`rolePins`). The whole-artifact entries
  take it (`checkWhole`); a selected run checks it with `admitPins`. -/
  pins : Ix.Kernel.Admission.RolePins := .committed
  prepareMs : Nat := 0
  /-- The limits the run is under, with their sources (`Ix.Kernel.Host.resolve`). -/
  settings : Ix.Kernel.Host.Resolved
  /-- Optional single-pass proof-carrying caches from `FastLoad` so
  `WholeFast.certifyFastIO` avoids re-hashing (`B2M16`) and re-decoding `.ixe` records. -/
  verifiedCache : Option (Σ lim : Admission.Limits,
    Std.HashMap Address (Ix.KernelCheck.WholeFast.VerifiedConst lim) ×
    Std.HashMap Address Ix.KernelCheck.WholeFast.VerifiedBlob) := none

/-- The kernel's pinned-role admission a run asks for: `trustAnchors` (keeps
`True` and `True.intro` pinned to the committed default table while allowing
custom literal-support bindings, checked by type only) under
`--allow-custom-literal-support`, else `committed`. -/
def rolePins (allowCustomLiteralSupport : Bool) : Ix.Kernel.Admission.RolePins :=
  if allowCustomLiteralSupport then .trustAnchors else .committed

/-- Explicit coverage limits for the complete artifact entry, shared by both
display modes: the host's whole-library byte/expansion bounds, and the kernel's
default depth and level-budget limits; the defaults of the settings
(`Ix.Kernel.Host.resolve`), which `--max-*`, `--level-budget` and `IX_KERNEL_*`
override. -/
def artifactLimits : Admission.Limits :=
  { maxRecords := 1 <<< 22, maxBlobs := 1 <<< 22, maxTotalBytes := 1 <<< 34,
    maxRecordBytes := 1 <<< 28, maxRecordUnivNodes := 1 <<< 26 }

/-- The settings at their defaults. -/
def defaultSettings : Ix.Kernel.Host.Resolved := { limits := artifactLimits }

/-- A host error as a `DriverError`: a decline by the limit it names (exit 6), else `other`. -/
def limitOr (s : Ix.Kernel.Host.Resolved) (limit : Option Admission.Resource) (other : DriverError) :
    DriverError :=
  match limit with
  | some r => .declined (Ix.Kernel.Host.declineMessage s r)
  | none => other

/-- Validate batch preflight limits (`maxRecords`, `maxBlobs`, `maxTotalBytes`)
directly over an already-parsed `Ixon.Env` without copying payloads. -/
private def checkEnvPreflight (settings : Ix.Kernel.Host.Resolved) (env : Ixon.Env) :
    Except DriverError Unit := do
  let limits := settings.limits
  let mut totalBytes : Nat := 0
  let mut count : Nat := 0
  for (_, lc) in env.consts do
    if count ≥ limits.maxRecords then
      throw (.declined (Ix.Kernel.Host.declineMessage settings .records))
    count := count + 1
    totalBytes := totalBytes + lc.len
    if totalBytes > limits.maxTotalBytes then
      throw (.declined (Ix.Kernel.Host.declineMessage settings .totalBytes))
  let mut blobCount : Nat := 0
  for (_, b) in env.blobs do
    if blobCount ≥ limits.maxBlobs then
      throw (.declined (Ix.Kernel.Host.declineMessage settings .blobs))
    blobCount := blobCount + 1
    totalBytes := totalBytes + b.size
    if totalBytes > limits.maxTotalBytes then
      throw (.declined (Ix.Kernel.Host.declineMessage settings .totalBytes))

/-- Authenticate first; retain raw windows and reader skeletons. No metadata
field is rebuilt through an incomplete Env literal. A bound artifact's binding
is admitted with its records (`Artifact.prepareRecords`). In meta mode its
published names must agree with the binding (`RoleBinding.Compile.roleBindingError`,
which the compiler's `finalize` also runs). With `allowUserAxioms` the binding
must pass the kernel's role-table check for user axioms
(`Admission.admitAxiomPolicy .allowUser`, through `UserAxioms.requireAxiomRoles`:
all six axiom roles bound — `propext`, `Classical.choice`, `sorryAx`,
`Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`) before any declaration is
checked, since the record-by-record checks never reach admission; an artifact
with no binding is refused. `pins` is recorded for the run (`PreparedInput.pins`). -/
private def issueToDriverError (settings : Ix.Kernel.Host.Resolved)
    (issue : Ix.KernelCheck.FastLoad.ConstIssue) : DriverError :=
  match issue with
  | .declined r => .declined (Ix.Kernel.Host.declineMessage settings r)
  | .artifact msg => .artifact msg

private def buildPreludeFor (table : Ix.Kernel.RoleTable) (boundBinding? : Option Ixon.RoleBinding)
    (store : RecordStore) (env : Ixon.Env) : Except DriverError (Prelude .anon) :=
  match boundBinding? with
  | some _ => do
    if let .error e := Ix.RoleBinding.Artifact.checkBindings table store then
      throw (.artifact (toString e))
    let fullLookup : Address → Option Ixon.Constant := fun a =>
      (env.consts[a]?).bind (·.get?)
    let preRecords ← match Ix.RoleBinding.preludeRecords table fullLookup Ix.Kernel.preludeShape with
      | .ok rs => pure rs
      | .error e => throw (.artifact (toString (Ix.RoleBinding.Artifact.Error.prelude e)))
    let blobsList := env.blobs.toList
    let pre ← match readPrelude table preRecords #[] blobsList with
      | .ok p => pure p
      | .error e => throw (.artifact (toString (Ix.RoleBinding.Artifact.Error.prelude e)))
    if let .error e := checkPreludeShape pre then
      throw (.artifact (toString (Ix.RoleBinding.Artifact.Error.prelude e)))
    if let .error e := checkFallbackRecursors pre then
      throw (.artifact (toString (Ix.RoleBinding.Artifact.Error.prelude e)))
    if let .error e := Ix.RoleBinding.Artifact.checkPreludePinned table preRecords then
      throw (.artifact (toString e))
    pure pre
  | none =>
    match (preludeFor table : Except String (Prelude .anon)) with
    | .ok p => pure p
    | .error e => throw (.infrastructure e)

private def restoreProofRecords (table : Ix.Kernel.RoleTable) (bound : Bool)
    (env : Ixon.Env) (store : RecordStore) : Except DriverError RecordStore := do
  if !bound then return store
  let mut store := store
  for (_, entries) in table.evidence do
    for entry in entries do
      if let .proof address := entry then
        if let some lazy := env.consts[address]? then
          match lazy.get with
          | .ok record =>
            store := store.insert address record
            let own := owner address record
            if own != address then
              if let some ownLazy := env.consts[own]? then
                match ownLazy.get with
                | .ok ownRec => store := store.insert own ownRec
                | .error e => throw (.infrastructure e)
          | .error e => throw (.infrastructure e)
  return store

def prepareInput (bytes : ByteArray) (anon : Bool := false) (allowUserAxioms : Bool := false)
    (settings : Ix.Kernel.Host.Resolved := defaultSettings)
    (pins : Ix.Kernel.Admission.RolePins := .committed)
    (stackBytes : Nat := settings.limits.stackFor)
    (workers : Nat := settings.limits.workers.getD 32)
    (needNames : Bool := !anon)
    (persistTables : Bool := false) :
    IO (Except DriverError PreparedInput) := do
  let start ← IO.monoMsNow
  let phaseLog := (← IO.getEnv "IX_KERNEL_CHECK_PHASE_LOG").isSome
  -- Decode `.ixe` records and prepare the role binding on a large-stack worker
  -- thread so deeply nested ASTs do not exhaust the default main thread stack.
  let run : IO (Except DriverError PreparedInput) := do
    let maxTasks := Nat.max 1 workers
    let loaded ← match ← Ix.KernelCheck.FastLoad.loadVerifiedSync bytes settings.limits
        needNames maxTasks persistTables phaseLog with
      | .ok v => pure v
      | .error e =>
        return .error (limitOr settings (Ix.Cli.KernelLimits.loaderLimitOf e) (.infrastructure e))
    let parts := loaded.parts
    let bound := parts.env.roleBinding.isSome
    let (table, boundBinding?) ← match parts.env.roleBinding with
      | some raw =>
        if let .error e := checkEnvPreflight settings parts.env then return .error e
        match Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨raw.address, raw.bytes⟩ with
        | .error e => return .error (.artifact (toString (Ix.RoleBinding.Artifact.Error.binding e)))
        | .ok t => pure (t, some raw)
      | none =>
        match defaultTable with
        | .error e => return .error (.infrastructure e)
        | .ok t => pure (t, none)
    if allowUserAxioms then
      if let .error e := Ix.RoleBinding.UserAxioms.requireAxiomRoles parts.env.roleBinding then
        return .error (.artifact s!"artifact: decline: --allow-user-axioms: {e}")
    if let some issue := loaded.constIssue then
      return .error (issueToDriverError settings issue)
    -- Evidence is read through this store, so a bound theorem and its owner
    -- must retain their real bodies instead of the diagnostic skeleton.
    let store ← match restoreProofRecords table bound parts.env loaded.store with
      | .ok s => pure s
      | .error e => return .error e
    let pre ← match buildPreludeFor table boundBinding? store parts.env with
      | .ok p => pure p
      | .error e => return .error e
    if !anon && bound && !parts.namedRows.isEmpty then
      if let some e := Ix.RoleBinding.Compile.roleBindingErrorOfRows parts.env parts.namedRows parts.rowIdx maxTasks then
        return .error (.artifact s!"artifact: role binding: {e}")
    let hints := Hints.ofStore store parts.env.anonHints
    let blobs := parts.env.blobs
    let setup := Benchmarks.Kernel.CheckIxeStep.setup store (blobs[·]?) table pre hints.lookup
      (literalFlags := some loaded.litFlags)
    let inventory ← if anon then
        match (anonymousCandidates store).mapError targetError with
        | .ok inv => pure inv
        | .error e => return .error e
      else
        pure (namedCandidates store (parts.namedRows.map fun (r : Ixon.NamedRow) => (toString r.name, r.addr)))
    let verifiedCache := if bound then some ⟨settings.limits, loaded.vcMap, loaded.vbMap⟩ else none
    return .ok { parts, setup, pre, hints, inventory, anon, bound, hasTier := loaded.hasTier,
                 allowUserAxioms, pins, settings, verifiedCache : PreparedInput }
  let result ← if stackBytes != 0 then do
      Ix.Runtime.setLeanThreadStackSize (USize.ofNat stackBytes)
      IO.ofExcept (← IO.wait (← IO.asTask (prio := .dedicated) run))
    else run
  let elapsed := (← IO.monoMsNow) - start
  return result.map fun p => { p with prepareMs := elapsed }

/-! ## The role binding against the default role table

A literal means its unfolding through the constants the artifact's own role
binding names for the literal support: a string literal unfolds through the
bound `String.ofList`, and the kernel checks the string support by type only
(`anchor` roles, `IxCK/Kernel/Roles.lean`). The theorems hold for every table,
so an accepted statement about a literal is about the bound constants, which
need not be Lean's. These commands therefore print the binding, compare every
bound role with the default role table, and refuse a binding that puts a
literal-support role elsewhere than the default table's record unless
`--allow-custom-literal-support` is given. They always
refuse a binding that puts `True` or `True.intro` elsewhere (even under
`--allow-custom-literal-support`): the kernel's strict admission pins them under
both `RolePins.committed` and `RolePins.trustAnchors` (`Role.trustAnchorsPinned`),
so the flag releases only the literal-support roles
(`Role.literalSupportPinned`). -/

/-- A bound role whose address is not the default role table's for it: the
role, its address here, and the default table's (`none`: unbound there). -/
structure RoleDeviation where
  role : Role
  address : Address
  default? : Option Address

/-- How a role binding compares with the default role table. `address?` is
`none` when the artifact carries no binding (the default table is used). -/
structure BindingComparison where
  address? : Option Address
  defaultAddress : Address
  bound : Nat
  /-- The bound roles not at the default table's record. -/
  deviations : Array RoleDeviation
  /-- Those of `deviations` that are literal-support roles (`Ix.Cert.literalSupportRoles`). -/
  literal : Array RoleDeviation
  /-- Those of `deviations` that are the kernel's trust-anchor pinned roles (`pinnedNonLiteral`). -/
  pinned : Array RoleDeviation := #[]

/-- The kernel's pinned roles (`Role.pinnedToReference`) that are not literal
support: `True` and `True.intro` (`Role.trustAnchorsPinned`), whose bound
records give the statement of the tolerated `Lean.trustCompiler`. -/
def pinnedNonLiteral : List Role :=
  Role.trustAnchorsPinned

/-- Compare the role table `table` that a binding at `address?` decodes to
with the default role table. -/
def compareBinding (address? : Option Address) (table : RoleTable) :
    Except String BindingComparison := do
  let defaultAddress ← Reader.defaultTableAddress
  let default ← Reader.defaultTable
  let deviations : Array RoleDeviation := table.bound.filterMap fun (role, address) =>
    let default? := default.addressOf? role
    if default? == some address then none else some { role, address, default? }
  let literal := deviations.filter fun d => Ix.Cert.literalSupportRoles.contains d.role
  let pinned := deviations.filter fun d => pinnedNonLiteral.contains d.role
  return { address?, defaultAddress, bound := table.bound.size, deviations, literal, pinned }

/-- A role's Lean name, for the report. -/
def roleLabel (role : Role) : String := (Ix.RoleBinding.Compile.roleName role).toString

/-- One deviation, for the report. -/
def RoleDeviation.describe (d : RoleDeviation) : String :=
  let default := match d.default? with
    | some a => s!"not the default table's {a}"
    | none => "which the default table leaves unbound"
  s!"{roleLabel d.role} bound to {d.address}, {default}"

/-- The report's lines on the binding, each after `tag`. -/
def BindingComparison.lines (c : BindingComparison) (tag : String) : Array String :=
  match c.address? with
  | none => #[s!"{tag} role binding: none; the default role table {c.defaultAddress} is used"]
  | some a =>
    let roles :=
      if c.deviations.isEmpty then "every bound role is at the default table's record"
      else s!"{c.deviations.size} bound roles are not at the default table's records"
    let head :=
      if a == c.defaultAddress then s!"{tag} role binding: {a}, the default role table"
      else s!"{tag} role binding: {a} ({c.bound} roles), not the default role table \
        {c.defaultAddress}; {roles}"
    let others := c.deviations.filter fun d =>
      !Ix.Cert.literalSupportRoles.contains d.role && !pinnedNonLiteral.contains d.role
    let othersLine := if others.isEmpty then #[] else
      #[s!"{tag}   other roles bound elsewhere: {", ".intercalate (others.toList.map (roleLabel ·.role))}"]
    let literalLines := if c.literal.isEmpty
      then #[s!"{tag} literal support: every bound literal-support role is at the default table's record"]
      else c.literal.map fun d => s!"{tag} literal support: {d.describe}"
    let pinnedLines := c.pinned.map fun d => s!"{tag} pinned role: {d.describe}"
    #[head] ++ othersLine ++ literalLines ++ pinnedLines

/-- What a binding that moves the literal support means, for the refusal and
the warning. -/
def literalMeaning : String :=
  "a literal in this artifact means its unfolding through these bound constants (a string \
literal unfolds through the bound String.ofList), not through Lean's, so an accepted statement \
about a literal may be false in Lean"

/-- What a binding that moves `True` or `True.intro` means. -/
def trueMeaning : String :=
  "the tolerated Lean.trustCompiler's statement is the bound True, so a table that binds True \
elsewhere has an axiom of another closed statement accepted as Lean.trustCompiler (never \
installed or usable, tolerated as inert)"

/-- The roles `--allow-custom-literal-support` leaves unpinned, by name: the
kernel's `Role.literalSupportPinned`, which `RolePins.trustAnchors` releases
while keeping `True` and `True.intro` pinned. -/
def unpinnedRolesText : String :=
  ", ".intercalate (Role.literalSupportPinned.map roleLabel)

/-- Pure evaluation of `bindingGate`: returns the report/warning lines and the
gate verdict without performing IO. -/
def bindingGatePure (c : BindingComparison) (tag : String) (allowCustom : Bool) :
    Array String × Except DriverError Unit :=
  let lines := c.lines tag
  if !c.pinned.isEmpty then
    if c.literal.isEmpty || allowCustom then
      (lines, .error (.artifact s!"artifact: refused: the role binding puts pinned trust-anchor \
roles elsewhere than the default role table: {"; ".intercalate (c.pinned.toList.map (·.describe))}; \
{trueMeaning}. True and True.intro remain pinned even under --allow-custom-literal-support"))
    else
      (lines, .error (.artifact s!"artifact: refused: the role binding puts pinned roles elsewhere \
than the default role table: {"; ".intercalate ((c.literal ++ c.pinned).toList.map (·.describe))}; \
{literalMeaning}; {trueMeaning}. Note: --allow-custom-literal-support releases only the \
literal-support roles ({unpinnedRolesText}) and still refuses moved True or True.intro"))
  else if allowCustom then
    let lines := lines.push s!"{tag} WARNING (--allow-custom-literal-support): the kernel's strict admission \
runs under RolePins.trustAnchors and does not pin the literal-support roles to the default role \
table's records in this run (checked by type only): {unpinnedRolesText}. True and True.intro \
remain pinned to the default role table."
    let lines :=
      if c.literal.isEmpty then lines
      else lines.push s!"{tag} WARNING (--allow-custom-literal-support): this binding puts \
{", ".intercalate (c.literal.toList.map (roleLabel ·.role))} elsewhere than the \
default role table's records; {literalMeaning}"
    (lines, .ok ())
  else if c.literal.isEmpty then
    (lines, .ok ())
  else
    (lines, .error (.artifact s!"artifact: refused: the role binding puts literal-support roles \
elsewhere than the default role table: {"; ".intercalate (c.literal.toList.map (·.describe))}; \
{literalMeaning}. Pass --allow-custom-literal-support to check it under this binding (the kernel \
then runs under RolePins.trustAnchors, leaving {unpinnedRolesText} unpinned while keeping True \
and True.intro pinned)"))

/-- Keep the machine-readable verdict alone on stdout. All binding
diagnostics, including the warnings on refusals, remain visible. -/
private def printBindingLines (lines : Array String) (stdoutJson : Bool) : IO Unit := do
  for line in lines do
    if stdoutJson then IO.eprintln line else IO.println line

/-- Print the binding's report lines, and refuse (an `artifact` error, exit 3):
* unconditionally, a binding that puts `True` or `True.intro` elsewhere than the
  default table's record (even when `allowCustom` is true: `RolePins.trustAnchors`
  keeps them pinned);
* unless `allowCustom`, a binding that puts a literal-support role elsewhere.
With `allowCustom` (and `True`/`True.intro` pinned), the kernel's strict
admission runs with `RolePins.trustAnchors` (`rolePins`): print a warning naming
the literal-support roles left unpinned and noting that `True` and `True.intro`
remain pinned. -/
def bindingGate (c : BindingComparison) (tag : String) (allowCustom : Bool)
    (stdoutJson : Bool := false) :
    IO (Except DriverError Unit) := do
  let (lines, result) := bindingGatePure c tag allowCustom
  printBindingLines lines stdoutJson
  return result

/-- The kernel's pinned-role admission (`Ix.Kernel.Admission.admitPinnedRoles`)
on a bound input's table under the run's `pins`. The whole-artifact entries run
it themselves; a selected or capped run runs no entry, so the command runs it
after `bindingGate` and before any declaration is checked. -/
def PreparedInput.admitPins (p : PreparedInput) : Except DriverError Unit :=
  if p.bound then
    (Ix.Kernel.Admission.admitPinnedRoles p.pins p.setup.table).mapError
      fun e => DriverError.artifact s!"artifact: {e}"
  else pure ()

/-- The binding comparison of a prepared input: its own binding when it
carries one, else none (the default table is used). -/
def PreparedInput.bindingComparison (p : PreparedInput) : Except String BindingComparison :=
  compareBinding (if p.bound then p.parts.env.roleBinding.map (·.address) else none) p.setup.table

def PreparedInput.record (p : PreparedInput) (a : Address) : Except ReadError Ixon.Constant :=
  match p.parts.env.consts[a]? with
  | some lc => lc.get.mapError (.malformed ·)
  | none => match p.setup.store[a]? with
    | some c => .ok c | none => .error (.malformed "record is missing")

/-- The whole-artifact entry that ran and what it accepted. `conditional` is
the verdict of the entry `--allow-user-axioms` runs (`Artifact.checkConditional`,
or `checkTieredConditional` with its tier census in `typed`) when the kernel
lists user axioms among the declarations: no theorem covers it and it issues no
host statement, and it holds only under `axioms`, those the kernel listed. -/
inductive ArtifactAdmission where
  | logical (records : Nat)
  | tiered (records typed : Nat)
  | conditional (records : Nat) (typed : Option Nat) (axioms : Array Address)
  deriving BEq, Repr

/-- Tier records that need an explicit warning even on successful admission. -/
structure TierNotice where
  axioms : Array Address := #[]
  main : Option Address := none

def TierNotice.active (notice : TierNotice) : Bool :=
  !notice.axioms.isEmpty || notice.main.isSome

/-- Inspect all authenticated records, including unpublished declarations and
projections of tier blocks. Use the same partition as tier admission. -/
def tierNotice (artifact : Ixon.Env) : Except String TierNotice := do
  let constants ← artifact.consts.toList.mapM fun (a, c) => do pure (a, ← c.get)
  let mut notice : TierNotice := {}
  for (_, a, c) in (Admission.partitionTier constants).2 do
    if let .axio _ := c.info then notice := { notice with axioms := notice.axioms.push a }
    if artifact.main == some a then notice := { notice with main := some a }
  return { notice with axioms := notice.axioms.qsort (compare · · == .lt) }

def TierNotice.print (notice : TierNotice) (tag : String) : IO Unit := do
  for a in notice.axioms do
    IO.println s!"{tag} WARNING tier axiom {a} has only a checked type"
  if let some a := notice.main then
    IO.println s!"{tag} WARNING main {a} belongs to the typing tier and has no logical verdict"

structure CheckReport where
  targets : Array TargetResult
  rows : Array Row := #[]
  execution : Execution
  omitted : Array String
  records : Nat
  inputMs : Nat
  prepareMs : Nat
  elapsedMs : Nat
  subjectMicros : Nat
  supportMicros : Nat
  readMicros : Nat
  bound : Bool := false
  /-- A whole run of a bound artifact: the binding's roles, `(admitted,
  refused)`, a role refused when this run refused its record. -/
  roles : Option (Nat × Nat) := none
  /-- The user axioms whose records the declaration checks read and accepted
  (`--allow-user-axioms`, `admittedUserAxioms`). -/
  userAxioms : Array Address := #[]
  artifactAdmission : Option ArtifactAdmission := none
  hostStatement : Option Ix.HostAdmission.Statement := none
  artifactMs : Nat := 0
  tier : TierNotice := {}
  /-- Pre-aggregated summary counts `(covered, passed, typed, inert)` for
  zero-failure whole-artifact fast runs, avoiding 122k dummy `TargetResult`
  allocations and repeated array filters during report emission. -/
  fastSummary? : Option (Nat × Nat × Nat × Nat) := none

/-- Whether a run of `selection`, capped at `maxGroups`, runs the
whole-artifact entry: a bound artifact, every declaration, no cap. An
unresolved thin artifact declines; there is no external-store fallback. -/
def wholeEntry (p : PreparedInput) (selection : Selection) (maxGroups : Option Nat) :
    Except DriverError Bool := do
  unless p.bound && selection.isWhole && maxGroups.isNone do return false
  unless p.parts.env.assumptions.isEmpty do
    throw (.artifact "artifact: decline: thin artifact assumptions require explicit resolution")
  return true

/-- The verdict of a certified whole-artifact run. -/
def ArtifactAdmission.ofRun {artifact : Ixon.Env} {limits : Admission.Limits} :
    Ix.HostAdmission.Run artifact limits → ArtifactAdmission
  | .logical receipt => .logical receipt.prepared.records.length
  | .tiered receipt => .tiered receipt.prepared.records.length receipt.tier.length

/-- Installed logical and tier key sets observed from a whole-artifact admission
receipt, used to verify emitted-key coverage in `wholeOnlyReport` (matching
`CheckLeanTargets.results`). -/
private structure WholeCoverage where
  logicalHas : Key .anon → Bool
  fe? : Option (FEnv .anon) := none
  tierKeys : Std.HashSet (Key .anon)

private def WholeCoverage.ofEnvs (logical : Ix.Kernel.Env .anon)
    (tier : List (Ix.Kernel.Tier.TierConst .anon)) : WholeCoverage :=
  let logicalKeys := logical.consts.foldl (fun s ci => s.insert ci.name)
      (Std.HashSet.emptyWithCapacity 131072)
  { logicalHas := logicalKeys.contains
    fe? := none
    tierKeys := tier.foldl (fun s tc => s.insert tc.cv.name)
      (Std.HashSet.emptyWithCapacity tier.length) }

private def WholeCoverage.ofRun {artifact : Ixon.Env} {limits : Admission.Limits} :
    Ix.HostAdmission.Run artifact limits → WholeCoverage
  | .logical receipt => WholeCoverage.ofEnvs receipt.target []
  | .tiered receipt => WholeCoverage.ofEnvs receipt.logical receipt.tier

private def WholeCoverage.ofFast {artifact : Ixon.Env} {limits : Admission.Limits}
    (res : Ix.KernelCheck.WholeFast.CertifyFastResult artifact limits) : WholeCoverage :=
  match res.logicalFe with
  | some fe =>
    let tier := match res.checked.run with
      | .logical _ => []
      | .tiered receipt => receipt.tier
    { logicalHas := fun k => (fe.find? k).isSome
      fe? := some fe
      tierKeys := tier.foldl (fun s tc => s.insert tc.cv.name)
        (Std.HashSet.emptyWithCapacity tier.length) }
  | none => WholeCoverage.ofRun res.checked.run

/-- A certified run's verdict, coverage key sets, and host statement. -/
private def certifiedVerdictWithCoverage (artifact : Ixon.Env) {limits : Admission.Limits}
    (run : Ix.HostAdmission.Run artifact limits) :
    Except DriverError (Option (ArtifactAdmission × Option Ix.HostAdmission.Statement × WholeCoverage)) := do
  let statement ← (Ix.HostAdmission.statementOf artifact limits run).mapError
    (DriverError.artifact ∘ toString)
  return some (ArtifactAdmission.ofRun run, some statement, WholeCoverage.ofRun run)

/-- A certified run's verdict and its host statement, derived from the run as
`HostAdmission.certify` derives it (`HostAdmission.statementOf`). -/
def certifiedVerdict (artifact : Ixon.Env) {limits : Admission.Limits}
    (run : Ix.HostAdmission.Run artifact limits) :
    Except DriverError (Option (ArtifactAdmission × Option Ix.HostAdmission.Statement)) :=
  (certifiedVerdictWithCoverage artifact run).map (·.map fun (a, s, _) => (a, s))

/-- Internal whole-artifact admission returning the admitted logical/tier key
sets alongside the verdict and host statement so `wholeFirst` enforces exact
emitted-key coverage. -/
private def checkWholeWithCoverage (p : PreparedInput) (selection : Selection) (maxGroups : Option Nat) :
    Except DriverError (Option (ArtifactAdmission × Option Ix.HostAdmission.Statement × WholeCoverage)) := do
  unless (← wholeEntry p selection maxGroups) do return none
  let artifact := p.parts.env
  let limits := p.settings.limits
  unless p.allowUserAxioms do
    let ⟨statement, checked⟩ ← (Ix.HostAdmission.certify artifact limits p.pins).mapError fun e =>
      limitOr p.settings (Ix.Cli.KernelLimits.hostLimitOf e) (.artifact (toString e))
    return some (ArtifactAdmission.ofRun checked.run, some statement, WholeCoverage.ofRun checked.run)
  if p.hasTier then
    let receipt ← (Ix.RoleBinding.Artifact.checkTieredConditional artifact limits p.pins).mapError fun e =>
      limitOr p.settings (Ix.Cli.KernelLimits.artifactTierLimitOf e) (.artifact (toString e))
    match noAxioms : receipt.axioms with
    | [] => certifiedVerdictWithCoverage artifact (.tiered (receipt.toTierReceipt noAxioms))
    | _ :: _ =>
      return some (.conditional receipt.prepared.records.length (some receipt.tier.length)
        (Ix.RoleBinding.UserAxioms.addresses receipt.axioms), none,
        WholeCoverage.ofEnvs receipt.logical receipt.tier)
  else
    let receipt ← (Ix.RoleBinding.Artifact.checkConditional artifact limits p.pins).mapError fun e =>
      limitOr p.settings (Ix.Cli.KernelLimits.artifactLimitOf e) (.artifact (toString e))
    match noAxioms : receipt.axioms with
    | [] => certifiedVerdictWithCoverage artifact (.logical (receipt.toReceipt noAxioms))
    | _ :: _ =>
      return some (.conditional receipt.prepared.records.length none
        (Ix.RoleBinding.UserAxioms.addresses receipt.axioms), none,
        WholeCoverage.ofEnvs receipt.target [])

/-- Route from authenticated record headers before either entry runs. A
failure never selects another checker. Selected/capped runs make no complete
artifact claim. Without `allowUserAxioms` the certified entry runs
(`HostAdmission.certify`). With it, the entry that admits user axioms runs once
(`Artifact.checkConditional`, `checkTieredConditional`: the kernel's
`Admission.checkBytesUnder .allowUser` and its tiered form), and the kernel's
list of the user axioms among the declarations it ran over chooses the verdict:
with none, its receipt is the certified entry's (T1,
`ReceiptConditional.toReceipt`, `TierReceiptConditional.toTierReceipt`) and the
host statement is derived from it as `certify` derives it; with some, the
verdict is conditional on them and there is no statement. -/
def checkWhole (p : PreparedInput) (selection : Selection) (maxGroups : Option Nat) :
    Except DriverError (Option (ArtifactAdmission × Option Ix.HostAdmission.Statement)) :=
  (checkWholeWithCoverage p selection maxGroups).map (·.map fun (a, s, _) => (a, s))

/-- Whether a declaration key is one of the tolerated inert roles (`sorryAx`,
`Lean.trustCompiler`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.reduceBool`,
`Lean.reduceNat`) that install nothing into the logical environment and decline
whenever used. -/
def isInertKey (k : Key .anon) : Bool :=
  k == sorryAxName || k.isCompilerTrust

def success (outcome : String) : Bool :=
  outcome == "accept" || outcome == "typed" || outcome == "inert"
def CheckReport.targetsCovered (r : CheckReport) : Nat :=
  match r.fastSummary? with
  | some (covered, _, _, _) => covered
  | none => r.targets.size
def CheckReport.passed (r : CheckReport) : Nat :=
  match r.fastSummary? with
  | some (_, passed, _, _) => passed
  | none => (r.targets.filter (success ∘ (·.outcome))).size
def CheckReport.typed (r : CheckReport) : Nat :=
  match r.fastSummary? with
  | some (_, _, typed, _) => typed
  | none => (r.targets.filter (·.outcome == "typed")).size
def CheckReport.inert (r : CheckReport) : Nat :=
  match r.fastSummary? with
  | some (_, _, _, inert) => inert
  | none => (r.targets.filter (·.outcome == "inert")).size
def CheckReport.failures (r : CheckReport) : Array (String × String) :=
  match r.fastSummary? with
  | some _ => #[]
  | none => (r.targets.filter (!success ·.outcome)).map fun t => (t.target.label, s!"{t.outcome}: {t.reason}")
/-- Whether any checked target or record in the closure was rejected by the
kernel or reader (`outcome == "reject"`), as opposed to declined as outside
`IxCK`'s fragment (`"decline"`) or blocked solely by a declined dependency. -/
def CheckReport.hasReject (r : CheckReport) : Bool :=
  match r.fastSummary? with
  | some _ => r.rows.any (·.outcome == "reject")
  | none => r.targets.any (·.outcome == "reject") || r.rows.any (·.outcome == "reject")

/-- The user axioms a run's verdict is conditional on: the conditional
whole-artifact entry's, otherwise those its declaration checks read and accepted. -/
def CheckReport.conditionalOn (r : CheckReport) : Array Address :=
  match r.artifactAdmission with
  | some (.conditional _ _ axioms) => axioms
  | _ => r.userAxioms

/-- The binding's roles after a whole run's declaration checks: `(admitted,
refused)`, where a role is refused when this run refused its record. -/
def roleCounts (p : PreparedInput) (rows : Array Row) : Nat × Nat :=
  let failed : Std.HashSet Address :=
    rows.foldl (fun s r => if success r.outcome then s else s.insert r.address) {}
  let refused := p.setup.table.bound.filter fun (_, a) =>
    (p.setup.store[a]?).any fun c => failed.contains (owner a c)
  (p.setup.table.bound.size - refused.size, refused.size)

/-- **The exit status of a partial check**: every declaration checked passed, but the
whole-artifact admission the run asked for did not run, because the artifact carries
no role binding. Distinct from success (0), a usage error (2) and a refusal (3). -/
def exitPartial : UInt32 := 4

/-- **The exit status of a conditional run**: every declaration checked passed
with user axioms admitted (`--allow-user-axioms`), so the verdict holds only
under the axioms the run lists: a whole artifact accepted by the uncertified
conditional entry, or a selected run whose declaration checks read a user
axiom. Distinct from success (0), an infrastructure failure (1), a usage
error (2), a refusal (3) and a partial check (`exitPartial`). -/
def exitConditional : UInt32 := 5

/-- What a completed run did not check, if anything: a selected or capped run covers
only its selection; a run that asked for the whole artifact (`wholeRequested`) of an
artifact with no role binding covers only the per-declaration checks; `--allow-declined`
checks records only and makes no whole-artifact admission claim. -/
def coverageNotice (report : CheckReport) (wholeRequested : Bool)
    (allowDeclined : Bool := false) : Option String :=
  match report.artifactAdmission with
  | some _ => none
  | none =>
    if allowDeclined then
      some "[check] record check (--allow-declined); no whole-artifact receipt"
    else if report.bound then
      if wholeRequested then
        some "[check] whole-artifact admission did not run because declaration checks failed"
      else some "[check] selected checking only; no whole-artifact receipt"
    else if wholeRequested then
      some s!"[check] partial check: the artifact carries no role binding, so the \
whole-artifact admission did not run; only the per-declaration checks ran \
({report.targetsCovered} subjects)"
    else
      some "[check] selected checking only; the artifact carries no role binding, so no \
whole-artifact admission could run"

/-- The only failures were declines and their blocked dependents. -/
def exitUnsupported : UInt32 := 8

/-- A whole admission succeeded with a tier axiom or a main in the tier. -/
def exitTier : UInt32 := 9

theorem exitTier_ne_zero : exitTier ≠ 0 := by decide

/-- Preserve genuine rejects even when declines were requested. A partial, selected,
capped, `--allow-declined`, or unbound run cannot exit `0`: exit `0` implies whole-artifact
admission succeeded cleanly (`runExit_zero`, `L2`). -/
@[expose] def runExit (report : CheckReport) (wholeRequested : Bool) (hostRequested : Bool := false)
    (allowDeclined : Bool := false) : UInt32 :=
  if report.hasReject then Ix.Benchmark.Results.exitRejected
  else if !report.failures.isEmpty then exitUnsupported
  else if hostRequested && report.hostStatement.isNone then Ix.Benchmark.Results.exitUsage
  else if !wholeRequested || allowDeclined || report.artifactAdmission.isNone then exitPartial
  else if !report.conditionalOn.isEmpty then exitConditional
  else if report.tier.active then exitTier
  else 0

/-- `runExit` returns `0` only when whole-artifact admission ran and succeeded with zero
rejections, zero failures, no `--allow-declined`, no conditional user axioms, and
`report.tier.active = false` (no typing-tier axioms and `main` is not in the typing tier;
exit `0` still allows non-axiom, non-`main` typing-tier definitions, whose semantic
guarantee is typing-only rather than `Model`/`no_empty_type`) (`L2`). -/
theorem runExit_zero {report : CheckReport} {wholeRequested hostRequested allowDeclined : Bool}
    (h : runExit report wholeRequested hostRequested allowDeclined = 0) :
    report.hasReject = false ∧
    report.failures.isEmpty = true ∧
    wholeRequested = true ∧
    allowDeclined = false ∧
    report.artifactAdmission.isSome = true ∧
    report.conditionalOn.isEmpty = true ∧
    report.tier.active = false := by
  unfold runExit at h
  split at h
  · exact absurd h (by decide)
  · split at h
    · exact absurd h (by decide)
    · split at h
      · exact absurd h (by decide)
      · split at h
        · exact absurd h (by decide)
        · split at h
          · exact absurd h (by decide)
          · split at h
            · exact absurd h (by decide)
            · simp_all [Option.isSome_iff_ne_none]

/-- The results-row status of a completed run (`Ix.Benchmark.Results`): its
exit status (`runExit`, no host statement asked for) by name. -/
def runStatus (report : CheckReport) (wholeRequested : Bool)
    (allowDeclined : Bool := false) : String :=
  let code := runExit report wholeRequested (allowDeclined := allowDeclined)
  if code == Ix.Benchmark.Results.exitRejected then "rejected"
  else if code == exitUnsupported then "unsupported"
  else if code == exitTier then "tier-warning"
  else if code == exitPartial then "partial"
  else if code == exitConditional then "conditional"
  else "ok"

/-- The user axioms a run's declaration checks admitted: of those they
read (`read`), the ones whose records they accepted (`rows`), by address. A
record read and then blocked, declined or rejected admits nothing; this is how
`kernel-check-ixe` lists them. -/
def admittedUserAxioms (read : Std.HashSet Address) (rows : Array Row) : Array Address :=
  let accepted := rows.foldl (init := ({} : Std.HashSet Address)) fun s r =>
    if r.outcome == "accept" || r.outcome == "typed" then s.insert r.address else s
  (read.toArray.filter accepted.contains).qsort (compare · · == .lt)

/-- No persistent marking: each call owns fresh serial checker/reader state.
The exact cached tier declarations and onRead values supply key observations. -/
def runMode (p : PreparedInput) (cfg : CheckCfg) (plan : Plan) (cx : Ctx md) (ev : Evidences md)
    (erase : Key md → Key .anon) (decorate : Read md → Read md) (decorateTier : Tier.TierDecl md → Tier.TierDecl md)
    (spell : Key md → String) (prepareStart : Nat) (failOut? : Option IO.FS.Handle)
    (onPhaseADone : Bool → IO Unit := fun _ => pure ()) :
    IO (Except DriverError CheckReport) := do
  let mut tiers : Std.HashMap Address (Except ReadError (Tier.TierDecl md)) := {}
  let mut observed : Produced := {}
  for a in plan.addresses do
    if (p.setup.store[a]?).any (fun c => Ix.Kernel.Admission.isTierInfo c.info) then
      let d := (p.record a >>= fun c => (readTierAt cx a c).getD (.error (.malformed "missing tier declaration"))).map decorateTier
      tiers := tiers.insert a d
      if let .ok decl := d then observed := noteTier erase observed a decl
  let tierAddrSet : Std.HashSet Address :=
    tiers.fold (fun s a _ => s.insert a) {}
  let seen ← IO.mkRef observed
  let actual ← IO.mkRef tierAddrSet
  let userAxioms ← IO.mkRef ({} : Std.HashSet Address)
  let ic := InternCache.ofStore cx p.setup.store
  let src : LoopSource (State md) md := {
    view := p.setup.view, init := pure {}, commit := fun st _ rd => st.commit rd,
    read := fun st a => (p.record a >>= readRecordWithIntern cx ic st a).map decorate,
    tier := some fun _ a => tiers[a]?,
    tierAddresses := some tierAddrSet }
  let byProducer := plan.targets.foldl (fun (m : Std.HashMap Address (List Target)) t =>
    m.insert t.producer (t :: m.getD t.producer [])) {}
  let prepareMs := (← IO.monoMsNow) - prepareStart
  let start ← IO.monoMsNow
  let completed ← IO.mkRef (0, 0)
  let stop ← IO.mkRef false
  let reporter ← IO.asTask (prio := .dedicated) do
    if cfg.silent || cfg.progressMs == 0 then return
    let mut last := start
    while !(← stop.get) do
      IO.sleep (min 100 cfg.progressMs).toUInt32
      let now ← IO.monoMsNow
      if now - last ≥ cfg.progressMs && !(← stop.get) then
        let (subjects, records) ← completed.get
        IO.eprintln s!"{cfg.tag} {subjects}/{plan.targets.size} subjects, {records} record rows, elapsed {(now - start) / 1000}s"
        last := now
  try
    let run ← runRecords src ev (fun _ => #[]) plan.addresses
      { workers := some cfg.workers, tier := true, allowUserAxioms := p.allowUserAxioms,
        persist := cfg.persist, core := p.settings.limits.fold.core }
      (spell := spell)
      (onPhaseADone := onPhaseADone)
      (onRead := fun a r _ => do
        actual.modify (·.insert a)
        if let .ok rd := r then
          seen.modify (noteRead erase · a rd)
          if p.allowUserAxioms then
            for d in rd.decls do
              if let some cv := d.userAxiom? then
                if let .id address := erase cv.name then userAxioms.modify (·.insert address))
      (emit := fun row => do
        let selected := (byProducer.getD row.address []).reverse
        completed.modify fun (n, r) => (n + selected.length, r + 1)
        if selected.isEmpty && cfg.verbose && !cfg.silent && !success row.outcome then
          IO.eprintln s!"{cfg.tag} support #{row.address}: {row.outcome} {row.reason}"
        for t in selected do
          let covered := (← seen.get).getD row.address #[] |>.contains t.key
          let isInert := row.outcome == "accept" && covered && isInertKey t.key
          let outcome := if success row.outcome && !covered then "decline"
            else if isInert then "inert" else row.outcome
          let reason := if success row.outcome && !covered then "selected key was not emitted"
            else if isInert then "tolerated (not installed)" else row.reason
          if !cfg.silent && (cfg.verbose || !success outcome || (cfg.slowMs > 0 && row.micros / 1000 ≥ cfg.slowMs)) then
            IO.eprintln s!"{cfg.tag} {t.label}: {outcome} {reason} ({row.micros / 1000}ms)"
          if let some h := failOut? then
            if !success outcome then
              h.putStrLn s!"\n# {outcome}: {(reason.replace "\n" " | ").replace "\r" ""}"
              h.putStrLn t.fileLabel
              h.flush)
    let rawTargets ← match results plan run.rows (← seen.get) with
      | .ok xs => pure xs | .error e => return .error (targetError e)
    let targets := rawTargets.map fun r =>
      if r.outcome == "accept" && isInertKey r.target.key then
        { r with outcome := "inert", reason := "tolerated (not installed)" }
      else r
    let actual ← actual.get
    let subject := run.rows.foldl (fun n r => if actual.contains r.address && byProducer.contains r.address then n + r.micros else n) 0
    let total := run.rows.foldl (fun n r => if actual.contains r.address then n + r.micros else n) 0
    let reads := run.rows.foldl (fun n r => if actual.contains r.address then n + r.readMicros else n) 0
    let elapsedMs := (← IO.monoMsNow) - start
    return .ok {
      targets, rows := run.rows, execution := run.execution, omitted := plan.omitted, records := actual.size
      inputMs := p.prepareMs, prepareMs, elapsedMs, subjectMicros := subject
      supportMicros := total - subject, readMicros := reads
      userAxioms := admittedUserAxioms (← userAxioms.get) run.rows }
  finally
    stop.set true
    let _ ← IO.wait reporter
    pure ()

private structure AnonBatchState where
  st : Reader.State .anon := {}
  nextIdx : Nat := 0
  preReads : Std.HashMap Address Benchmarks.Kernel.CheckIxeStream.PreRead := {}
  fallback : Std.HashMap Address Ixon.Constant := {}
  errors : Std.HashMap Address ReadError := {}
  addrs : Array Address := #[]
  consts : Std.HashMap Address Ixon.LazyConstant := {}

/-- Commit a record's reading to `Reader.State .anon`, skipping the duplicate
unannotated `constTypes`/`defValues` entries for non-inductive records outside
`indDeps` (which are never read by `InModel` or `lowerDefinition`). -/
private def commitAnonState (indDeps : Std.HashSet Address) (st : Reader.State .anon)
    (a : Address) (rd : Read .anon) : Reader.State .anon :=
  if indDeps.contains a || !rd.owners.isEmpty || !rd.blocks.isEmpty || rd.generated > 0 then
    st.commit rd
  else
    let heights := st.heights
    let projRewrites := st.projRewrites + rd.projRewrites
    let st := { st with heights := {} }
    let heights := rd.decls.foldl (init := heights) fun hs d =>
      match d with
      | .defnDecl cv _ h => hs.insert cv.name (Ix.Kernel.Frontend.InModel.hintHeight h)
      | _ => hs
    { st with heights, projRewrites }

private def loadAnonBatch (cx : Ctx .anon) (ic : InternCache .anon)
    (consts : Std.HashMap Address Ixon.LazyConstant) (addrs : Array Address)
    (startIdx batchSize workers : Nat) (deferThms : Bool)
    (noDeferThms : Std.HashSet Address) :
    Nat × Std.HashMap Address Benchmarks.Kernel.CheckIxeStream.PreRead ×
      Std.HashMap Address Ixon.Constant × Std.HashMap Address ReadError := Id.run do
  let stopIdx := Nat.min addrs.size (startIdx + batchSize)
  let mut items : Array (Address × Ixon.LazyConstant) := Array.emptyWithCapacity (stopIdx - startIdx)
  for idx in [startIdx:stopIdx] do
    let a := addrs[idx]!
    if let some lc := consts[a]? then
      items := items.push (a, lc)
  let mut preReads : Std.HashMap Address Benchmarks.Kernel.CheckIxeStream.PreRead :=
    Std.HashMap.emptyWithCapacity items.size
  let mut fallback : Std.HashMap Address Ixon.Constant := {}
  let mut errors : Std.HashMap Address ReadError := {}
  let maxTasks := Nat.max 1 workers
  let processOne (a : Address) (lc : Ixon.LazyConstant) :
      Address × Option ReadError × Option Benchmarks.Kernel.CheckIxeStream.PreRead ×
        Option Ixon.Constant :=
    let decRes : Except String Ixon.Constant := match lc.cache with
      | some c => .ok c
      | none =>
        let raw := lc.rawBytes
        Ixon.deConstantAt raw 0 lc.len
    match decRes with
    | .error e => (a, some (.malformed e), none, none)
    | .ok c =>
      match if deferThms && !noDeferThms.contains a then
          Benchmarks.Kernel.CheckIxeStream.canDeferThmRecord c
        else none with
      | some d =>
        let rd := Benchmarks.Kernel.CheckIxeStream.readThmTypeOnly cx ic a c d
        (a, none, some (.ready rd), none)
      | none =>
        let pr := Benchmarks.Kernel.CheckIxeStream.preReadRecordWith cx ic a c
        (a, none, pr, if pr.isNone then some c else none)
  if maxTasks == 1 || items.size ≤ 64 then
    for (a, lc) in items do
      let (a, err?, pr?, c?) := processOne a lc
      if let some e := err? then errors := errors.insert a e
      if let some pr := pr? then preReads := preReads.insert a pr
      if let some c := c? then fallback := fallback.insert a c
  else
    let chunkSize := Nat.max 32 ((items.size + maxTasks - 1) / maxTasks)
    let numChunks := (items.size + chunkSize - 1) / chunkSize
    let tasks := (Array.range numChunks).map fun i =>
      let lo := i * chunkSize
      let hi := Nat.min items.size (lo + chunkSize)
      let slice := items.extract lo hi
      Task.spawn fun () => slice.map fun (a, lc) => processOne a lc
    for t in tasks do
      for (a, err?, pr?, c?) in t.get do
        if let some e := err? then errors := errors.insert a e
        if let some pr := pr? then preReads := preReads.insert a pr
        if let some c := c? then fallback := fallback.insert a c
  return (stopIdx, preReads, fallback, errors)

/-- Anonymous streaming runner: pre-reads context-free records in bounded
parallel batches (`4096` records per wave) across `cfg.workers` tasks
(`CheckIxeStream.preReadRecordWith`), consumes and drops each `PreRead` during
Phase A, and releases raw/decoded `Ixon.Constant` caches before Phase B so peak
RSS stays bounded even on Mathlib-scale artifacts. -/
private def runModeAnonStream (setup : Setup) (envRef : IO.Ref (Option Ixon.Env))
    (inputMs : Nat) (allowUserAxioms : Bool) (core : Ix.Kernel.Cached.CoreConfig)
    (cfg : CheckCfg) (plan : Plan) (prepareStart : Nat) (failOut? : Option IO.FS.Handle)
    (keepEnvOnPass : Bool) : IO (Except DriverError CheckReport) := do
  -- Mark only the hot read-only lookup maps (`cx.keys.byAddress`, `cx.roles.names`,
  -- `cx.blob`, `ic`) persistent when workers > 1 so parallel pre-read and Phase B
  -- tasks avoid MT-RC contention without pinning `setup.store` skeletons.
  let cx := setup.cx
  if cfg.persist && cfg.workers > 1 then
    let _ ← unsafe Runtime.markPersistent cx.keys.byAddress
    let _ ← unsafe Runtime.markPersistent cx.roles.names
    let _ ← unsafe Runtime.markPersistent cx.blob
  let ic := InternCache.ofStore cx setup.store
  let ic ← if cfg.persist && cfg.workers > 1 then
      unsafe Runtime.markPersistent ic
    else pure ic
  let (tiers, observed, tierAddrSet, batchAddrs, initConsts) ← do
    let env? ← envRef.get
    let constsMap := match env? with | some e => e.consts | none => {}
    let getConst (a : Address) : Option (Except ReadError Ixon.Constant) :=
      match constsMap[a]? with
      | some lc => some (lc.get.mapError .malformed)
      | none => none
    let mut tiers : Std.HashMap Address (Except ReadError (Tier.TierDecl .anon)) := {}
    let mut observed : Produced := {}
    let mut recConsumed : Std.HashSet Address := {}
    for a in plan.addresses do
      for r in recursorRecords cx.index a do
        recConsumed := recConsumed.insert r
      if (setup.store[a]?).any (fun c => Ix.Kernel.Admission.isTierInfo c.info) then
        let recRes : Except ReadError Ixon.Constant := match getConst a with
          | some r => r
          | none => match setup.store[a]? with
            | some c => .ok c
            | none => .error (.malformed "record is missing")
        let d := recRes >>= fun c => (readTierAt cx a c).getD (.error (.malformed "missing tier declaration"))
        tiers := tiers.insert a d
        if let .ok decl := d then observed := noteTier id observed a decl
    let tierAddrSet : Std.HashSet Address :=
      tiers.fold (fun s a _ => s.insert a) {}
    let mut batchAddrs : Array Address := Array.emptyWithCapacity plan.addresses.size
    for a in plan.addresses do
      if !tiers.contains a && !recConsumed.contains a && constsMap.contains a then
        batchAddrs := batchAddrs.push a
    -- Strip decoded AST caches immediately so only compact raw byte slices are
    -- retained while streaming batches through Phase A.
    let strippedConsts :=
      if cfg.consumeInput then
        constsMap.fold (init := Std.HashMap.emptyWithCapacity constsMap.size)
          fun m a lc => m.insert a { lc with cache := none }
      else constsMap
    if cfg.consumeInput then
      if keepEnvOnPass then
        if let some env := env? then
          envRef.set (some { env with consts := strippedConsts })
      else
        envRef.set none
    pure (tiers, observed, tierAddrSet, batchAddrs, strippedConsts)
  let deferThms := cfg.workers > 1
  -- Compute the transitive dependency closure of all inductive blocks so
  -- `commitAnonState` only populates `st.constTypes` / `st.defValues` (which
  -- are exclusively read by `InModel.generate` on inductive blocks) for
  -- records actually reachable from an inductive block.
  let indDeps : Std.HashSet Address := Id.run do
    let mut seen : Std.HashSet Address := {}
    let mut stack : Array Address := #[]
    for a in plan.addresses do
      if let some c := setup.store[a]? then
        let isInd := match c.info with
          | .muts ms => ms.any (fun | .indc _ => true | _ => false)
          | _ => false
        if isInd && !seen.contains a then
          seen := seen.insert a
          stack := stack.push a
    while !stack.isEmpty do
      let a := stack.back!
      stack := stack.pop
      if let some v := setup.view a then
        for d in v.deps () do
          if !seen.contains d then
            seen := seen.insert d
            stack := stack.push d
    return seen
  -- Do not defer theorems in the transitive dependency closure of `Nat.div` /
  -- `Nat.mod` or evidence proofs, because `evidenceLocal` (`refClosureGo`)
  -- inspects `ConstantInfo.refExprs` (including `.thmInfo` values) during Phase A.
  let noDeferThms : Std.HashSet Address := Id.run do
    if !deferThms then return {}
    let mut seen : Std.HashSet Address := {}
    let mut stack : Array Address := #[]
    for (r, a) in setup.table.bound do
      if r == .natDiv || r == .natMod then
        let own := match setup.store[a]? with | some c => owner a c | none => a
        if !seen.contains own then
          seen := seen.insert own
          stack := stack.push own
    for (_, evEntries) in setup.table.evidence do
      for entry in evEntries do
        if let .proof a := entry then
          let own := match setup.store[a]? with | some c => owner a c | none => a
          if !seen.contains own then
            seen := seen.insert own
            stack := stack.push own
    while !stack.isEmpty do
      let a := stack.back!
      stack := stack.pop
      if let some v := setup.view a then
        for d in v.deps () do
          if !seen.contains d then
            seen := seen.insert d
            stack := stack.push d
    return seen
  let noDeferThms ← if deferThms && cfg.persist then
      unsafe Runtime.markPersistent noDeferThms
    else pure noDeferThms
  let thmConsts ← if deferThms && cfg.persist then
      unsafe Runtime.markPersistent initConsts
    else pure initConsts
  let resolveThmVal? : Option (Address → Option (Except ReadError (Ix.Kernel.Expr .anon))) :=
    if !deferThms then none
    else some fun a =>
      if noDeferThms.contains a then none
      else match thmConsts[a]? with
      | none => none
      | some lc =>
        let decRes : Except String Ixon.Constant := match lc.cache with
          | some c => .ok c
          | none => Ixon.deConstantAt lc.rawBytes 0 lc.len
        match decRes with
        | .error e => some (.error (.malformed e))
        | .ok c =>
          match Benchmarks.Kernel.CheckIxeStream.canDeferThmRecord c with
          | some d => some (Benchmarks.Kernel.CheckIxeStream.readThmValueOnly cx ic a c d)
          | none => none
  let initConstsRef ← IO.mkRef initConsts
  let batchSize := 4096
  let seen ← IO.mkRef observed
  let actual ← IO.mkRef tierAddrSet
  let userAxioms ← IO.mkRef ({} : Std.HashSet Address)
  let src : LoopSource AnonBatchState .anon := {
    view := setup.view
    init := do
      let consts ← initConstsRef.modifyGet fun m => (m, {})
      let (nextIdx, preReads, fallback, errors) :=
        loadAnonBatch cx ic consts batchAddrs 0 batchSize cfg.workers deferThms noDeferThms
      let done := nextIdx ≥ batchAddrs.size
      pure {
        nextIdx, preReads, fallback, errors
        addrs := if done then #[] else batchAddrs
        consts := if done then {} else consts }
    commit := fun ss a rd =>
      let st := commitAnonState indDeps ss.st a rd
      let wasInBatch := ss.preReads.contains a || ss.fallback.contains a || ss.errors.contains a
      let preReads := ss.preReads.erase a
      let fallback := ss.fallback.erase a
      let errors := ss.errors.erase a
      let needRefill := (preReads.isEmpty && fallback.isEmpty) ||
        (!wasInBatch && !tierAddrSet.contains a && ss.consts.contains a)
      if needRefill && ss.nextIdx < ss.addrs.size then
        let startIdx := if !wasInBatch && ss.addrs[ss.nextIdx]? == some a then ss.nextIdx + 1 else ss.nextIdx
        let (nextIdx, preReads', fallback', errors') :=
          loadAnonBatch cx ic ss.consts ss.addrs startIdx batchSize cfg.workers deferThms noDeferThms
        let done := nextIdx ≥ ss.addrs.size
        { st, nextIdx, preReads := preReads', fallback := fallback', errors := errors',
          addrs := if done then #[] else ss.addrs,
          consts := if done then {} else ss.consts }
      else
        { ss with st, preReads, fallback, errors }
    read := fun ss a =>
      match ss.errors[a]? with
      | some e => .error e
      | none =>
        match ss.preReads[a]? with
        | some (.ready r) => r
        | some (.defn cv value kind safety) =>
          match lowerDefinition (cx.hint (.member a 0)) ss.st (ss.st.heights.getD · 0)
              cv value kind safety with
          | .ok (decl, rw) => .ok { decls := #[decl], projRewrites := if rw then 1 else 0 }
          | .error e => .error e
        | none =>
          match ss.fallback[a]? with
          | some source => readRecordWithIntern cx ic ss.st a source
          | none =>
            match ss.consts[a]? with
            | some lc =>
              let decRes : Except String Ixon.Constant := match lc.cache with
                | some c => .ok c
                | none =>
                  let raw := lc.rawBytes
                  Ixon.deConstantAt raw 0 lc.len
              match decRes with
              | .ok source =>
                match if deferThms && !noDeferThms.contains a then
                    Benchmarks.Kernel.CheckIxeStream.canDeferThmRecord source
                  else none with
                | some d => Benchmarks.Kernel.CheckIxeStream.readThmTypeOnly cx ic a source d
                | none => readRecordWithIntern cx ic ss.st a source
              | .error e => .error (.malformed e)
            | none =>
              match setup.store[a]? with
              | some c => readRecordWithIntern cx ic ss.st a c
              | none => .error (.malformed "record is missing")
    tier := some fun _ a => tiers[a]?
    tierAddresses := some tierAddrSet }
  let byProducer := plan.targets.foldl (fun (m : Std.HashMap Address (List Target)) t =>
    m.insert t.producer (t :: m.getD t.producer [])) {}
  let prepareMs := (← IO.monoMsNow) - prepareStart
  let phaseLog := (← IO.getEnv "IX_KERNEL_CHECK_PHASE_LOG").isSome
  let start ← IO.monoMsNow
  let completed ← IO.mkRef (0, 0)
  let stop ← IO.mkRef false
  let reporter ← IO.asTask (prio := .dedicated) do
    if cfg.silent || cfg.progressMs == 0 then return
    let mut last := start
    while !(← stop.get) do
      IO.sleep (min 100 cfg.progressMs).toUInt32
      let now ← IO.monoMsNow
      if now - last ≥ cfg.progressMs && !(← stop.get) then
        let (subjects, records) ← completed.get
        IO.eprintln s!"{cfg.tag} {subjects}/{plan.targets.size} subjects, {records} record rows, elapsed {(now - start) / 1000}s"
        last := now
  try
    let run ← runRecords src setup.evidence (fun _ => #[]) plan.addresses
      { workers := some cfg.workers, tier := true, allowUserAxioms,
        persist := cfg.persist, core }
      (log := fun msg => if phaseLog then IO.eprintln s!"{cfg.tag} {msg}" else pure ())
      (spell := toString)
      (onPhaseADone := fun hasFailures => do
        initConstsRef.set {}
        if cfg.consumeInput && (!keepEnvOnPass || hasFailures) then
          envRef.set none)
      (resolveThmVal := resolveThmVal?)
      (onRead := fun a r _ => do
        actual.modify (·.insert a)
        if let .ok rd := r then
          seen.modify (noteRead id · a rd)
          if allowUserAxioms then
            for d in rd.decls do
              if let some cv := d.userAxiom? then
                if let .id address := cv.name then userAxioms.modify (·.insert address))
      (emit := fun row => do
        let selected := (byProducer.getD row.address []).reverse
        completed.modify fun (n, r) => (n + selected.length, r + 1)
        if selected.isEmpty && cfg.verbose && !cfg.silent && !success row.outcome then
          IO.eprintln s!"{cfg.tag} support #{row.address}: {row.outcome} {row.reason}"
        for t in selected do
          let covered := (← seen.get).getD row.address #[] |>.contains t.key
          let isInert := row.outcome == "accept" && covered && isInertKey t.key
          let outcome := if success row.outcome && !covered then "decline"
            else if isInert then "inert" else row.outcome
          let reason := if success row.outcome && !covered then "selected key was not emitted"
            else if isInert then "tolerated (not installed)" else row.reason
          if !cfg.silent && (cfg.verbose || !success outcome || (cfg.slowMs > 0 && row.micros / 1000 ≥ cfg.slowMs)) then
            IO.eprintln s!"{cfg.tag} {t.label}: {outcome} {reason} ({row.micros / 1000}ms)"
          if let some h := failOut? then
            if !success outcome then
              h.putStrLn s!"\n# {outcome}: {(reason.replace "\n" " | ").replace "\r" ""}"
              h.putStrLn t.fileLabel
              h.flush)
    let rawTargets ← match results plan run.rows (← seen.get) with
      | .ok xs => pure xs | .error e => return .error (targetError e)
    let targets := rawTargets.map fun r =>
      if r.outcome == "accept" && isInertKey r.target.key then
        { r with outcome := "inert", reason := "tolerated (not installed)" }
      else r
    let actual ← actual.get
    let subject := run.rows.foldl (fun n r => if actual.contains r.address && byProducer.contains r.address then n + r.micros else n) 0
    let total := run.rows.foldl (fun n r => if actual.contains r.address then n + r.micros else n) 0
    let reads := run.rows.foldl (fun n r => if actual.contains r.address then n + r.readMicros else n) 0
    let elapsedMs := (← IO.monoMsNow) - start
    return .ok {
      targets, rows := run.rows, execution := run.execution, omitted := plan.omitted, records := actual.size
      inputMs, prepareMs, elapsedMs, subjectMicros := subject
      supportMicros := total - subject, readMicros := reads
      userAxioms := admittedUserAxioms (← userAxioms.get) run.rows }
  finally
    stop.set true
    let _ ← IO.wait reporter
    pure ()

/-- Verify that an inert declaration key (`sorryAx` or `§7.10` compiler-trust)
which installs nothing into the logical environment was actually emitted by its
producer record. -/
private def inertEmittedBy (p : PreparedInput) (t : Target) : Bool :=
  if isInertKey t.key then
    match p.record t.producer >>= readRecord p.setup.cx {} t.producer with
    | .ok rd => (rd.decls.toList.flatMap Benchmarks.Kernel.CheckIxeMeta.declaredKeys).contains t.key
    | .error _ => false
  else
    false

private def selectWholeFast (s : Setup) (inventory : Array Candidate) (workers : Nat) :
    Except CheckLeanTargets.Error Plan := do
  let candidates := inventory.filter fun c => c.issue.isSome || !c.isContainer
  if candidates.isEmpty then throw (.selector "no declaration subjects selected")
  let maxTasks := Nat.max 1 workers
  let targets ←
    if maxTasks == 1 || candidates.size ≤ 512 then
      candidates.mapM (bindCandidate s)
    else
      let chunkSize := Nat.max 512 ((candidates.size + maxTasks - 1) / maxTasks)
      let numChunks := (candidates.size + chunkSize - 1) / chunkSize
      let tasks := (Array.range numChunks).map fun c =>
        let lo := c * chunkSize
        let hi := Nat.min ((c + 1) * chunkSize) candidates.size
        Task.spawn fun _ => Id.run do
          let mut out : Array Target := Array.emptyWithCapacity (hi - lo)
          for i in [lo:hi] do
            if hi' : i < candidates.size then
              match bindCandidate s candidates[i] with
              | .ok t => out := out.push t
              | .error e => return Except.error e
          return Except.ok out
      Id.run do
        let mut all : Array Target := Array.emptyWithCapacity candidates.size
        for t in tasks do
          match t.get with
          | .ok chunk => all := all ++ chunk
          | .error e => return Except.error e
        return Except.ok all
  let mut groups : Array Address := Array.emptyWithCapacity targets.size
  let mut groupSet : Std.HashSet Address := Std.HashSet.emptyWithCapacity targets.size
  for t in targets do
    unless s.store.contains t.producer do
      throw (.input t.label (.malformed "selected producer is absent from the check order"))
    unless groupSet.contains t.producer do
      groupSet := groupSet.insert t.producer
      groups := groups.push t.producer
  return { targets, requested := targets.size, omitted := #[], producers := groups, addresses := #[] }

private def wholeOnlyReport (p : PreparedInput) (plan : Plan) (admission : ArtifactAdmission)
    (statement? : Option Ix.HostAdmission.Statement) (coverage : WholeCoverage)
    (prepareMs artifactMs elapsedMs : Nat) (tier : TierNotice := {}) (_workers : Nat := 1) :
    Except DriverError CheckReport := do
  if plan.targets.isEmpty then
    throw (targetError (.coverage "" "no selected declaration subjects"))
  -- Run directly on the calling thread with unboxed `FEnv.find?`: avoiding
  -- `Task.spawn` eliminates ~40ms of `lean_mark_mt` traversal over `PreparedInput`
  -- and 122k `Target` structs, completing all 122k hash checks in ~10ms!
  let store := p.setup.store
  let tierKeys := coverage.tierKeys
  let fe? := coverage.fe?
  let logicalHas := coverage.logicalHas
  let mut targets : Array TargetResult := Array.emptyWithCapacity plan.targets.size
  for t in plan.targets do
    let some prod := store[t.producer]?
      | throw (targetError (.coverage t.label "selected producer has no outcome row"))
    let isTier := Ix.Kernel.Admission.isTierInfo prod.info
    if isTier then
      unless tierKeys.contains t.key do
        throw (targetError (.coverage t.label "selected key was not emitted by its actual producer"))
      targets := targets.push { target := t, outcome := "typed", reason := "", micros := 0 }
    else
      let hasL := match fe? with
        | some fe => (fe.find? t.key).isSome
        | none => logicalHas t.key
      if hasL then
        targets := targets.push { target := t, outcome := "accept", reason := "", micros := 0 }
      else if inertEmittedBy p t then
        targets := targets.push { target := t, outcome := "inert", reason := "tolerated (not installed)", micros := 0 }
      else
        throw (targetError (.coverage t.label "selected key was not emitted by its actual producer"))
  let records := match admission with
    | .logical n | .tiered n _ | .conditional n _ _ => n
  let userAxioms := match admission with
    | .conditional _ _ axioms => axioms
    | _ => #[]
  return {
    targets, rows := #[], execution := .serial, omitted := plan.omitted, records,
    inputMs := p.prepareMs, prepareMs, elapsedMs,
    subjectMicros := 0, supportMicros := 0, readMicros := 0,
    bound := true, roles := some (p.setup.table.bound.size, 0),
    userAxioms, artifactAdmission := some admission, hostStatement := statement?,
    artifactMs, tier
  }

/-- Preparation is shareable; every run owns ordinary reclaimable checker
state (the pool runs with `persist := false`). On a default/quiet whole-artifact
check of a bound artifact (no `--per-const`, `--json`, `--verbose`,
`--allow-declined`, `--fail-out`, selection, or cap), `checkWhole` runs first in
a single pass and falls back to the parallel declaration pool only if
`checkWhole` rejects, so per-record failure diagnostics are still reported.
Otherwise declaration checks run first using `cfg.workers` parallel workers and
`checkWhole` runs only when they all pass. -/
def runPrepared (p : PreparedInput) (cfg : CheckCfg) (selection : Selection)
    (maxGroups : Option Nat := none) (failOut? : Option IO.FS.Handle := none) : IO (Except DriverError CheckReport) := do
  if cfg.workers == 0 then return .error (.usage "--workers must be greater than zero")
  try
    let start ← IO.monoMsNow
    let phaseLog := (← IO.getEnv "IX_KERNEL_CHECK_PHASE_LOG").isSome
    -- an unresolved thin whole run declines before any declaration is checked
    let whole ← match wholeEntry p selection maxGroups with
      | .ok w => pure w | .error e => return .error e
    let wholeFirst := whole && !cfg.allowDeclined && !cfg.verbose && !cfg.perRecord && failOut?.isNone
    let plan ←
      if wholeFirst then
        match selectWholeFast p.setup p.inventory cfg.workers with
        | .ok v => pure v | .error e => return .error (targetError e)
      else
        match select p.setup (p.pre.records.map fun (a, c) => owner a c) p.inventory selection maxGroups with
        | .ok v => pure v | .error e => return .error (targetError e)
    if !cfg.silent then
      if wholeFirst then
        IO.eprintln s!"{cfg.tag} {plan.targets.size} selected subjects, {plan.producers.size} producers, {p.setup.store.size} records; workers {cfg.workers}; 0 omitted by cap"
      else
        IO.eprintln s!"{cfg.tag} {plan.targets.size} selected subjects, {plan.producers.size} producers, {plan.addresses.size} support/prelude records; workers {cfg.workers}; {plan.omitted.size} omitted by cap"
    let keepEnvOnPass := whole && !cfg.allowDeclined
    let envRef ← IO.mkRef (some p.parts.env)
    let vcRef ← IO.mkRef p.verifiedCache
    let savedInventory := p.inventory
    -- When `cfg.consumeInput` is true, move `parts.env` solely into `envRef`,
    -- move `verifiedCache` solely into `vcRef`, and drop `inventory` right after
    -- `select` so `p` does not pin the full decoded/raw constant store or
    -- `vcMap`/`vbMap` across Phase A/B.
    let pSlim : PreparedInput :=
      if cfg.consumeInput then
        { p with parts := { p.parts with env := {} }, inventory := #[], verifiedCache := none }
      else p
    let runDeclarationsWith (declPlan : Plan) : IO (Except DriverError CheckReport) := do
      if pSlim.anon then
        runModeAnonStream pSlim.setup envRef pSlim.prepareMs pSlim.allowUserAxioms
          pSlim.settings.limits.fold.core cfg declPlan start failOut? keepEnvOnPass
      else
        let some baseEnv ← envRef.get | return .error (.infrastructure "environment already released")
        let mut included := declPlan.addresses.foldl (fun (s : Std.HashSet Address) a => s.insert a) {}
        for a in declPlan.addresses do
          for r in recursorRecords pSlim.setup.cx.index a do included := included.insert r
        let filteredRows := pSlim.parts.namedRows.filter fun row =>
          (pSlim.setup.store[row.addr]?).any (fun c => included.contains (owner row.addr c))
        let maxTasks := Nat.max 1 cfg.workers
        let nameRev ← if cfg.persist && maxTasks > 1 && filteredRows.size > 256 then
            unsafe Runtime.markPersistent pSlim.parts.nameRev
          else pure pSlim.parts.nameRev
        let backing := pSlim.parts.backing
        let mut namedMap := baseEnv.named
        if maxTasks == 1 || filteredRows.size ≤ 256 then
          for row in filteredRows do
            let named ← IO.ofExcept (row.materialize backing nameRev)
            namedMap := namedMap.insert row.name named
        else
          let chunkSize := Nat.max 256 ((filteredRows.size + maxTasks - 1) / maxTasks)
          let numChunks := (filteredRows.size + chunkSize - 1) / chunkSize
          let tasks := (Array.range numChunks).map fun c =>
            let lo := c * chunkSize
            let hi := Nat.min ((c + 1) * chunkSize) filteredRows.size
            Task.spawn fun _ => Id.run do
              let mut out : Except String (Array (Ix.Name × Ixon.Named)) :=
                .ok (Array.emptyWithCapacity (hi - lo))
              for i in [lo:hi] do
                match out with
                | .error _ => break
                | .ok acc =>
                  let row := filteredRows[i]!
                  match row.materialize backing nameRev with
                  | .ok n => out := .ok (acc.push (row.name, n))
                  | .error e => out := .error e
              return out
          for t in tasks do
            let entries ← IO.ofExcept t.get
            for (nm, entry) in entries do
              namedMap := namedMap.insert nm entry
        let env := { baseEnv with named := namedMap }
        let pre : Prelude .meta ← IO.ofExcept <| if pSlim.bound then do
            let pre ← readPrelude pSlim.setup.table pSlim.pre.records #[] pSlim.pre.blobs
            checkPreludeShape pre
            checkFallbackRecursors pre
            pure pre
          else preludeFor pSlim.setup.table
        let (cx, ev) := metaContext pSlim.setup (env.blobs[·]?) pSlim.setup.table pre pSlim.hints.lookup
        let display := displayTable env cx
        let nc : Ix.KernelDisplay.NameCx := ⟨env.names, Ix.KernelDisplay.metaTable env cx⟩
        let pMeta := { pSlim with parts := { pSlim.parts with env := baseEnv } }
        runMode pMeta cfg declPlan cx ev (fun k => Key.map (md := .meta) (md' := .anon) id k)
          (fun rd => (Ix.KernelDisplay.nameRead nc (withDisplay display rd)).1)
          (fun d => (nameTier nc d {}).1) (spellWith display) start failOut?
          (onPhaseADone := fun hasFailures => do
            if cfg.consumeInput && (!keepEnvOnPass || hasFailures) then
              envRef.set none)
    let runDeclarations : IO (Except DriverError CheckReport) := do
      if wholeFirst then
        match select pSlim.setup (pSlim.pre.records.map fun (a, c) => owner a c) savedInventory selection maxGroups with
        | .error e => return .error (targetError e)
        | .ok fullPlan => runDeclarationsWith fullPlan
      else
        runDeclarationsWith plan
    let checkWholeFromRef (selection : Selection) (maxGroups : Option Nat) :
        IO (Except DriverError (Option (ArtifactAdmission × Option Ix.HostAdmission.Statement × WholeCoverage × Option TierNotice))) := do
      let some env ← envRef.get | return .error (.infrastructure "environment already released")
      let p' := { pSlim with parts := { pSlim.parts with env } }
      match wholeEntry p' selection maxGroups with
      | .error e => return .error e
      | .ok false => return .ok none
      | .ok true =>
        if !p'.allowUserAxioms then
          let limits := p'.settings.limits
          let vc? ← vcRef.modifyGet fun x => (x, none)
          let (vcMap, vbMap) :
              Std.HashMap Address (Ix.KernelCheck.WholeFast.VerifiedConst limits) ×
              Std.HashMap Address Ix.KernelCheck.WholeFast.VerifiedBlob :=
            match vc? with
            | some ⟨lim, vc, vb⟩ =>
              match Ix.KernelCheck.WholeFast.limitsEq lim limits with
              | some ⟨h⟩ => h ▸ (vc, vb)
              | none => ({}, {})
            | none => ({}, {})
          match ← Ix.KernelCheck.WholeFast.certifyFastIO env limits p'.pins vcMap vbMap
              cfg.workers cfg.persist phaseLog with
          | .error e =>
            return .error (limitOr p'.settings (Ix.Cli.KernelLimits.hostLimitOf e) (.artifact (toString e)))
          | .ok res =>
            let tn : TierNotice := { axioms := res.tierAxioms, main := res.tierMain }
            return .ok (some (ArtifactAdmission.ofRun res.checked.run, some res.statement,
              WholeCoverage.ofFast res, some tn))
        else
          let res ← IO.lazyPure fun _ => checkWholeWithCoverage p' selection maxGroups
          return res.map (·.map fun (a, s, c) => (a, s, c, none))
    let run : IO (Except DriverError (CheckReport × Bool)) := do
      if wholeFirst then
        let wholeStart ← IO.monoMsNow
        let admitted ← checkWholeFromRef selection maxGroups
        let now ← IO.monoMsNow
        let artifactMs := now - wholeStart
        match admitted with
        | .ok (some (admission, statement?, coverage, tn?)) =>
          let some env ← envRef.get | return .error (.infrastructure "environment already released")
          let p' := { pSlim with parts := { pSlim.parts with env } }
          match wholeOnlyReport p' plan admission statement? coverage
              (wholeStart - start) artifactMs (now - start) (tn?.getD {}) cfg.workers with
          | .ok rep => return .ok (rep, tn?.isSome)
          | .error e => return .error e
        | .ok none =>
          match ← runDeclarations with
          | .error e => return .error e
          | .ok report =>
            return .ok ({ report with bound := pSlim.bound, roles := some (roleCounts pSlim report.rows) }, false)
        | .error wholeErr =>
          if let .declined _ := wholeErr then return .error wholeErr
          match ← runDeclarations with
          | .error e => return .error e
          | .ok report =>
            let report := { report with
              bound := pSlim.bound, roles := some (roleCounts pSlim report.rows) }
            if !report.failures.isEmpty then return .ok (report, false)
            return .error wholeErr
      else
        match ← runDeclarations with
        | .error e => return .error e
        | .ok report =>
          if !cfg.allowDeclined &&
              report.rows.any (fun r => Ix.Kernel.Host.limitOfText r.reason == some .levelBudget) then
            return .error (.declined (Ix.Kernel.Host.declineMessage pSlim.settings .levelBudget))
          let report := { report with
            bound := pSlim.bound, roles := if whole then some (roleCounts pSlim report.rows) else none }
          if !whole || cfg.allowDeclined || !report.failures.isEmpty then return .ok (report, false)
          let started ← IO.monoMsNow
          let admitted ← (checkWholeFromRef selection maxGroups)
          let elapsed := (← IO.monoMsNow) - started
          match admitted with
          | .error e => return .error e
          | .ok admission =>
            let tn? := admission.bind (·.2.2.2)
            return .ok ({ report with
              artifactAdmission := admission.map (·.1), hostStatement := admission.bind (·.2.1)
              artifactMs := elapsed, tier := tn?.getD {} }, tn?.isSome)
    let result ← if cfg.stackBytes != 0 then do
        Ix.Runtime.setLeanThreadStackSize (USize.ofNat cfg.stackBytes)
        IO.ofExcept (← IO.wait (← IO.asTask (prio := .dedicated) run))
      else run
    match result with
    | .error e => return .error e
    | .ok (report, hasTierNotice) =>
      if hasTierNotice || report.artifactAdmission.isNone || !pSlim.hasTier then return .ok report
      let some env ← envRef.get | return .error (.infrastructure "environment already released")
      match tierNotice env with
      | .error e => return .error (.infrastructure e)
      | .ok tier => return .ok { report with tier }
  catch e => return .error (.infrastructure e.toString)

def runMetaCheck (bytes : ByteArray) (cfg : CheckCfg) (selection : Selection)
    (maxGroups : Option Nat := none) (failOut? : Option IO.FS.Handle := none) : IO (Except DriverError CheckReport) := do
  match ← prepareInput bytes (stackBytes := cfg.stackBytes) with
  | .error e => return .error e | .ok p => runPrepared p cfg selection maxGroups failOut?

/-- First supplied setting wins; malformed values are usage errors. -/
def envNat (names : List String) (dflt : Nat) : IO (Except DriverError Nat) := do
  for name in names do
    if let some v ← IO.getEnv name then
      return match v.trimAscii.toString.toNat? with
        | some n => .ok n | none => .error (.usage s!"{name} requires a natural number")
  return .ok dflt

def defaultWorkers : IO Nat := do
  if let some n := (← IO.getEnv "LEAN_NUM_THREADS").bind (·.trimAscii.toString.toNat?) then return max 1 n
  match ← (IO.Process.output { cmd := "nproc" }).toBaseIO with
  | .ok out => if out.exitCode != 0 then return 8 else return (out.stdout.trimAscii.toString.toNat?).map (max 1) |>.getD 8
  | .error _ => return 8

/-- The run's configuration. `--workers` (or `IX_KERNEL_WORKERS`, through `settings`) is both the
requested worker count and, when given, the bound on the tasks of the entry's phase B; unset,
the request is `LEAN_NUM_THREADS` or the processor count and phase B is unbounded. -/
def checkConfig (p : Cli.Parsed) (settings : Ix.Kernel.Host.Resolved) : IO (Except DriverError CheckCfg) := do
  let workers ← match settings.limits.workers with | some n => pure n | none => defaultWorkers
  let progress ← envNat ["IX_KERNEL_CHECK_PROGRESS_MS", "IX_PROGRESS_MS"] 2000
  let slow ← envNat ["IX_KERNEL_CHECK_SLOW_MS"] 7000
  return do pure {
    workers, verbose := p.hasFlag "verbose", allowDeclined := p.hasFlag "allow-declined"
    perRecord := (p.flag? "per-const").isSome || (p.flag? "bench-out").isSome
    progressMs := ← progress, slowMs := ← slow, stackBytes := settings.limits.stackFor }

private def csvField (s : String) : String :=
  if s.any (fun c => c == ',' || c == '"')
  then "\"" ++ s.replace "\"" "\"\"" ++ "\""
  else s

/-- One CSV row per record, its first row when runs repeat it (the per-name
runs share support records). -/
private def writePerConstCsv (p : PreparedInput) (rows : Array Row) (outCsv : String) : IO Unit := do
  let mut named : Std.HashMap String String := {}
  for r in p.parts.namedRows do
    let key := toString r.addr
    if !named.contains key then
      named := named.insert key (toString r.name)
  let mut viaPrj : Std.HashMap String String := {}
  for (caddr, c) in p.setup.store do
    let blk? := match c.info with
      | .iPrj prj => some prj.block
      | .cPrj prj => some prj.block
      | .rPrj prj => some prj.block
      | .dPrj prj => some prj.block
      | _ => none
    let some blk := blk? | continue
    let key := toString blk
    if !viaPrj.contains key then
      if let some n := named[toString caddr]? then
        viaPrj := viaPrj.insert key n
  let mut out := "name,addr,consts,nanos,heartbeats,subst,whnf,def_eq,nat_arith,intern,cost\n"
  let mut written : Std.HashSet Address := {}
  for row in rows do
    if written.contains row.address then continue
    written := written.insert row.address
    let addr := toString row.address
    let name := match named[addr]? with
      | some n => n
      | none => match viaPrj[addr]? with
        | some n => n
        | none => s!"@{addr.take 16}"
    let nanos := (row.micros + row.readMicros) * 1000
    out := out ++ s!"{csvField name},{addr},1,{nanos},0,0,0,0,0,0,0\n"
  IO.FS.writeFile outCsv out

/-- A benchmark results row (`Ix.Benchmark.Results`) for one run. `constants`
is the number of records the run checked or read, whole-artifact or per name;
`throughput` is that count per second of `check-time`. `status` is the run's
exit status by name (`runStatus`). Whole-run time covers command entry through verdict.
Per-name runs share loaded input and measure each selected closure separately. -/
private def writeJsonReportRow (jsonPath key : String) (report : CheckReport)
    (wholeRequested : Bool) (allowDeclined : Bool := false)
    (wallMs : Nat := report.elapsedMs) : IO Unit := do
  let secs := wallMs.toFloat / 1000.0
  let tput := if wallMs > 0
    then report.records.toFloat * 1000.0 / wallMs.toFloat else 0.0
  let peakRss := (← statusKb "VmHWM:") * 1024
  let status := runStatus report wholeRequested allowDeclined
  Ix.Benchmark.Results.writeRow jsonPath key status
    [ ("constants", Lean.toJson report.records)
    , ("check-time", Ix.Benchmark.Results.jsonRound 3 secs)
    , ("input-time", Ix.Benchmark.Results.jsonRound 3 (report.inputMs.toFloat / 1000.0))
    , ("prepare-time", Ix.Benchmark.Results.jsonRound 3 (report.prepareMs.toFloat / 1000.0))
    , ("run-time", Ix.Benchmark.Results.jsonRound 3 (report.elapsedMs.toFloat / 1000.0))
    , ("throughput", Ix.Benchmark.Results.jsonRound 2 tput)
    , ("peak-rss", Lean.toJson peakRss) ]

/-- The command line, read once. -/
structure Options where
  path : String
  cfg : CheckCfg
  anon : Bool
  allowUserAxioms : Bool
  /-- Whether `--consts` or `--consts-file` was given (possibly empty). -/
  hasConsts : Bool
  only : Array String
  cap : Option Nat
  json? : Option String
  jsonName? : Option String
  perConst? : Option String
  failOut? : Option String
  hostOut? : Option String
  hostStore : Bool
  hostV2 : Bool := false
  /-- `--allow-custom-literal-support`: check an artifact whose binding puts a
  literal-support role elsewhere than the default role table (`bindingGate`),
  under `RolePins.trustAnchors` (`rolePins`), while still refusing moved `True`
  or `True.intro`. -/
  allowCustomLiteralSupport : Bool := false
  /-- Emit compact JSON summary to stdout (`--json`). -/
  stdoutJson : Bool := false
  /-- The kernel's limits (`--max-*`, `--level-budget`, `--workers`, `IX_KERNEL_*`). -/
  settings : Ix.Kernel.Host.Resolved

def Options.selection (o : Options) : Selection := if o.hasConsts then .only o.only else .all
def Options.wholeRequested (o : Options) : Bool := o.selection.isWhole && o.cap.isNone
def Options.hostRequested (o : Options) : Bool := o.hostOut?.isSome || o.hostStore || o.hostV2
/-- `--bench-out` with a selection: one full-closure run and row per selected name,
into this results file. -/
def Options.perName? (o : Options) : Option String := if o.hasConsts then o.json? else none

def parseOptions (p : Cli.Parsed) (path : String) : IO (Except DriverError Options) := do
  let settings ← match ← Ix.Cli.KernelLimits.resolveCli artifactLimits p with
    | .ok s => pure s | .error e => return .error (.usage s!"[check] {e}")
  let cfg ← match ← checkConfig p settings with | .ok c => pure c | .error e => return .error e
  if p.hasFlag "host-v1" && p.hasFlag "host-v2" then
    return .error (.usage "[check] --host-v1 and --host-v2 cannot be combined")
  let string (flag : String) := (p.flag? flag).map (·.as! String)
  let hostOut? := string "host-out"
  let hostStore := p.hasFlag "host-store"
  let hostV1 := p.hasFlag "host-v1"
  -- Default to IXHC v2 whenever a host receipt is requested (`--host-out` / `--host-store` / `--host-v2`),
  -- unless `--host-v1` explicitly opts into the legacy v1 receipt format.
  let hostV2 := (hostOut?.isSome || hostStore || p.hasFlag "host-v2") && !hostV1
  let o : Options := {
    path, cfg, anon := p.hasFlag "anon", allowUserAxioms := p.hasFlag "allow-user-axioms"
    hasConsts := (p.flag? "consts").isSome || (p.flag? "consts-file").isSome
    only := (← ConstsFile.gather p), cap := (p.flag? "max").map (·.as! Nat)
    json? := string "bench-out", jsonName? := string "bench-name", perConst? := string "per-const"
    failOut? := string "fail-out", hostOut?, hostStore
    hostV2
    allowCustomLiteralSupport := p.hasFlag "allow-custom-literal-support"
    stdoutJson := p.hasFlag "json"
    settings }
  if hostV1 && !o.hostOut?.isSome && !o.hostStore then
    return .error (.usage "[check] --host-v1 requires --host-out or --host-store")
  if o.hostRequested && (o.hasConsts || o.cap.isSome || o.cfg.allowDeclined) then
    return .error (.usage "[check] host statement output requires a complete bound artifact check")
  if o.perName?.isSome && o.failOut?.isSome then
    return .error (.usage "[check] --bench-out per-name rows and --fail-out cannot be combined")
  if o.perName?.isSome && o.only.isEmpty then
    return .error (.usage "[check] explicit selector is empty")
  return .ok o

/-- Print a refusal and record it in the fail-out file; its exit status. -/
def refuse (out : Option IO.FS.Handle) (e : DriverError) : IO UInt32 := do
  IO.eprintln s!"[check] {e.message}"
  if let some h := out then
    h.putStrLn s!"# {e.message.replace "\n" " | "}"
    if let .refused label _ := e then h.putStrLn (if label.startsWith "#" then (label.drop 1).toString else label)
    h.flush
  return e.exitCode

/-- The lines that list the user axioms a verdict is conditional on: each
axiom's address, with its names in meta mode. -/
def conditionalLines (p : PreparedInput) (scope : String) (axioms : Array Address) : Array String := Id.run do
  let mut names : Std.HashMap Address (Array String) := {}
  unless p.anon do
    for r in p.parts.namedRows do
      names := names.insert r.addr ((names.getD r.addr #[]).push (toString r.name))
  let mut lines := #[s!"[check] {scope}: CONDITIONAL on {axioms.size} user axioms:"]
  for a in axioms do
    lines := lines.push <| match names[a]? with
      | some ns => s!"[check]   {a} {" | ".intercalate ns.toList}"
      | none => s!"[check]   {a}"
  return lines

/-- One full-closure run per selected name, each written as its own results
row as soon as it finishes: keyed by the name, after `<json-name>/` when
`--json-name` is given. A name that resolves to no declaration, or whose run
refuses its input, is reported and the remaining names still run. The result
merges the runs, with the unresolved names and the refused ones. -/
def runPerName (o : Options) (p : PreparedInput) (json : String) :
    IO (Except DriverError (CheckReport × Array String × Array String)) := do
  -- anonymous runs also resolve Lean names, through the named inventory
  let index := candidateIndex p.inventory
  let namedIndex := if p.anon then
      candidateIndex (namedCandidates p.setup.store
        (p.parts.namedRows.map fun (r : Ixon.NamedRow) => (toString r.name, r.addr)))
    else index
  let key (name : String) := match o.jsonName? with | some stem => s!"{stem}/{name}" | none => name
  let mut merged : CheckReport := {
    targets := #[], execution := .pool o.cfg.workers, omitted := #[], records := 0
    inputMs := p.prepareMs, prepareMs := 0, elapsedMs := 0, subjectMicros := 0, supportMicros := 0
    readMicros := 0, bound := p.bound }
  let mut userAxioms : Std.HashSet Address := {}
  let mut unresolved : Array String := #[]
  let mut refused : Array String := #[]
  for name in o.only do
    let found : Except CheckLeanTargets.Error Candidate := match findIndexed index name with
      | .ok c => .ok c
      | .error e => if p.anon then findIndexed namedIndex name else .error e
    match found with
    | .error e =>
      IO.eprintln s!"[check] {name}: unresolved: {(targetError e).message}"
      unresolved := unresolved.push name
    | .ok c =>
      let single := { p with inventory := #[{ c with label := name, fileLabel := name }] }
      match ← runPrepared single o.cfg (.only #[name]) o.cap none with
      | .error (.refused label message) =>
        IO.eprintln s!"[check] {label}: {message}"
        Ix.Benchmark.Results.writeRow json (key name) "rejected" []
        refused := refused.push name
      | .error e => return .error e
      | .ok report =>
        writeJsonReportRow json (key name) report false o.cfg.allowDeclined
        userAxioms := report.userAxioms.foldl (·.insert ·) userAxioms
        merged := { merged with
          targets := merged.targets ++ report.targets, rows := merged.rows ++ report.rows
          execution := report.execution, records := merged.records + report.records
          prepareMs := merged.prepareMs + report.prepareMs, elapsedMs := merged.elapsedMs + report.elapsedMs
          subjectMicros := merged.subjectMicros + report.subjectMicros
          supportMicros := merged.supportMicros + report.supportMicros
          readMicros := merged.readMicros + report.readMicros }
  return .ok ({ merged with userAxioms := userAxioms.toArray.qsort (compare · · == .lt) }, unresolved, refused)

/-- Report a completed run: the fail-out total, the per-record CSV, the role
and whole-artifact verdict lines (or the coverage notice), the host statement,
the summary and machine row, and the whole-run results row. -/
def emitReport (o : Options) (p : PreparedInput) (report : CheckReport) (out : Option IO.FS.Handle)
    (wallMs : Nat) (v2? : Option ByteArray := none) : IO Unit := do
  if let some h := out then h.putStrLn s!"\n# total failures: {report.failures.size}"; h.flush
  if let some csv := o.perConst? then writePerConstCsv p report.rows csv
  let exitCode := runExit report o.wholeRequested o.hostRequested o.cfg.allowDeclined
  let mut hostAddr? : Option Address := none
  if exitCode == 0 then
    if let some statement := report.hostStatement then
      let hostBytes ← match v2? with
        | some bytes => pure bytes
        | none =>
          if o.hostV2 then throw (IO.userError "missing v2 statement")
          IO.ofExcept statement.bytes
      let address := Address.admissionHash hostBytes
      hostAddr? := some address
      if let some output := o.hostOut? then
        Ix.Cli.Options.writeAtomic output hostBytes
      if o.hostStore then
        let stored ← StoreIO.toIO (Store.write hostBytes)
        unless stored == address do throw (IO.userError "stored host statement address differs")
  if o.stdoutJson then
    let statusStr := runStatus report o.wholeRequested o.cfg.allowDeclined
    IO.println (Lean.Json.mkObj [
      ("status", Lean.Json.str statusStr),
      ("passed", Lean.toJson report.passed),
      ("failed", Lean.toJson report.failures.size),
      ("targets", Lean.toJson report.targetsCovered),
      ("typed", Lean.toJson report.typed),
      ("inert", Lean.toJson report.inert),
      ("records", Lean.toJson report.records),
      ("admitted", Lean.Json.bool report.artifactAdmission.isSome),
      ("hostStatement", match hostAddr? with | some a => Lean.Json.str (toString a) | none => Lean.Json.null),
      ("wallMs", Lean.toJson wallMs)
    ]).compress
  else
    if let some (admitted, refused) := report.roles then
      IO.println s!"[check] bound roles: {admitted} admitted, {refused} refused"
    match report.artifactAdmission with
    | some (.logical records) =>
      IO.println s!"[check] whole artifact: logical entry accepted all {records} records ({report.artifactMs}ms)"
    | some (.tiered records typed) =>
      IO.println s!"[check] whole artifact: logical entry and typing tier accepted all {records} records; {typed} tier constants typed only ({report.artifactMs}ms)"
    | some (.conditional records typed axioms) =>
      for line in conditionalLines p "whole artifact" axioms do IO.println line
      let entry := match typed with
        | some n => s!"conditional logical entry and typing tier ({n} tier constants typed only)"
        | none => "conditional logical entry"
      IO.println s!"[check] {entry}: {records} records checked with these axioms admitted; \
uncertified, no host statement ({report.artifactMs}ms)"
    | none =>
      if report.failures.isEmpty && !report.userAxioms.isEmpty then
        for line in conditionalLines p "selected checking" report.userAxioms do IO.println line
      if let some notice := coverageNotice report o.wholeRequested o.cfg.allowDeclined then IO.println notice
    report.tier.print "[check]"
    if let some address := hostAddr? then
      IO.println s!"[check] host admission statement: {address}"
    else if o.hostRequested && report.failures.isEmpty then
      if report.tier.active then
        IO.eprintln "[check] host statement output suppressed: run exited with tier notice (tier axiom or main in typing tier)"
      else
        let axioms := report.conditionalOn
        IO.eprintln <| if axioms.isEmpty then
            "[check] host statement output requires a complete bound artifact check"
          else s!"[check] host statement output requires an unconditional whole-artifact \
admission: this run is CONDITIONAL on {axioms.size} user axioms and issues no host statement"
    if report.inert > 0 then
      let inertLabels := (report.targets.filter (·.outcome == "inert")).map (·.target.label)
      IO.println s!"[check] tolerated inert declarations (not installed; any use declines): \
{report.inert} ({", ".intercalate inertLabels.toList})"
    let inertNote := if report.inert > 0 then s!", {report.inert} inert/not installed" else ""
    let scope := if report.artifactAdmission.isNone then " (uncertified per-record verdict)" else ""
    IO.println s!"[check] {report.passed}/{report.targetsCovered} subjects passed ({report.typed} typed only{inertNote}), {report.records} checked/read records{scope}"
    IO.println s!"[check] authenticated input {report.inputMs}ms; run preparation {report.prepareMs}ms; selected checker {report.subjectMicros / 1000}ms; support checker {report.supportMicros / 1000}ms; reading {report.readMicros / 1000}ms; run {report.elapsedMs}ms"
    IO.println s!"##check## {wallMs} {report.passed} {report.failures.size} {report.targetsCovered}"
  if let some json := o.json? then
    writeJsonReportRow json (o.jsonName?.getD "env") report o.wholeRequested o.cfg.allowDeclined wallMs

/-- Fast process exit via POSIX `_exit` (skipping multi-hundred-millisecond
allocator/runtime teardown once all outputs have been flushed and workers have
joined). Falls back to `std::process::exit` when `SIGPROF_OUT` is set. -/
@[extern "rs_fast_exit"]
private opaque fastExitRaw (code : UInt32) : IO Unit

/-- Direct exact-size (and parallel `pread` for large files) binary file reader
into a single Lean `ByteArray`, avoiding single-threaded page-faulting and buffer
reallocation on large `.ixe` bundles. -/
@[extern "rs_read_file_fast"]
private opaque readFileFastRaw (path : @& String) (workers : UInt32) : IO ByteArray

/-- Lightweight whole-artifact index built directly from `splitVcMap` (~6ms)
without copying 104k entries into a new `RecordStore`, sorting 104k addresses,
computing a duplicate 312ms `postorder`, or building `fastKeysOf` / `Hints`.
Computes the exact same `roles`, `recIndex`, and canonical projection addresses
as `CheckIxeStep.setup` for `selectAndBindRowsFast` and `wholeOnlyReportFast`. -/
private structure LightweightWholeSetup where
  lookStore : Address → Option Ixon.Constant
  look : Address → Option Ixon.Constant
  blobs : Address → Option ByteArray
  storeSize : Nat
  roles : Bindings .anon
  recIndex : RecIndex
  projMap : Std.HashMap (ConstRef Address) Address

private def lightweightWholeSetup {limits : Admission.Limits}
    (splitVcMap : Std.HashMap Address (Ix.KernelCheck.WholeFast.VerifiedConst limits))
    (envBlobs : Std.HashMap Address ByteArray)
    (table : Ix.Kernel.RoleTable) (pre : Prelude .anon) : LightweightWholeSetup := Id.run do
  let mut added : Array (Address × Ixon.Constant) := #[]
  let mut addedMap : Std.HashMap Address Ixon.Constant := {}
  for (a, c) in pre.records do
    unless splitVcMap.contains a || addedMap.contains a do
      added := added.push (a, c)
      addedMap := addedMap.insert a c
  let mut evMap : Std.HashMap Address Ixon.Constant := {}
  for (a, c) in pre.evidence do
    unless splitVcMap.contains a || addedMap.contains a do
      evMap := evMap.insert a c
  let lookStore (a : Address) : Option Ixon.Constant :=
    match splitVcMap[a]? with
    | some vc => some vc.const
    | none => if addedMap.isEmpty then none else addedMap[a]?
  let look (a : Address) : Option Ixon.Constant :=
    match lookStore a with
    | some c => some c
    | none => if evMap.isEmpty then none else evMap[a]?
  let blobs (a : Address) : Option ByteArray :=
    envBlobs[a]? <|> (pre.blobs.find? (·.1 == a)).map (·.2)
  let mut recRecords : Array (Address × Ixon.Constant) := Array.emptyWithCapacity 1024
  let mut projMap : Std.HashMap (ConstRef Address) Address := Std.HashMap.emptyWithCapacity 16384
  for (a, vc) in splitVcMap do
    let c := vc.const
    if !(recursorMembers c).isEmpty then
      recRecords := recRecords.push (a, c)
    match c.info with
    | .iPrj _ | .cPrj _ | .rPrj _ | .dPrj _ =>
      if let some r := resolveSource look a c then
        match projMap[r]? with
        | none => projMap := projMap.insert r a
        | some old =>
          if Ixon.addrLt a old then
            projMap := projMap.insert r a
    | _ => pure ()
  recRecords := recRecords.qsort fun x y => Ixon.addrLt x.1 y.1
  for (a, c) in added do
    if !(recursorMembers c).isEmpty then
      recRecords := recRecords.push (a, c)
    match c.info with
    | .iPrj _ | .cPrj _ | .rPrj _ | .dPrj _ =>
      if let some r := resolveSource look a c then
        unless projMap.contains r do
          projMap := projMap.insert r a
    | _ => pure ()
  let roles := bindingsOf look table
  let recIndex := buildIndex look recRecords
  return {
    lookStore, look, blobs,
    storeSize := splitVcMap.size + addedMap.size,
    roles, recIndex, projMap
  }

/-- Compact bound subject row avoiding 122k `toString r.name` allocations and
122k-string `qsort` on the accepted whole-artifact fast path. -/
private structure FastBoundRow where
  rowIdx : Nat
  key : Key .anon
  producer : Address
  isTier : Bool

/-- Pure live-value anchor called AFTER `fastExitRaw` so Lean's RC insertion keeps
large heap graphs alive past `_exit` without `IO.mkRef` or `lean_mark_mt`. -/
@[noinline] private def keepLiveAfterExit
    (items : @& Array Ix.KernelCheck.WholeFast.KeepItem)
    (rows : @& Array FastBoundRow := #[])
    (lite? : @& Option LightweightWholeSetup := none) : IO Unit :=
  if items.size == 0x7fffffff || rows.size == 0x7fffffff || (lite?.isSome && items.size == 0x7ffffffe) then
    IO.eprintln ""
  else pure ()

/-- Flush outputs and immediately exit the process when running as a CLI command,
skipping multi-second heap teardown after all worker tasks have joined and all
output files have been written. -/
private def finishCheckExit (out : Option IO.FS.Handle) (fastExit : Bool) (code : UInt32)
    (keep : Array Ix.KernelCheck.WholeFast.KeepItem := #[])
    (keepRows : Array FastBoundRow := #[])
    (keepLite? : Option LightweightWholeSetup := none) :
    IO UInt32 := do
  if fastExit then
    if let some h := out then h.flush
    (← IO.getStdout).flush
    (← IO.getStderr).flush
    fastExitRaw code
    keepLiveAfterExit keep keepRows keepLite?
    IO.Process.exit code.toUInt8
  return code

private def pickMinTargetErr (cur : Option (String × CheckLeanTargets.Error))
    (lbl : String) (err : CheckLeanTargets.Error) : Option (String × CheckLeanTargets.Error) :=
  match cur with
  | none => some (lbl, err)
  | some (prevLbl, _) => if lbl < prevLbl then some (lbl, err) else cur

/-- Directly bind non-container §5 `namedRows` in parallel without calling
`toString` on 122k names or sorting 122k strings, while computing the exact
distinct producer count and preserving lexicographically-first error order. -/
private def selectAndBindRowsFast (lite : LightweightWholeSetup)
    (namedRows : Array Ixon.NamedRow) (workers : Nat) :
    Except CheckLeanTargets.Error (Array FastBoundRow × Nat) := Id.run do
  let n := namedRows.size
  let numShards : Nat := 8
  let bindRange (lo hi : Nat) :
      Array FastBoundRow × Array (Array Address) × Option (String × CheckLeanTargets.Error) := Id.run do
    let mut rows : Array FastBoundRow := Array.emptyWithCapacity (hi - lo)
    let mut shards : Array (Array Address) :=
      Array.replicate numShards (Array.emptyWithCapacity ((hi - lo) / numShards + 8))
    let mut err : Option (String × CheckLeanTargets.Error) := none
    for i in [lo:hi] do
      if h : i < namedRows.size then
        let r := namedRows[i]
        match lite.lookStore r.addr with
        | none =>
          let lbl := toString r.name
          err := pickMinTargetErr err lbl (.input lbl (.malformed "selected record is missing"))
        | some source =>
          match source.info with
          | .muts _ => pure () -- physical block container: not a declaration subject
          | _ =>
            match resolveSource lite.look r.addr source with
            | none =>
              let lbl := toString r.name
              err := pickMinTargetErr err lbl
                (.input lbl (.malformed "selected projection has invalid tables, owner, kind, or position"))
            | some reference =>
              let key : Key .anon := match lite.roles.names[reference]? with
                | some k => k
                | none =>
                  let canonAddr := match source.info with
                    | .iPrj _ | .cPrj _ | .rPrj _ | .dPrj _ => (lite.projMap[reference]?).getD r.addr
                    | _ => r.addr
                  .id canonAddr
              let mut producer := reference.block
              let mut prodErr : Option CheckLeanTargets.Error := none
              if let .member block idx := reference then
                match lite.look block with
                | none =>
                  let lbl := toString r.name
                  prodErr := some (.input lbl (.malformed "selected declaration's owner is missing"))
                | some ownerC =>
                  if (recursorMembers ownerC).any (·.1 == idx) then
                    match lite.recIndex.recs[reference]? with
                    | none =>
                      let lbl := toString r.name
                      prodErr := some (.input lbl (.declined "selected recursor has no indexed inductive producer"))
                    | some entry => producer := entry.block
              match prodErr with
              | some e =>
                let lbl := toString r.name
                err := pickMinTargetErr err lbl e
              | none =>
                match lite.lookStore producer with
                | none =>
                  let lbl := toString r.name
                  err := pickMinTargetErr err lbl
                    (.input lbl (.malformed "selected producer is absent from the check order"))
                | some prodC =>
                  let isTier := Ix.Kernel.Admission.isTierInfo prodC.info
                  rows := rows.push { rowIdx := i, key, producer, isTier }
                  let s := (hash producer).toNat &&& 7
                  shards := shards.modify s (·.push producer)
    return (rows, shards, err)
  let maxTasks := Nat.max 1 workers
  if maxTasks == 1 || n ≤ 512 then
    let (rows, shards, err?) := bindRange 0 n
    if let some (_, e) := err? then return .error e
    if rows.isEmpty then return .error (.selector "no declaration subjects selected")
    let mut prodCount : Nat := 0
    for s in [0:numShards] do
      let sh := shards[s]!
      let mut seen : Std.HashSet Address := Std.HashSet.emptyWithCapacity sh.size
      for a in sh do seen := seen.insert a
      prodCount := prodCount + seen.size
    return .ok (rows, prodCount)
  else
    let cs := Nat.max 512 ((n + maxTasks - 1) / maxTasks)
    let nc := (n + cs - 1) / cs
    let tasks := (Array.range nc).map fun c =>
      let lo := c * cs
      let hi := Nat.min n (lo + cs)
      Task.spawn fun _ => bindRange lo hi
    let mut totalRows : Nat := 0
    let mut chunkRows : Array (Array FastBoundRow) := Array.emptyWithCapacity nc
    let mut chunkShards : Array (Array (Array Address)) := Array.emptyWithCapacity nc
    let mut minErr : Option (String × CheckLeanTargets.Error) := none
    for t in tasks do
      let (rs, sh, err?) := t.get
      if let some (lbl, e) := err? then
        minErr := pickMinTargetErr minErr lbl e
      totalRows := totalRows + rs.size
      chunkRows := chunkRows.push rs
      chunkShards := chunkShards.push sh
    if let some (_, e) := minErr then return .error e
    if totalRows == 0 then return .error (.selector "no declaration subjects selected")
    let shardTasks := (Array.range numShards).map fun s =>
      Task.spawn fun _ => Id.run do
        let mut cap : Nat := 0
        for ch in chunkShards do cap := cap + ch[s]!.size
        let mut seen : Std.HashSet Address := Std.HashSet.emptyWithCapacity cap
        for ch in chunkShards do
          for a in ch[s]! do seen := seen.insert a
        return seen.size
    let mut allRows : Array FastBoundRow := Array.emptyWithCapacity totalRows
    for rs in chunkRows do
      allRows := allRows ++ rs
    let mut prodCount : Nat := 0
    for t in shardTasks do
      prodCount := prodCount + t.get
    return .ok (allRows, prodCount)

private def inertEmittedByLite (lite : LightweightWholeSetup) (producer : Address)
    (key : Key .anon) : Bool :=
  if isInertKey key then
    let cx : Ctx .anon :=
      { store := lite.look, blob := lite.blobs, roles := lite.roles, index := lite.recIndex,
        reconstruct := Ix.Kernel.Admission.projectionAddress Address.blake3 lite.look }
    match lite.lookStore producer with
    | some c =>
      match readRecord cx {} producer c with
      | .ok rd => (rd.decls.toList.flatMap Benchmarks.Kernel.CheckIxeMeta.declaredKeys).contains key
      | .error _ => false
    | none => false
  else false

/-- Zero-`Target`-allocation parallel whole-artifact coverage verifier & report
builder for the fast overlapped/lightweight path. Strips `fe.env` before
spawning worker tasks so `Task.spawn` never traverses the 98k-cons environment
list, only formats `toString` for inert or failing subjects (sorting inert
labels identically to `namedCandidates.qsort`), and populates `fastSummary?` so
`emitReport` reads summary counts in O(1) without allocating/filtering 122k
identical dummy `TargetResult`s. -/
private def wholeOnlyReportFast (lite : LightweightWholeSetup)
    (namedRows : Array Ixon.NamedRow) (boundRows : Array FastBoundRow)
    (tableBoundSize inputMs : Nat) (admission : ArtifactAdmission)
    (statement? : Option Ix.HostAdmission.Statement) (coverage : WholeCoverage)
    (prepareMs artifactMs elapsedMs : Nat) (tier : TierNotice := {})
    (workers : Nat := 1) :
    Except DriverError CheckReport := do
  if boundRows.isEmpty then
    throw (targetError (.coverage "" "no selected declaration subjects"))
  let tierKeys := coverage.tierKeys
  -- View with empty `env` so `Task.spawn` never calls `lean_mark_mt` on the 98k-cons `fe.env` list.
  let feView? : Option (FEnv .anon) := coverage.fe?.map fun fe => { fe with env := Ix.Kernel.Env.empty }
  let logicalHas := coverage.logicalHas
  let noteErr (cur : Option (String × String)) (lbl msg : String) : Option (String × String) :=
    match cur with
    | none => some (lbl, msg)
    | some (prev, _) => if lbl < prev then some (lbl, msg) else cur
  let n := boundRows.size
  let maxTasks := Nat.min 32 (Nat.max 1 workers)
  let (acceptCount, typedCount, missingIdxs) : Nat × Nat × Array Nat :=
    match feView? with
    | some feView =>
      -- Zero-capture worker loop: never captures `namedRows`, `lite`, or `logicalHas`,
      -- avoiding `lean_mark_mt` across 122k `Ix.Name`s when spawning report workers!
      let scanPar (fe : FEnv .anon) (tKeys : Std.HashSet (Key .anon))
          (rows : Array FastBoundRow) (lo hi : Nat) : Nat × Nat × Array Nat := Id.run do
        let mut accA : Nat := 0
        let mut accT : Nat := 0
        let mut miss : Array Nat := #[]
        for i in [lo:hi] do
          if h : i < rows.size then
            let row := rows[i]
            if row.isTier then
              if tKeys.contains row.key then accT := accT + 1
              else miss := miss.push i
            else
              if (fe.find? row.key).isSome then accA := accA + 1
              else miss := miss.push i
        return (accA, accT, miss)
      if maxTasks ≤ 1 || n ≤ 2048 then
        scanPar feView tierKeys boundRows 0 n
      else Id.run do
        let cs := Nat.max 1024 ((n + maxTasks - 1) / maxTasks)
        let nc := (n + cs - 1) / cs
        let tasks := (Array.range nc).map fun c =>
          let lo := c * cs
          let hi := Nat.min n (lo + cs)
          Task.spawn fun _ => scanPar feView tierKeys boundRows lo hi
        let mut accA : Nat := 0
        let mut accT : Nat := 0
        let mut accM : Array Nat := #[]
        for t in tasks do
          let (a, ty, ms) := t.get
          accA := accA + a
          accT := accT + ty
          if !ms.isEmpty then accM := accM ++ ms
        return (accA, accT, accM)
    | none => Id.run do
      let mut accA : Nat := 0
      let mut accT : Nat := 0
      let mut miss : Array Nat := #[]
      for i in [0:n] do
        if h : i < boundRows.size then
          let row := boundRows[i]
          if row.isTier then
            if tierKeys.contains row.key then accT := accT + 1
            else miss := miss.push i
          else
            if logicalHas row.key then accA := accA + 1
            else miss := miss.push i
      return (accA, accT, miss)
  let mut inertLabels : Array String := #[]
  let mut covErr : Option (String × String) := none
  for i in missingIdxs do
    if h : i < boundRows.size then
      let row := boundRows[i]
      if row.isTier then
        let lbl := toString namedRows[row.rowIdx]!.name
        covErr := noteErr covErr lbl "selected key was not emitted by its actual producer"
      else if inertEmittedByLite lite row.producer row.key then
        inertLabels := inertLabels.push (toString namedRows[row.rowIdx]!.name)
      else
        let lbl := toString namedRows[row.rowIdx]!.name
        covErr := noteErr covErr lbl "selected key was not emitted by its actual producer"
  if let some (lbl, msg) := covErr then
    throw (targetError (.coverage lbl msg))
  let inertSorted := inertLabels.qsort (· < ·)
  let dummyAddr : Address := ⟨ByteArray.empty⟩
  let mkDummyTarget (lbl : String) : Target :=
    { label := lbl, fileLabel := lbl, address := dummyAddr,
      reference := .member dummyAddr 0, key := .id dummyAddr, producer := dummyAddr }
  let mut targets : Array TargetResult := Array.emptyWithCapacity inertSorted.size
  for lbl in inertSorted do
    targets := targets.push
      { target := mkDummyTarget lbl, outcome := "inert", reason := "tolerated (not installed)", micros := 0 }
  let totalCovered := acceptCount + typedCount + inertSorted.size
  let records := match admission with
    | .logical n | .tiered n _ | .conditional n _ _ => n
  let userAxioms := match admission with
    | .conditional _ _ axioms => axioms
    | _ => #[]
  return {
    targets, rows := #[], execution := .serial, omitted := #[], records,
    inputMs, prepareMs, elapsedMs,
    subjectMicros := 0, supportMicros := 0, readMicros := 0,
    bound := true, roles := some (tableBoundSize, 0),
    userAxioms, artifactAdmission := some admission, hostStatement := statement?,
    artifactMs, tier,
    fastSummary? := some (totalCovered, totalCovered, typedCount, inertSorted.size)
  }

/-- Overlapped/lightweight meta-mode whole-artifact CLI fast path (`workers ≥ 1`):
verifies Header + §1 + §2 + §3 + §4/§5 framing + §6 + §7 + Merkle + EOF in one
pass, avoids duplicate `CheckIxeStep.setup` / `namedCandidates` string sorting /
unused §4/§5 HashMaps, runs `WholeFast.certifyFastIO` concurrently with full
§4/§5 + role-binding + lightweight selection when `workers > 1` (and inline with
`persist := false` on `workers == 1`), and joins §4/§5 + `roleBindingErrorOfRows`
fail-closed before printing `bindingGate` or emitting any verdict/statement. -/
private def runOptionsOverlapped (o : Options) (bytes : ByteArray) (started : Nat)
    (out : Option IO.FS.Handle) (fastExit : Bool := false) : IO (Option UInt32) := do
  let phaseLog := (← IO.getEnv "IX_KERNEL_CHECK_PHASE_LOG").isSome
  let isPar := o.cfg.workers > 1
  let tPrep0 ← IO.monoMsNow
  if o.cfg.stackBytes != 0 then Ix.Runtime.setLeanThreadStackSize (USize.ofNat o.cfg.stackBytes)
  let split ← match ← Ix.KernelCheck.FastLoad.loadVerifiedSplit bytes o.settings.limits
      o.cfg.workers (persistTables := isPar) phaseLog with
    | .ok s => pure s
    | .error e =>
      return some (← refuse out (limitOr o.settings (Ix.Cli.KernelLimits.loaderLimitOf e) (.infrastructure e)))
  let awaitMeta : IO (Except DriverError Ix.KernelCheck.FastLoad.FastMeta) := do
    match ← IO.ofExcept (← IO.wait split.metaTask) with
    | .ok (fm, _) => return .ok fm
    | .error e =>
      return .error (limitOr o.settings (Ix.Cli.KernelLimits.loaderLimitOf e) (.infrastructure e))
  let some raw := split.env.roleBinding | do
    -- Unbound artifact: finish awaiting §4/§5 and let standard `runOptions` handle it.
    let _ ← awaitMeta
    return none
  if !split.env.assumptions.isEmpty then
    let _ ← awaitMeta
    return none
  let tPrefix0 ← IO.monoMsNow
  -- Validate preflight, binding, const issues, prelude, bindingGate, and pins on the
  -- prefix using ONLY the ~120 bound/evidence records from `split.vcMap` (no 104k
  -- `store`/`skeleton` build on the critical path!).
  let prefixCheck : Except DriverError (Ix.Kernel.RoleTable × Prelude .anon × BindingComparison) := do
    checkEnvPreflight o.settings split.env
    let table ← match Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨raw.address, raw.bytes⟩ with
      | .error e => throw (.artifact (toString (Ix.RoleBinding.Artifact.Error.binding e)))
      | .ok t => pure t
    if let some issue := split.constIssue then throw (issueToDriverError o.settings issue)
    let lookupConst (a : Address) : Option Ixon.Constant :=
      match split.vcMap[a]? with
      | some vc => some vc.const
      | none => (split.env.consts[a]?).bind (·.get?)
    let mut tinyStore : RecordStore := Std.HashMap.emptyWithCapacity (table.bound.size * 2 + 16)
    let addWithOwner (s : RecordStore) (a : Address) : RecordStore :=
      match lookupConst a with
      | some c =>
        let s := s.insert a c
        let own := owner a c
        if own != a then
          match lookupConst own with
          | some oc => s.insert own oc
          | none => s
        else s
      | none => s
    for (_, addr) in table.bound do
      tinyStore := addWithOwner tinyStore addr
    for (_, entries) in table.evidence do
      for entry in entries do
        if let .proof addr := entry then
          tinyStore := addWithOwner tinyStore addr
    if let .error e := Ix.RoleBinding.Artifact.checkBindings table tinyStore then
      throw (.artifact (toString e))
    let preRecords ← match Ix.RoleBinding.preludeRecords table lookupConst Ix.Kernel.preludeShape with
      | .ok rs => pure rs
      | .error e => throw (.artifact (toString (Ix.RoleBinding.Artifact.Error.prelude e)))
    let blobsList := split.env.blobs.toList
    let pre ← match readPrelude table preRecords #[] blobsList with
      | .ok p => pure p
      | .error e => throw (.artifact (toString (Ix.RoleBinding.Artifact.Error.prelude e)))
    if let .error e := checkPreludeShape pre then
      throw (.artifact (toString (Ix.RoleBinding.Artifact.Error.prelude e)))
    if let .error e := checkFallbackRecursors pre then
      throw (.artifact (toString (Ix.RoleBinding.Artifact.Error.prelude e)))
    if let .error e := Ix.RoleBinding.Artifact.checkPreludePinned table preRecords then
      throw (.artifact (toString e))
    let comparison ← match compareBinding (some raw.address) table with
      | .ok c => pure c
      | .error e => throw (.infrastructure e)
    pure (table, pre, comparison)
  let (table, pre, comparison) ← match prefixCheck with
    | .error e =>
      if let .error me ← awaitMeta then return some (← refuse out me)
      return some (← refuse out e)
    | .ok x => pure x
  let (gateLines, gateRes) := bindingGatePure comparison "[check]" o.allowCustomLiteralSupport
  let pins := rolePins o.allowCustomLiteralSupport
  let pinsRes := (Ix.Kernel.Admission.admitPinnedRoles pins table).mapError
    fun e => DriverError.artifact s!"artifact: {e}"
  if !gateRes.isOk || !pinsRes.isOk then
    -- Preserve exact error priority: §4/§5 loader error > roleBindingErrorOfRows > bindingGate > admitPins.
    let fm ← match ← awaitMeta with
      | .ok f => pure f
      | .error e => return some (← refuse out e)
    if !fm.namedRows.isEmpty then
      if let some e := Ix.RoleBinding.Compile.roleBindingErrorOfRows split.env fm.namedRows fm.rowIdx o.cfg.workers (namesHashSorted := true) then
        return some (← refuse out (.artifact s!"artifact: role binding: {e}"))
    printBindingLines gateLines o.stdoutJson
    if let .error e := gateRes then return some (← refuse out e)
    if let .error e := pinsRes then return some (← refuse out e)
    return none
  let tWhole0 ← IO.monoMsNow
  let inputMs := tWhole0 - tPrep0
  let splitEnv := split.env
  let splitVcMap := split.vcMap
  let splitVbMap := split.vbMap
  let splitHasTier := split.hasTier
  let splitPreSorted := split.preSorted
  let splitLitMasks : Ix.KernelCheck.WholeFast.PreLitMasks o.settings.limits splitVcMap :=
    { addrs := split.litMasks.addrs, masks := split.litMasks.masks,
      hSz := split.litMasks.hSz, hSound := split.litMasks.hSound }
  if isPar then
    -- Mark `table` and `pre` persistent single-threaded BEFORE spawning `prepTask`
    -- and `certifyFastIO`. `splitEnv`/`splitVcMap`/`splitVbMap` are already
    -- persistent from `loadVerifiedSplit`.
    let _ ← unsafe Runtime.markPersistent table
    let _ ← unsafe Runtime.markPersistent pre
  let tMarkP1 ← IO.monoMsNow
  if phaseLog then
    IO.eprintln s!"[overlap] readBin={tPrep0 - started}ms loadSplit={tPrefix0 - tPrep0}ms prefixCheck={tWhole0 - tPrefix0}ms markP(pre)={tMarkP1 - tWhole0}ms"
  let runPrep : IO (Except DriverError (Array Ixon.NamedRow × LightweightWholeSetup × Except CheckLeanTargets.Error (Array FastBoundRow × Nat) × Nat)) := do
    let tp0 ← IO.monoMsNow
    let fm ← match ← awaitMeta with
      | .ok f => pure f
      | .error e => return Except.error e
    let tpMeta ← IO.monoMsNow
    if !fm.namedRows.isEmpty then
      if let some e := Ix.RoleBinding.Compile.roleBindingErrorOfRows splitEnv fm.namedRows fm.rowIdx o.cfg.workers (namesHashSorted := true) then
        return Except.error (.artifact s!"artifact: role binding: {e}")
    let tpRb ← IO.monoMsNow
    let lite := lightweightWholeSetup splitVcMap splitEnv.blobs table pre
    let tpSetup ← IO.monoMsNow
    let selWorkers := if isPar then Nat.min 4 (Nat.max 1 (o.cfg.workers / 4)) else 1
    if isPar && selWorkers > 1 then
      let _ ← unsafe Runtime.markPersistent lite
      let _ ← unsafe Runtime.markPersistent fm.namedRows
    let selRes := selectAndBindRowsFast lite fm.namedRows selWorkers
    if isPar then
      if let .ok (br, _) := selRes then
        let _ ← unsafe Runtime.markPersistent br
    let tpSel ← IO.monoMsNow
    if phaseLog then
      IO.eprintln s!"[overlap]   prepTask detail: meta={tpMeta - tp0}ms roleBind={tpRb - tpMeta}ms liteSetup={tpSetup - tpRb}ms bindSel={tpSel - tpSetup}ms"
    let doneMs ← IO.monoMsNow
    return Except.ok (fm.namedRows, lite, selRes, doneMs)
  let (namedRows, lite, selRes, prepDoneMs, certifyRes, tWhole1) ←
    if isPar then do
      -- Chain §4/§5 completion + roleBinding + lightweight setup/selection concurrently
      -- with `certifyFastIO`!
      let prepTask ← IO.asTask (prio := .dedicated) runPrep
      let tCertStart ← IO.monoMsNow
      let certifyRes ← Ix.KernelCheck.WholeFast.certifyFastIO splitEnv o.settings.limits pins
        splitVcMap splitVbMap o.cfg.workers (persist := true) phaseLog (some splitPreSorted) (some splitLitMasks)
      let tWhole1 ← IO.monoMsNow
      if phaseLog then
        IO.eprintln s!"[overlap] certifyFastIO={tWhole1 - tCertStart}ms"
      -- Fail-closed join of §4/§5 + roleBinding + setup BEFORE printing anything!
      let (nr, lt, sr, dm) ← match ← IO.ofExcept (← IO.wait prepTask) with
        | .ok x => pure x
        | .error e => return some (← finishCheckExit out fastExit (← refuse out e))
      let tJoin ← IO.monoMsNow
      if phaseLog then
        IO.eprintln s!"[overlap] prepTaskDur={dm - tWhole0}ms prepJoinWait={tJoin - tWhole1}ms"
      pure (nr, lt, sr, dm, certifyRes, tWhole1)
    else do
      -- Single-threaded (`--workers 1`): run lightweight prep inline (fail-fast on
      -- §4/§5 or role-binding error without spawning any threads) then `certifyFastIO`.
      let (nr, lt, sr, dm) ← match ← runPrep with
        | .ok x => pure x
        | .error e => return some (← finishCheckExit out fastExit (← refuse out e))
      let tCertStart ← IO.monoMsNow
      let certifyRes ← Ix.KernelCheck.WholeFast.certifyFastIO splitEnv o.settings.limits pins
        splitVcMap splitVbMap 1 (persist := false) phaseLog (some splitPreSorted) (some splitLitMasks)
      let tWhole1 ← IO.monoMsNow
      if phaseLog then
        IO.eprintln s!"[overlap] certifyFastIO={tWhole1 - tCertStart}ms prepDur={dm - tWhole0}ms"
      pure (nr, lt, sr, dm, certifyRes, tWhole1)
  let _ := prepDoneMs
  let artifactMs := tWhole1 - tWhole0
  -- §4/§5 and role-binding passed: print buffered bindingGate lines now.
  printBindingLines gateLines o.stdoutJson
  match certifyRes with
  | .ok res =>
    let tRep0 ← IO.monoMsNow
    let (boundRows, producerCount) ← match selRes with
      | .ok v => pure v
      | .error e => return some (← finishCheckExit out fastExit (← refuse out (targetError e)))
    if !o.cfg.silent then
      IO.eprintln s!"{o.cfg.tag} {boundRows.size} selected subjects, {producerCount} producers, {lite.storeSize} records; workers {o.cfg.workers}; 0 omitted by cap"
    let tn : TierNotice := { axioms := res.tierAxioms, main := res.tierMain }
    let coverage := WholeCoverage.ofFast res
    if isPar then
      let _ ← unsafe Runtime.markPersistent coverage.tierKeys
    let now ← IO.monoMsNow
    let report ← match wholeOnlyReportFast lite namedRows boundRows table.bound.size inputMs
        (ArtifactAdmission.ofRun res.checked.run) (some res.statement) coverage
        (now - tRep0) artifactMs (now - tWhole0) tn o.cfg.workers with
      | .ok r => pure r
      | .error e => return some (← finishCheckExit out fastExit (← refuse out e))
    if phaseLog then
      IO.eprintln s!"[overlap] report={(← IO.monoMsNow) - tRep0}ms"
    let exitCode := runExit report o.wholeRequested o.hostRequested o.cfg.allowDeclined
    let mut v2? := none
    if o.hostV2 && exitCode == 0 then
      if let some statement := report.hostStatement then
        let checker ← Ix.HostAdmission.V2.buildId
        match Ix.HostAdmission.V2.frame checker splitEnv o.settings.limits
            pins statement report.tier.main with
        | .error e => return some (← finishCheckExit out fastExit (← refuse out (.artifact (toString e))))
        | .ok v2bytes =>
          unless o.stdoutJson do
            IO.println s!"[check] IXHC v2, checker build {checker}"
          v2? := some v2bytes
    let shellCtx : Ctx .anon :=
      { store := fun _ => none, blob := fun _ => none, roles := lite.roles, index := lite.recIndex }
    let shellPrep : PreparedInput := {
      parts := { env := {}, namedRows := #[], rowIdx := {}, nameRev := #[], backing := .empty }
      setup := { store := {}, cx := shellCtx, extra := {}, ordered := #[], table }
      pre, hints := {}, inventory := #[], anon := false, bound := true, hasTier := splitHasTier,
      allowUserAxioms := false, pins, prepareMs := inputMs, settings := o.settings, verifiedCache := none
    }
    emitReport o shellPrep report out ((← IO.monoMsNow) - started) v2?
    let keepAll := res.keepItems ++ #[.env splitEnv, .namedRows namedRows]
    return some (← finishCheckExit out fastExit exitCode
      (keep := keepAll) (keepRows := boundRows) (keepLite? := some lite))
  | .error hostErr =>
    let wholeErr := limitOr o.settings (Ix.Cli.KernelLimits.hostLimitOf hostErr) (.artifact (toString hostErr))
    if let .declined _ := wholeErr then return some (← finishCheckExit out fastExit (← refuse out wholeErr))
    -- Fall back to full `prepareInput` + `runPrepared` with full names, hints, and
    -- `literalEdges` for per-record meta-mode diagnostics (only on rejected artifacts).
    let preparedFull ← match ← prepareInput bytes false false o.settings pins o.cfg.stackBytes
        (workers := o.cfg.workers) (needNames := true) (persistTables := isPar) with
      | .ok prep => pure prep
      | .error e => return some (← finishCheckExit out fastExit (← refuse out e))
    let runCfg := { o.cfg with persist := isPar, consumeInput := !o.hostV2, perRecord := true }
    match ← runPrepared preparedFull runCfg o.selection o.cap out with
    | .error e => return some (← finishCheckExit out fastExit (← refuse out e))
    | .ok report =>
      if !report.failures.isEmpty then
        emitReport o preparedFull report out ((← IO.monoMsNow) - started) none
        return some (← finishCheckExit out fastExit (runExit report o.wholeRequested o.hostRequested o.cfg.allowDeclined))
      return some (← finishCheckExit out fastExit (← refuse out wholeErr))

/-- A run with its options resolved, on the thread `runCheckLeanCmd` sized for it. -/
def runOptions (o : Options) (started : Nat) (fastExit : Bool := false) : IO UInt32 := do
  try
    let out ← o.failOut?.mapM fun f => do
      let h ← IO.FS.Handle.mk f .write
      h.putStrLn s!"# ixck check failures\n# env: {o.path}"
      pure h
    let bytes ←
      try readFileFastRaw o.path o.cfg.workers.toUInt32
      catch _ => IO.FS.readBinFile o.path
    unless o.stdoutJson do
      IO.println s!"Running IxCK record check ({if o.anon then "anon" else "meta"} mode\
{if o.allowUserAxioms then "; user axioms allowed" else ""}\
{if o.cfg.allowDeclined then "; declined allowed" else ""})"
    let needNames := !o.anon || o.perName?.isSome || o.perConst?.isSome
    let singleRun := o.perName?.isNone
    let canOverlap := !o.anon && o.wholeRequested && !o.cfg.allowDeclined && !o.cfg.verbose &&
      !o.cfg.perRecord && o.failOut?.isNone && !o.allowUserAxioms && singleRun && o.cfg.workers > 0
    if canOverlap then
      if let some code ← runOptionsOverlapped o bytes started out fastExit then
        return code
    let prepared ← match ← prepareInput bytes o.anon o.allowUserAxioms o.settings
        (rolePins o.allowCustomLiteralSupport) o.cfg.stackBytes
        (workers := o.cfg.workers) (needNames := needNames)
        (persistTables := singleRun && o.cfg.workers > 1) with
      | .ok prep => pure prep
      | .error e => return (← finishCheckExit out fastExit (← refuse out e))
    -- the binding, against the default role table, before any declaration is checked
    let comparison ← match prepared.bindingComparison with
      | .ok c => pure c
      | .error e => return (← finishCheckExit out fastExit (← refuse out (.infrastructure e)))
    if let .error e ← bindingGate comparison "[check]" o.allowCustomLiteralSupport o.stdoutJson then
      return (← finishCheckExit out fastExit (← refuse out e))
    -- the kernel's pinned-role admission, for selected runs too (whole runs repeat it)
    if let .error e := prepared.admitPins then
      return (← finishCheckExit out fastExit (← refuse out e))
    if let some json := o.perName? then
      let (report, unresolved, refused) ← match ← runPerName o prepared json with
        | .ok r => pure r
        | .error e => return (← finishCheckExit out fastExit (← refuse out e))
      if let some csv := o.perConst? then writePerConstCsv prepared report.rows csv
      let failed := report.failures.size + refused.size
      if o.stdoutJson then
        IO.println (Lean.Json.mkObj [
          ("passed", Lean.toJson report.passed),
          ("failed", Lean.toJson failed),
          ("unresolved", Lean.toJson unresolved.size),
          ("targets", Lean.toJson o.only.size),
          ("wallMs", Lean.toJson ((← IO.monoMsNow) - started))
        ]).compress
      else
        if report.failures.isEmpty && refused.isEmpty && !report.userAxioms.isEmpty then
          for line in conditionalLines prepared "selected checking" report.userAxioms do IO.println line
        if report.inert > 0 then
          let inertLabels := (report.targets.filter (·.outcome == "inert")).map (·.target.label)
          IO.println s!"[check] tolerated inert declarations (not installed; any use declines): \
{report.inert} ({", ".intercalate inertLabels.toList})"
        let inertNote := if report.inert > 0 then s!", {report.inert} inert/not installed" else ""
        IO.println s!"[check] {report.passed}/{o.only.size} subjects passed ({report.typed} typed only{inertNote}), \
{failed} failed, {unresolved.size} unresolved (uncertified per-record verdict)"
        IO.println s!"##check## {(← IO.monoMsNow) - started} {report.passed} {failed + unresolved.size} {o.only.size}"
      let code := if !unresolved.isEmpty then Ix.Benchmark.Results.exitUsage
        else if !refused.isEmpty then Ix.Benchmark.Results.exitRejected
        else runExit report false (allowDeclined := o.cfg.allowDeclined)
      return (← finishCheckExit out fastExit code)
    let runCfg := { o.cfg with
      persist := o.cfg.workers > 1
      consumeInput := !o.hostV2 }
    -- Extract minimal post-report metadata when `--host-v2` and `--per-const` are
    -- absent so `runOptions` does not pin `prepared.parts` across Phase B.
    let reportPrep : PreparedInput :=
      if o.hostV2 || o.perConst?.isSome then prepared
      else
        let rows := if !o.anon && o.allowUserAxioms then prepared.parts.namedRows else #[]
        { prepared with
          parts := { env := {}, namedRows := rows, rowIdx := {}, nameRev := #[], backing := .empty }
          setup := { prepared.setup with store := {} }
          inventory := #[]
          verifiedCache := none }
    match ← runPrepared prepared runCfg o.selection o.cap out with
    | .error e => return (← finishCheckExit out fastExit (← refuse out e))
    | .ok report =>
      let exitCode := runExit report o.wholeRequested o.hostRequested o.cfg.allowDeclined
      let mut v2? := none
      if o.hostV2 && exitCode == 0 then
        if let some statement := report.hostStatement then
          let checker ← Ix.HostAdmission.V2.buildId
          match Ix.HostAdmission.V2.frame checker reportPrep.parts.env reportPrep.settings.limits
              reportPrep.pins statement report.tier.main with
          | .error e => return (← finishCheckExit out fastExit (← refuse out (.artifact (toString e))))
          | .ok bytes =>
            unless o.stdoutJson do
              IO.println s!"[check] IXHC v2, checker build {checker}"
            v2? := some bytes
      emitReport o reportPrep report out ((← IO.monoMsNow) - started) v2?
      return (← finishCheckExit out fastExit exitCode)
  catch e => IO.eprintln s!"[check] {e}"; return 1

/-- `ixck check` / `ix check kernel`: resolve kernel limits, size threads, and run IxCK. -/
def runCheckLeanCmd (p : Cli.Parsed) : IO UInt32 := do
  let started ← IO.monoMsNow
  let some path := p.positionalArg? "path" | p.printError "error: must specify <path>"; return 2
  try
    let o ← match ← parseOptions p (path.as! String) with
      | .ok o => pure o | .error e => IO.eprintln e.message; return e.exitCode
    if let some h := Ix.Kernel.Host.header o.settings then IO.eprintln s!"[check] {h}"
    if let some why ← Ix.Cli.KernelLimits.prepareThreads o.settings then
      IO.eprintln s!"[check] {why}"
      return Ix.Benchmark.Results.exitUsage
    Ix.Cli.KernelLimits.onKernelThread (runOptions o started (fastExit := true))
  catch e => IO.eprintln s!"[check] {e}"; return 1

end Ix.Cli.CheckLeanCmd

open Ix.Cli.CheckLeanCmd Ix.Cli.Options in
def checkLeanCmd : Cli.Cmd :=
  withFlags `[Cli|
    check VIA runCheckLeanCmd;
    "Check authenticated .ixe declarations with the certified IxCK kernel (exit 0 pass, 3 rejected, 4 uncertified whole, 5 conditional, 6 kernel limit, 8 unsupported, 9 tier, 2 usage, 1 infra)."
    FLAGS:
      anon; "Anonymous keys and #hex display labels."
      "allow-user-axioms"; "Admit safe axioms beyond the standard three (requires axiom role bindings; conditional runs exit 5 with no host statement)."
      "allow-declined"; "Uncertified record-only mode, without whole-artifact admission or a host statement."
      "fail-out" : String; "Write failing selected labels in consts-file format."
      "host-v2"; "Issue IXHC v2 binding executable digest, reference table, pin policy, limits and main partition (default whenever --host-out/--host-store is used)."
      "host-v1"; "Opt in to legacy IXHC v1 receipt format (omits executable digest, pin policy, limits, and main partition)."
      "host-out" : String; "Write the checked whole-artifact host admission statement (IXHC v2 by default; certified unconditional runs only)."
      "host-store"; "Persist the checked host admission statement in the content-addressed store (IXHC v2 by default)."
      "allow-custom-literal-support"; "Run under RolePins.trustAnchors (leaves literal-support roles unpinned while keeping True/True.intro pinned)."
      consts : String; "Comma-separated selected names or anonymous addresses."
      "consts-file" : String; "Selected labels, one per line; # introduces comments."
      max : Nat; "Select the first N producer groups; all dependencies/prelude remain."
      "per-const" : String; "Write a per-record attribution CSV to this path."
    ARGS:
      path : String; "Path to a serialized .ixe environment."
  ] (#[
    verboseFlag "Print one outcome per selected subject.",
    jsonFlag "Emit compact JSON verdict summary to stdout."
  ] ++ benchOutFlags ++ kernelLimitFlags)

/-- Primary `ixck check` subcommand carrying the full IxCK checker surface. -/
def ixckCheckCmd : Cli.Cmd := checkLeanCmd

/-- Symmetric `ix check kernel` subcommand sharing the exact IxCK checker surface. -/
def checkKernelCmd : Cli.Cmd :=
  Ix.Cli.Options.renameCmd checkLeanCmd "kernel"
    (some "Check authenticated .ixe declarations with the certified IxCK kernel (identical to `ixck check`).")

end
