module

public import Ix.KernelCheck.Step

@[expose] public section

/-! # The environment check on a pool of workers (untrusted harness)

`kernel-check-ixe --jobs <n>`: the per-record check split into the fold's two
phases (`Ix.Kernel.Cached.checkDecls`), with the second on `n` workers, as
upstream con-leche's driver runs it (`Main.lean`, `checkPool`).

1. **Phase A** is the check loop (`CheckIxeStep.checkLoopWith`) with an
   install-only step (`Installer.stepRecord`): every record is read and its
   declarations installed in order (`Cached.annotDeclStep`), recording their
   value checks (`Cached.PendingCheck`) with the record they belong to. A
   record whose reading or install fails, or that depends on one, is left
   out, and an install failure is rolled back as `Checker.step` rolls back.
2. **Phase B** checks every recorded check against its prefix view from a
   fresh memo state (`Cached.checkPending`, `Cached.checkRecord`'s
   computation) on `n` dedicated worker threads that claim one check at a
   time off a shared counter. The installed environment and the checks are
   marked persistent first, so that the workers share them without
   reference counting.
3. **The rows** come from the check loop run once more over the same order,
   with phase A's readings (their failures) and a step that returns each
   record's verdict: the first of its recorded checks that failed, else its
   install failure, else none. That pass blocks the dependents of a record
   whose check failed in phase B (phase A installed them), so its rows are
   the per-record check's: the same records in the same order, with the
   same outcome and reason.

A row's `readMicros` is phase A's reading; its `micros` is the record's
install in phase A plus its recorded checks in phase B, summed over the
workers that ran them (0 for a blocked, skipped or unread record, as in the
per-record check). A recursor record read with its inductive block shares
the block's. Not a certified verdict: `Ix.Kernel.Admission.checkBytes`
is. -/

namespace Benchmarks.Kernel.CheckIxePool

open Ix.Kernel.Reader
open Benchmarks.Kernel.CheckIxeStep

/-! ## Phase A -/

/-- What one declaration installed during Phase A: the half-open slice
`[startIdx, stopIdx)` of constants it appended (in installation order, indexing
`fe.env.consts.toArray.reverse`), and the slice `[pendStart, pendStop)` of
`pend` it recorded. Storing index bounds instead of duplicating `ConstantInfo`
list cells avoids a ~1.5 GiB copy of the installed environment. -/
structure InstalledDecl (md : Ix.Kernel.Mode := .anon) where
  startIdx : Nat := 0
  stopIdx : Nat := 0
  pendStart : Nat := 0
  pendStop : Nat := 0

/-- Phase A's step state: the installed environment, the memo state and the
fold position (as `Checker`'s), every recorded check with the record it
belongs to, the records whose install failed, the number of records stepped,
and (for the typing tier) the per-declaration constants and check slices each
record installed, in install order. -/
structure Installer (md : Ix.Kernel.Mode := .anon) where
  fe : Ix.Kernel.FEnv md := Ix.Kernel.mkFEnv Ix.Kernel.Env.empty
  cs : Ix.Kernel.Cached.CState md := {}
  pos : Nat := 0
  pend : Array (Ix.Kernel.Cached.PendingCheck md) := #[]
  owners : Array Address := #[]
  installErrors : Std.HashMap Address (Ix.Kernel.CheckError md) := {}
  installedCount : Nat := 0
  installedLog : Array (Address × Array (InstalledDecl md)) := #[]

instance : Inhabited (Installer md) := ⟨{}⟩

/-- Separate monomorphic Phase A entrypoints per `Mode` so Lean's `simpCases`
cannot collapse the `match md` back into a mode-polymorphic call before
specialization eliminates `md` across `FEnv`/`CState`/`CoreC`. -/
@[noinline] def runAnnotStepAnon (allowUserAxioms : Bool) (ev : Ix.Kernel.Evidences .anon)
    (p : Nat × Ix.Kernel.FEnv .anon × Array (Ix.Kernel.Cached.PendingCheck .anon))
    (d : Ix.Kernel.Declaration .anon) (cs : Ix.Kernel.Cached.CState .anon) :
    Except (Ix.Kernel.CheckError .anon × Nat)
      ((Nat × Ix.Kernel.FEnv .anon × Array (Ix.Kernel.Cached.PendingCheck .anon)) ×
        Ix.Kernel.Cached.CState .anon) :=
  if allowUserAxioms then
    Ix.KernelCheck.CachedEntryAnon.annotDeclStepWithUserAxiomsVerifiedAnon ev p d cs
  else
    Ix.KernelCheck.CachedEntryAnon.annotDeclStepVerifiedAnon ev p d cs

@[noinline] def runAnnotStepMeta (allowUserAxioms : Bool) (ev : Ix.Kernel.Evidences .meta)
    (p : Nat × Ix.Kernel.FEnv .meta × Array (Ix.Kernel.Cached.PendingCheck .meta))
    (d : Ix.Kernel.Declaration .meta) (cs : Ix.Kernel.Cached.CState .meta) :
    Except (Ix.Kernel.CheckError .meta × Nat)
      ((Nat × Ix.Kernel.FEnv .meta × Array (Ix.Kernel.Cached.PendingCheck .meta)) ×
        Ix.Kernel.Cached.CState .meta) :=
  if allowUserAxioms then
    Ix.KernelCheck.CachedEntryMeta.annotDeclStepWithUserAxiomsVerifiedMeta ev p d cs
  else
    Ix.KernelCheck.CachedEntryMeta.annotDeclStepVerifiedMeta ev p d cs

@[noinline] def runAnnotStepSource (allowUserAxioms : Bool) (ev : Ix.Kernel.Evidences .source)
    (p : Nat × Ix.Kernel.FEnv .source × Array (Ix.Kernel.Cached.PendingCheck .source))
    (d : Ix.Kernel.Declaration .source) (cs : Ix.Kernel.Cached.CState .source) :
    Except (Ix.Kernel.CheckError .source × Nat)
      ((Nat × Ix.Kernel.FEnv .source × Array (Ix.Kernel.Cached.PendingCheck .source)) ×
        Ix.Kernel.Cached.CState .source) :=
  if allowUserAxioms then
    Ix.KernelCheck.CachedEntrySource.annotDeclStepWithUserAxiomsVerifiedSource ev p d cs
  else
    Ix.KernelCheck.CachedEntrySource.annotDeclStepVerifiedSource ev p d cs

@[inline] def runAnnotStep : {md : Ix.Kernel.Mode} → Bool → Ix.Kernel.Evidences md →
    (Nat × Ix.Kernel.FEnv md × Array (Ix.Kernel.Cached.PendingCheck md)) →
    Ix.Kernel.Declaration md → Ix.Kernel.Cached.CState md →
    Except (Ix.Kernel.CheckError md × Nat)
      ((Nat × Ix.Kernel.FEnv md × Array (Ix.Kernel.Cached.PendingCheck md)) ×
        Ix.Kernel.Cached.CState md)
  | .anon, u, ev, p, d, cs => runAnnotStepAnon u ev p d cs
  | .meta, u, ev, p, d, cs => runAnnotStepMeta u ev p d cs
  | .source, u, ev, p, d, cs => runAnnotStepSource u ev p d cs

/-- A record's declarations installed in order from a fresh accumulator of
recorded checks; the first failure ends it, rolled back as `Checker.step`
rolls back (the index rebuilt from the constants before the declaration,
the memo state reset), with the checks the declarations before it recorded.
`pendOffset` is the number of checks recorded before the record, so that the
slices in `InstalledDecl` index the global accumulator. -/
def installDecls (ev : Ix.Kernel.Evidences md) (pendOffset : Nat) (recordDecls : Bool := true)
    (allowUserAxioms : Bool := false) :
    Nat → Ix.Kernel.FEnv md → Array (Ix.Kernel.Cached.PendingCheck md) →
      Array (InstalledDecl md) → Ix.Kernel.Cached.CState md →
      List (Ix.Kernel.Declaration md) →
      Nat × Ix.Kernel.FEnv md × Array (Ix.Kernel.Cached.PendingCheck md) ×
        Array (InstalledDecl md) × Ix.Kernel.Cached.CState md ×
        Option (Ix.Kernel.CheckError md)
  | pos, fe, pend, decls, cs, [] => (pos, fe, pend, decls, cs, none)
  | pos, fe, pend, decls, cs, d :: rest =>
    let before := fe.env
    let recorded := pend
    let oldLen := fe.visibleBelow
    let pStart := pendOffset + recorded.size
    match runAnnotStep allowUserAxioms ev (pos, fe, pend) d cs with
    | .ok ((pos', fe', pend'), cs') =>
      let decls := if recordDecls then
          let pStop := pendOffset + pend'.size
          decls.push { startIdx := oldLen, stopIdx := fe'.visibleBelow,
                       pendStart := pStart, pendStop := pStop }
        else decls
      installDecls ev pendOffset recordDecls allowUserAxioms pos' fe' pend' decls cs' rest
    | .error (e, _) => (pos + 1, Ix.Kernel.mkFEnv before, recorded, decls, cs.reset, some e)

/-- Phase A's step: install a record's declarations, recording their checks
(and, with `recordDecls`, what each declaration installed). -/
def Installer.stepRecord (ev : Ix.Kernel.Evidences md) (recordDecls : Bool := true)
    (allowUserAxioms : Bool := false)
    (c : Installer md) (address : Address) (rd : Read md) :
    Installer md × Option (Ix.Kernel.CheckError md) :=
  let ⟨fe, cs, pos, pend, owners, installErrors, installedCount, installedLog⟩ := c
  -- the record's checks go to a fresh accumulator, appended afterwards:
  -- `installDecls` keeps the accumulator from before each declaration alive
  -- across its step (its rollback), so a step pushing onto the global
  -- accumulator would copy all of it once per declaration
  let (pos, fe, recorded, decls, cs, err) :=
    installDecls ev pend.size recordDecls allowUserAxioms pos fe #[] #[] cs rd.decls.toList
  let owners := Id.run do
    let mut o := owners
    for _ in [0:recorded.size] do o := o.push address
    return o
  let pend := pend ++ recorded
  let installErrors := match err with
    | some e => installErrors.insert address e
    | none => installErrors
  let installedLog := if recordDecls then installedLog.push (address, decls) else installedLog
  (⟨fe, cs, pos, pend, owners, installErrors, installedCount + 1, installedLog⟩, err)

/-- Reconstruct the checked logical index after Phase B: if no check failed
and no installed record was later blocked, `fe` is already exact; otherwise
keep only the declarations of non-blocked records (`ran`, in execution order)
up to the first declaration in each record whose Phase B checks failed. -/
def checkedLogicalEnv (fe : Ix.Kernel.FEnv md) (failures : Nat)
    (installedLog : Array (Address × Array (InstalledDecl md))) (installedCount : Nat)
    (table : Array (Option (Ix.Kernel.CheckError md) × Nat))
    (ran : Array Address) : Ix.Kernel.FEnv md := Id.run do
  if failures == 0 && ran.size == installedCount then
    return fe
  let installedDecls : Std.HashMap Address (Array (InstalledDecl md)) :=
    installedLog.foldl (init := Std.HashMap.emptyWithCapacity installedLog.size)
      fun m (a, ds) => m.insert a ds
  let constArr := fe.env.consts.toArray.reverse
  let mut consts : List (Ix.Kernel.ConstantInfo md) := []
  for a in ran do
    for d in installedDecls.getD a #[] do
      let mut failed := false
      for k in [d.pendStart : d.pendStop] do
        if (table[k]?.bind (·.1)).isSome then
          failed := true
      if failed then
        break
      for idx in [d.startIdx : d.stopIdx] do
        if h : idx < constArr.size then
          consts := constArr[idx] :: consts
  return Ix.Kernel.mkFEnv ⟨consts⟩

/-! ## Phase B -/

/-- A watchdog slot: the record a worker is checking, and since when. -/
abbrev Slot := IO.Ref (Option (Address × Nat))

/-- Separate monomorphic Phase B entrypoints per `Mode` so Lean's `simpCases`
cannot collapse the `match md` back into a mode-polymorphic call before
specialization eliminates `md` across `FEnv`/`CState`/`CoreC`. -/
@[noinline] def checkPendingAnon (fe : Ix.Kernel.FEnv .anon)
    (pc : Ix.Kernel.Cached.PendingCheck .anon) (core : Ix.Kernel.Cached.CoreConfig) :
    Option (Ix.Kernel.CheckError .anon) :=
  match Ix.KernelCheck.CachedEntryAnon.checkPendingVerifiedAnon fe pc { core } with
  | .ok _ => none
  | .error e => some e

@[noinline] def checkPendingMeta (fe : Ix.Kernel.FEnv .meta)
    (pc : Ix.Kernel.Cached.PendingCheck .meta) (core : Ix.Kernel.Cached.CoreConfig) :
    Option (Ix.Kernel.CheckError .meta) :=
  match Ix.KernelCheck.CachedEntryMeta.checkPendingVerifiedMeta fe pc { core } with
  | .ok _ => none
  | .error e => some e

@[noinline] def checkPendingSource (fe : Ix.Kernel.FEnv .source)
    (pc : Ix.Kernel.Cached.PendingCheck .source) (core : Ix.Kernel.Cached.CoreConfig) :
    Option (Ix.Kernel.CheckError .source) :=
  match Ix.KernelCheck.CachedEntrySource.checkPendingVerifiedSource fe pc { core } with
  | .ok _ => none
  | .error e => some e

@[inline] def checkPendingVerified : {md : Ix.Kernel.Mode} → Ix.Kernel.FEnv md →
    Ix.Kernel.Cached.PendingCheck md → Ix.Kernel.Cached.CoreConfig →
    Option (Ix.Kernel.CheckError md)
  | .anon, fe, pc, core => checkPendingAnon fe pc core
  | .meta, fe, pc, core => checkPendingMeta fe pc core
  | .source, fe, pc, core => checkPendingSource fe pc core

/-- Checks claimed per atomic counter fetch by each Phase B worker. -/
def poolBatchSize : Nat := 16

/-- Recorded check `k` against its prefix view, from a fresh memo state at `core`:
its failure, if any, and its time. When `resolveThmVal` supplies a deferred
theorem body for `owners[k]`, it is decoded on the fly and released on return. -/
def checkOne (fe : Ix.Kernel.FEnv md) (pend : Array (Ix.Kernel.Cached.PendingCheck md))
    (owners : Array Address) (k : Nat)
    (core : Ix.Kernel.Cached.CoreConfig := {})
    (resolveThmVal : Option (Address → Option (Except ReadError (Ix.Kernel.Expr md))) := none) :
    IO (Option (Ix.Kernel.CheckError md) × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ => match pend[k]? with
    | some pc =>
      if pc.vg.kind == .thm then
        match resolveThmVal, owners[k]? with
        | some resolve, some a =>
          match resolve a with
          | some (.ok val) =>
            checkPendingVerified fe { pc with vg := { pc.vg with jv := val } } core
          | some (.error (.malformed s)) => some (.invalid [.text s])
          | some (.error (.declined s)) => some (.notImplemented [.text s])
          | none => checkPendingVerified fe pc core
        | _, _ => checkPendingVerified fe pc core
      else
        checkPendingVerified fe pc core
    | none => some (.internal s!"check phase: no recorded check {k}")
  return (r, ((← IO.monoNanosNow) - t0) / 1000)

/-- A worker: claim guided batches off `next` until it is past the checks,
updating its watchdog slot once per batch. -/
def worker (fe : Ix.Kernel.FEnv md) (pend : Array (Ix.Kernel.Cached.PendingCheck md))
    (owners : Array Address) (next : IO.Ref Nat) (slot : Slot) (workers : Nat)
    (core : Ix.Kernel.Cached.CoreConfig := {})
    (resolveThmVal : Option (Address → Option (Except ReadError (Ix.Kernel.Expr md))) := none) :
    (fuel : Nat) → Array (Nat × Option (Ix.Kernel.CheckError md) × Nat) →
      IO (Array (Nat × Option (Ix.Kernel.CheckError md) × Nat))
  | 0, acc => pure acc
  | fuel + 1, acc => do
    let total := pend.size
    let (lo, hi) ← next.modifyGet fun cur =>
      if cur ≥ total then ((total, total), total)
      else
        let rem := total - cur
        let batch := Nat.max 1 (Nat.min poolBatchSize (rem / (Nat.max 1 workers * 8)))
        let hi := Nat.min total (cur + batch)
        ((cur, hi), hi)
    if lo < hi then
      if let some a := owners[lo]? then slot.set (some (a, ← IO.monoMsNow))
      let mut acc := acc
      for k in [lo:hi] do
        let (r, micros) ← checkOne fe pend owners k core resolveThmVal
        acc := acc.push (k, r, micros)
      slot.set none
      worker fe pend owners next slot workers core resolveThmVal fuel acc
    else pure acc

/-- Phase B on one dedicated worker thread per slot: every check's failure,
if any, and its time, in check order. -/
def pool (fe : Ix.Kernel.FEnv md) (pend : Array (Ix.Kernel.Cached.PendingCheck md))
    (owners : Array Address) (slots : Array Slot)
    (core : Ix.Kernel.Cached.CoreConfig := {})
    (resolveThmVal : Option (Address → Option (Except ReadError (Ix.Kernel.Expr md))) := none) :
    IO (Array (Option (Ix.Kernel.CheckError md) × Nat)) := do
  if slots.isEmpty then
    return Array.replicate pend.size (some (.internal "check phase: check never ran"), 0)
  if h1 : slots.size = 1 then
    -- Run inline on the calling thread for 1T runs, avoiding `IO.asTask` spawn
    -- and `lean_mark_mt` traversal over `fe` and `pend`.
    let slot := slots[0]
    let mut table : Array (Option (Ix.Kernel.CheckError md) × Nat) :=
      Array.emptyWithCapacity pend.size
    for k in [0:pend.size] do
      if let some a := owners[k]? then slot.set (some (a, ← IO.monoMsNow))
      let (r, micros) ← checkOne fe pend owners k core resolveThmVal
      table := table.push (r, micros)
    slot.set none
    return table
  let next ← IO.mkRef 0
  let numWorkers := slots.size
  let mut tasks := #[]
  for slot in slots do
    tasks := tasks.push (← IO.asTask (prio := .dedicated)
      (worker fe pend owners next slot numWorkers core resolveThmVal (pend.size + 1) #[]))
  let mut table : Array (Option (Ix.Kernel.CheckError md) × Nat) :=
    Array.replicate pend.size (some (.internal "check phase: check never ran"), 0)
  for t in tasks do
    for (k, r, micros) in ← IO.ofExcept (← IO.wait t) do
      table := table.set! k (r, micros)
  return table

/-! ## The run -/

/-- The environment check over `addresses` with phase B on one worker per
slot (`slots`, the watchdog's; at least one). Rows go to `emit`, in the
per-record check's order; stage lines go to `log`. Returns the actual record outcome
and failed-root map. When `tier` is supplied, tier records are deferred during
Phase A and checked in staged order against the checked logical environment
after Phase B. -/
local instance : Nonempty ({md : Ix.Kernel.Mode} → Ix.Kernel.FEnv md → BaseIO (Ix.Kernel.FEnv md)) :=
  ⟨fun x => pure x⟩

def runOutcome {σ : Type} (src : LoopSource σ md) (ev : Ix.Kernel.Evidences md) (names : Address → Array String)
    (addresses : Array Address) (skip : Std.HashSet String) (slots : Array Slot)
    (emit : Row → IO Unit) (log : String → IO Unit)
    (progress : Nat → Std.HashMap String Nat → IO Unit := fun _ _ => pure ())
    (onRead : Address → Except ReadError (Read md) → Nat → IO Unit := fun _ _ _ => pure ())
    (spell : Ix.Kernel.Key md → String := toString)
    (tier : Option (TierHook σ (Checker md) md) := none)
    (allowUserAxioms : Bool := false)
    (persist : Bool := true)
    (core : Ix.Kernel.Cached.CoreConfig := {})
    (onPhaseADone : Bool → IO Unit := fun _ => pure ())
    (resolveThmVal : Option (Address → Option (Except ReadError (Ix.Kernel.Expr md))) := none) :
    IO (LoopOutcome Unit) := do
  let some slot0 := slots[0]? | throw (IO.userError "check-ixe: the pool needs a worker")
  -- phase A: capture emitted rows directly in a flat array (no materialized
  -- `views` or `times` maps retained across Phase B)
  let phaseARows ← IO.mkRef (Array.mkEmpty addresses.size : Array Row)
  let readErrors ← IO.mkRef ({} : Std.HashMap Address ReadError)
  let recOwner ← IO.mkRef ({} : Std.HashMap Address Address)
  let tA ← IO.monoMsNow
  let st ← src.init
  let mut tierReads : Std.HashMap Address (Except ReadError (Ix.Kernel.Tier.TierDecl md) × Nat) := {}
  if let some th := tier then
    let knownTier := th.tierAddresses <|> src.tierAddresses
    let scanTier : Bool := match knownTier with
      | some ta => !ta.isEmpty
      | none => true
    if scanTier then
      for address in addresses do
        if let some ta := knownTier then
          unless ta.contains address do continue
        let r0 ← IO.monoNanosNow
        let res? ← IO.lazyPure fun _ => th.read st address
        if let some res := res? then
          let readMicros := ((← IO.monoNanosNow) - r0) / 1000
          tierReads := tierReads.insert address (res, readMicros)
  let tierAddrSet : Std.HashSet Address :=
    tierReads.fold (fun s a _ => s.insert a) {}
  let tierHookA : Option (TierHook σ (Installer md) md) :=
    tier.map fun _ =>
      { read := fun _ a => (tierReads[a]?).map fun (res, _) => res.map fun _ => .defs .part []
        index := fun _ => Ix.Kernel.mkFEnv Ix.Kernel.Env.empty
        tierAddresses := some tierAddrSet }
  let needDecls := tier.isSome && !tierReads.isEmpty
  let startInstaller : Installer md :=
    { cs := { core }
      pend := Array.mkEmpty addresses.size
      owners := Array.mkEmpty addresses.size
      installedLog := if needDecls then Array.mkEmpty addresses.size else #[] }
  let installed ← checkLoopWith src.view src.read src.commit st
    (Installer.stepRecord ev needDecls allowUserAxioms) startInstaller
    names addresses skip
    (emit := fun row =>
      match tierReads[row.address]? with
      | some (_, readMicros) =>
        phaseARows.modify (·.push { row with readMicros })
      | none =>
        phaseARows.modify (·.push row))
    (before := fun a => do slot0.set (some (a, ← IO.monoMsNow)))
    (after := slot0.set none)
    (progress := fun i o => progress i o.counts)
    (onRead := fun a reading micros => do
      if let .error e := reading then readErrors.modify (·.insert a e)
      onRead a reading micros)
    (spell := spell)
    (tier := tierHookA)
    (onView := fun a v => do
      for r in v.recs do recOwner.modify (·.insert r a))
    (skipTierExec := true)
  let inst := installed.checker
  let phaseACounts := installed.counts
  let phaseAReasons := installed.reasons
  let phaseAFailed := installed.failed
  let phaseADeferred := installed.deferredTier
  let fe := inst.fe
  let pend := inst.pend
  let owners := inst.owners
  let installErrors := inst.installErrors
  let installedCount := inst.installedCount
  let installedLog := inst.installedLog
  log s!"phase A: {phaseACounts.toList} (accept: installed), {pend.size} checks recorded, \
    {fe.visibleBelow} constants, in {(← IO.monoMsNow) - tA} ms"
  -- Release dead host state (reader caches, decoded records, etc.) before Phase B
  onPhaseADone (!phaseAFailed.isEmpty)
  -- phase B: the workers share the installed environment and the checks
  let tM ← IO.monoMsNow
  -- the memo state (`inst.cs`) is dropped above; only the worker-shared inputs
  -- are marked persistent (`markPersistent` is `unsafe` because persistent
  -- objects are never freed)
  if persist then
    let _ ← unsafe Runtime.markPersistent fe.idx
    let _ ← unsafe Runtime.markPersistent pend
    let _ ← unsafe Runtime.markPersistent owners
    log s!"installed environment marked persistent in {(← IO.monoMsNow) - tM} ms"
  let tB ← IO.monoMsNow
  let table ← pool fe pend owners slots core resolveThmVal
  let failures := table.foldl (fun n (r, _) => if r.isSome then n + 1 else n) 0
  let summed := table.foldl (fun n (_, micros) => n + micros) 0
  log s!"phase B on {slots.size} workers: {(← IO.monoMsNow) - tB} ms wall, {summed / 1000} ms summed, \
    {failures} failed"
  let recOwner ← recOwner.get
  let rowsA ← phaseARows.modifyGet fun r => (r, #[])
  -- Fast path when Phase B has 0 failures: Phase A's dependency/blocking/fence
  -- verdicts are already exact, so skip the replay `checkLoopWith` completely.
  if failures == 0 then
    let mut checkMicros : Std.HashMap Address Nat := Std.HashMap.emptyWithCapacity addresses.size
    for h : k in [0:table.size] do
      let (_, micros) := table[k]
      let some a := owners[k]? | continue
      checkMicros := checkMicros.insert a (checkMicros.getD a 0 + micros)
    for row in rowsA do
      let extra := if row.outcome == "blocked" || tierReads.contains row.address then 0
        else checkMicros.getD (recOwner.getD row.address row.address) 0
      emit { row with micros := row.micros + extra }
    let mut out : LoopOutcome Unit :=
      { checker := (), counts := phaseACounts, reasons := phaseAReasons,
        failed := phaseAFailed }
    if tier.isSome && !phaseADeferred.isEmpty then
      let deferred := phaseADeferred.filterMap fun (address, kind, deps, _) =>
        match tierReads[address]? with
        | some (.ok d, readMicros) => some (address, kind, d, deps, readMicros)
        | _ => none
      let feRef ← IO.mkRef fe
      out ← forArrayIO (stageDeferred (·.2.2.1) deferred)
        (fun out (address, kind, d, deps, readMicros) => do
        let mut out := out
        let row (outcome reason : String) (micros : Nat) : Row :=
          ⟨address, names address, kind, outcome, reason, micros, readMicros⟩
        match if out.failed.isEmpty then none else deps.find? out.failed.contains with
        | some blocker =>
          let root := out.failed.getD blocker blocker
          out := { out with failed := out.failed.insert address root,
                            counts := out.counts.insert "blocked" (out.counts.getD "blocked" 0 + 1) }
          emit (row "blocked" (toString root) 0)
        | none =>
          let t0 ← IO.monoNanosNow
          let fe₀ ← feRef.modifyGet fun x => (x, Ix.Kernel.mkFEnv Ix.Kernel.Env.empty)
          let (fe₁, err) := stepTier fe fe₀ d core
          feRef.set fe₁
          let micros := ((← IO.monoNanosNow) - t0) / 1000
          match err with
          | none =>
            out := { out with counts := out.counts.insert "typed" (out.counts.getD "typed" 0 + 1) }
            emit (row "typed" (tierSafety d).word micros)
          | some e =>
            let (outcome, reason) := tierOutcome (tierSafety d) e spell
            out := { out with failed := out.failed.insert address address,
                              counts := out.counts.insert outcome (out.counts.getD outcome 0 + 1),
                              reasons := out.reasons.insert reason (out.reasons.getD reason 0 + 1) }
            emit (row outcome reason micros)
        return out) 0 out
    return out
  -- Slow path (Phase B had >= 1 failure): replay the loop to propagate blocking
  -- to dependents of newly failed records.
  let mut verdicts : Std.HashMap Address (Ix.Kernel.CheckError md) := {}
  let mut checkMicros : Std.HashMap Address Nat := Std.HashMap.emptyWithCapacity addresses.size
  for h : k in [0:table.size] do
    let (r, micros) := table[k]
    let some a := owners[k]? | continue
    checkMicros := checkMicros.insert a (checkMicros.getD a 0 + micros)
    if let some e := r then
      unless verdicts.contains a do verdicts := verdicts.insert a e
  for (a, e) in installErrors do
    unless verdicts.contains a do verdicts := verdicts.insert a e
  let mut times : Std.HashMap Address (Nat × Nat) := Std.HashMap.emptyWithCapacity rowsA.size
  for row in rowsA do
    unless tierReads.contains row.address do
      times := times.insert row.address (row.micros, row.readMicros)
  let readErrors ← readErrors.get
  let rowMicros (row : Row) : Nat :=
    if row.outcome == "blocked" then 0
    else (times.getD row.address (0, 0)).1 + checkMicros.getD (recOwner.getD row.address row.address) 0
  let tierHookB : Option (TierHook Unit (Array Address) md) :=
    tier.map fun _ =>
      { read := fun _ a => (tierReads[a]?).map (·.1)
        index := fun ran =>
          checkedLogicalEnv fe failures installedLog installedCount table ran
        tierAddresses := some tierAddrSet }
  let out ← checkLoopWith src.view
    (fun (_ : Unit) a => match readErrors[a]? with
      | some e => .error e
      | none => .ok {})
    (fun _ _ _ => ()) ()
    (fun (ran : Array Address) a _ => (ran.push a, verdicts[a]?)) (Array.mkEmpty addresses.size)
    names addresses skip
    (emit := fun row =>
      match tierReads[row.address]? with
      | some (_, readMicros) =>
        emit { row with micros := if row.outcome == "blocked" then 0 else row.micros,
                        readMicros }
      | none =>
        emit { row with micros := rowMicros row,
                        readMicros := (times.getD row.address (0, 0)).2 })
    (spell := spell)
    (tier := tierHookB)
    (core := core)
  return { checker := (), counts := out.counts, reasons := out.reasons, failed := out.failed }

/-- Compatibility count-pair API over the mode-generic pool. -/
def run {σ : Type} (src : LoopSource σ md) (ev : Ix.Kernel.Evidences md) (names : Address → Array String)
    (addresses : Array Address) (skip : Std.HashSet String) (slots : Array Slot)
    (emit : Row → IO Unit) (log : String → IO Unit)
    (progress : Nat → Std.HashMap String Nat → IO Unit := fun _ _ => pure ())
    (onRead : Address → Except ReadError (Read md) → Nat → IO Unit := fun _ _ _ => pure ())
    (spell : Ix.Kernel.Key md → String := toString)
    (tier : Option (TierHook σ (Checker md) md) := src.tierHook)
    (allowUserAxioms : Bool := false)
    (core : Ix.Kernel.Cached.CoreConfig := {}) :
    IO (Std.HashMap String Nat × Std.HashMap String Nat) := do
  let out ← runOutcome src ev names addresses skip slots emit log progress onRead spell tier allowUserAxioms
    (core := core)
  return (out.counts, out.reasons)

end Benchmarks.Kernel.CheckIxePool
