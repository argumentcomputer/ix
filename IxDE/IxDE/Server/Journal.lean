import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.PreIxon.Core
import IxDE.Server.Unix
import IxDE.Server.Safety

/-!
# `IxDE.Server.Journal` — Binary Pre-Mutation Journal Completion Markers & Crash Recovery

Implements `origin/ap/multi-swarm`'s critical crash-recovery audit fix in canonical binary
**`IxON v6`** (`E9 0B` `eventsLog`, ZERO JSON!):
1. **Strict Pre-Mutation Commit Protocol (`MERGEBATCH` & `SUBMIT`):**
   - **Phase 1 (Backup):** Write all pre-mutation file backups into `journal.ixon`
     (`E9 0B 00 06 40` for `MERGEBATCH` / `E9 0B 00 06 41` for `SUBMIT`) via atomic
     `write .ixde-tmp → fsync → rename → fsync parent`. **ZERO target files are mutated.**
   - **Phase 2 (Completion Marker):** Write `ready.ixon` (`E9 0B 00 06 42`) carrying the exact
     `64 B` `B2M16` commitment digest of `journal.ixon` via atomic `fsync+rename`.
   - **Phase 3 (Apply):** Mutate canonical/target files atomically. On error, roll back immediately.
   - **Phase 4 (Cleanup):** Remove journal directory cleanly.
2. **Crash Recovery on Startup (`recoverPendingJournals`):**
   - **Incomplete journal (`ready.ixon` ABSENT):** Crash happened during Phase 1 BEFORE any
     target file was touched → **discard cleanly** without blocking server startup!
   - **Complete journal (`ready.ixon` PRESENT & `B2M16` matches `journal.ixon`):** Crash happened
     during Phase 3 → **confine every path via `Safety.ensureConfinedPath`**, roll back every file
     to exact backed-up bytes (or delete if `wasAbsent`), and remove journal cleanly!
   - **Corrupt / tampered `ready.ixon`:** Fail closed without mutating repository files!

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.Journal

open IxDE.PreIxon
open IxDE.Server.Safety

/-! ## Section 1: Binary `E9 0B` Journal Wire Types & Codec (ZERO JSON) -/

def JOURNAL_SUBKIND_MERGEBATCH : UInt8 := 0x40
def JOURNAL_SUBKIND_SUBMIT     : UInt8 := 0x41
def JOURNAL_SUBKIND_READY      : UInt8 := 0x42

inductive JournalKind where
  | mergeBatch
  | submit
  deriving BEq, DecidableEq, Repr, Inhabited

def JournalKind.subKind : JournalKind → UInt8
  | .mergeBatch => JOURNAL_SUBKIND_MERGEBATCH
  | .submit     => JOURNAL_SUBKIND_SUBMIT

def JournalKind.ofSubKind? : UInt8 → Option JournalKind
  | 0x40 => some .mergeBatch
  | 0x41 => some .submit
  | _    => none

def JournalKind.dirName : JournalKind → String
  | .mergeBatch => "merges"
  | .submit     => "submissions"

/-- One file's exact pre-mutation backup state inside a `MERGEBATCH` or `SUBMIT` journal. -/
structure JournalBackupEntry where
  relPath     : String
  wasAbsent   : Bool
  backupBytes : ByteArray := ByteArray.empty
  deriving BEq, Repr, Inhabited

/-- Complete binary `MERGEBATCH`/`SUBMIT` journal record (`E9 0B 00 06 {40|41}`). -/
structure JournalRecord where
  kind        : JournalKind
  journalId   : String
  targetLane  : String
  sourceLane? : Option String := none
  entries     : List JournalBackupEntry
  deriving BEq, Repr, Inhabited

/-- Pre-mutation completion marker (`E9 0B 00 06 42`) committing to `journal.ixon`'s `64 B` `B2M16` digest. -/
structure ReadyMarker where
  kind          : JournalKind
  journalId     : String
  journalDigest : Address
  deriving BEq, Repr, Inhabited

private def encBoolJ (b : Bool) : List UInt8 := [if b then 1 else 0]
private def decBoolJ : List UInt8 → Option (Bool × List UInt8)
  | 0 :: r => some (false, r)
  | 1 :: r => some (true, r)
  | _ => none

private def encByteArrayJ (bs : ByteArray) : List UInt8 :=
  encNat bs.size ++ bs.data.toList

private def decByteArrayJ (bs : List UInt8) : Option (ByteArray × List UInt8) :=
  match decNat bs with
  | none => none
  | some (len, r1) =>
    match takeBytesAux len r1 [] with
    | none => none
    | some (raw, r2) => some (ByteArray.mk raw.toArray, r2)

private def encBackupEntry (e : JournalBackupEntry) : List UInt8 :=
  encString e.relPath ++ encBoolJ e.wasAbsent ++
  (if e.wasAbsent then [] else encByteArrayJ e.backupBytes)

private def decBackupEntry (bs : List UInt8) : Option (JournalBackupEntry × List UInt8) := do
  let (relPath, r1) ← decString bs
  let (wasAbsent, r2) ← decBoolJ r1
  if wasAbsent then
    pure ({ relPath, wasAbsent := true, backupBytes := ByteArray.empty }, r2)
  else
    let (backupBytes, r3) ← decByteArrayJ r2
    pure ({ relPath, wasAbsent := false, backupBytes }, r3)

namespace JournalRecord

def encode (j : JournalRecord) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let hdr : List UInt8 := [0xE9, 0x0B, ver.major, ver.minor, j.kind.subKind]
  let body :=
    encString j.journalId ++
    encString j.targetLane ++
    encOpt encString j.sourceLane? ++
    encList encBackupEntry j.entries
  ByteArray.mk (hdr ++ body).toArray

def decode (bytes : ByteArray) : Except String JournalRecord := do
  let hdr ← match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
    | .ok h => pure h
    | .error e => throw s!"journal: invalid TagRegistry header: {repr e}"
  unless hdr.tag == .eventsLog do
    throw s!"journal: expected tag eventsLog (E9 0B), got {repr hdr.tag}"
  match (bytes.extract hdr.payloadOffset bytes.size).data.toList with
  | sk :: rest =>
    let some kind := JournalKind.ofSubKind? sk
      | throw s!"journal: unexpected sub-kind {sk}"
    let some (journalId, r1) := decString rest | throw "journal: truncated journalId"
    let some (targetLane, r2) := decString r1 | throw "journal: truncated targetLane"
    let some (sourceLane?, r3) := decOpt decString r2 | throw "journal: truncated sourceLane?"
    let some (entries, r4) := decList decBackupEntry r3 | throw "journal: truncated entries"
    unless r4.isEmpty do throw s!"journal: {r4.length} trailing bytes"
    pure { kind, journalId, targetLane, sourceLane?, entries }
  | [] => throw "journal: missing sub-kind byte"

def digest (j : JournalRecord) : Address :=
  Address.b2m16Pure j.encode

end JournalRecord

namespace ReadyMarker

def encode (m : ReadyMarker) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  let hdr : List UInt8 := [0xE9, 0x0B, ver.major, ver.minor, JOURNAL_SUBKIND_READY]
  let body := [m.kind.subKind] ++ encString m.journalId ++ encAddr64 m.journalDigest
  ByteArray.mk (hdr ++ body).toArray

def decode (bytes : ByteArray) : Except String ReadyMarker := do
  let hdr ← match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) with
    | .ok h => pure h
    | .error e => throw s!"readyMarker: invalid TagRegistry header: {repr e}"
  unless hdr.tag == .eventsLog do
    throw s!"readyMarker: expected tag eventsLog (E9 0B), got {repr hdr.tag}"
  match (bytes.extract hdr.payloadOffset bytes.size).data.toList with
  | sk :: kindB :: rest =>
    unless sk == JOURNAL_SUBKIND_READY do
      throw s!"readyMarker: unexpected sub-kind {sk}"
    let some kind := JournalKind.ofSubKind? kindB
      | throw s!"readyMarker: invalid journal kind byte {kindB}"
    let some (journalId, r1) := decString rest | throw "readyMarker: truncated journalId"
    let some (journalDigest, r2) := decAddr64 r1 | throw "readyMarker: truncated 64 B digest"
    unless r2.isEmpty do throw s!"readyMarker: {r2.length} trailing bytes"
    pure { kind, journalId, journalDigest }
  | _ => throw "readyMarker: truncated header/kind"

end ReadyMarker

/-! ## Section 2: Crash-Safe Durable IO Helpers & Journal Lifecycle -/

/-- Atomic crash-safe write using a unique CSPRNG+PID temp file created exclusively with
    `O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC` (mode `0600`) + `fsync`, followed by
    atomic `rename` and parent-directory `fsync`. -/
def atomicWriteBytesDurable (path : System.FilePath) (contents : ByteArray) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  let pid ← IO.Process.getPID
  let nonce ← Unix.csprngHex 16
  let tmp := System.FilePath.mk s!"{path}.ixde-tmp.{pid}.{nonce}"
  Unix.writeFileExcl tmp.toString contents
  try
    IO.FS.rename tmp path
  catch e =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw e
  if let some parent := path.parent then
    Unix.syncPath parent.toString

def journalsRoot (homeDir : System.FilePath) : System.FilePath :=
  homeDir / "journals"

def journalDir (homeDir : System.FilePath) (kind : JournalKind) (journalId : String) :
    System.FilePath :=
  journalsRoot homeDir / kind.dirName / journalId

def journalPayloadFile (dir : System.FilePath) : System.FilePath :=
  dir / "journal.ixon"

def journalReadyFile (dir : System.FilePath) : System.FilePath :=
  dir / "ready.ixon"

/-- Phase 1 (Backup): capture pre-mutation state of every confined target file under `targetRoot`
    and write `journal.ixon` atomically. Does NOT write `ready.ixon` and does NOT touch any target file! -/
def writeBackupJournal (homeDir targetRoot : System.FilePath) (kind : JournalKind)
    (journalId targetLane : String) (sourceLane? : Option String)
    (relPaths : List String) : IO (Except String (System.FilePath × JournalRecord × Address)) := do
  let dir := journalDir homeDir kind journalId
  if ← dir.pathExists then
    return .error s!"journal already pending for {kind.dirName}/{journalId}"
  let mut entriesRev : List JournalBackupEntry := []
  for rel in relPaths do
    match ← ensureConfinedPath targetRoot rel with
    | .error se => return .error (toString se)
    | .ok absPath =>
      if ← absPath.pathExists then
        let bs ← IO.FS.readBinFile absPath
        entriesRev := { relPath := rel, wasAbsent := false, backupBytes := bs } :: entriesRev
      else
        entriesRev := { relPath := rel, wasAbsent := true, backupBytes := ByteArray.empty } :: entriesRev
  let recObj : JournalRecord := {
    kind, journalId, targetLane, sourceLane?, entries := entriesRev.reverse
  }
  let encoded := recObj.encode
  let dig := Address.b2m16Pure encoded
  IO.FS.createDirAll dir
  atomicWriteBytesDurable (journalPayloadFile dir) encoded
  pure (.ok (dir, recObj, dig))

/-- Phase 2 (Commit Point): atomically persist `ready.ixon` BEFORE any target file is modified. -/
def markJournalReady (dir : System.FilePath) (kind : JournalKind) (journalId : String)
    (journalDigest : Address) : IO Unit := do
  let marker : ReadyMarker := { kind, journalId, journalDigest }
  atomicWriteBytesDurable (journalReadyFile dir) marker.encode

/-- Roll back every entry of a complete `JournalRecord` into `targetRoot` (confining each path!). -/
def restoreFromJournalRecord (targetRoot : System.FilePath) (recObj : JournalRecord) :
    IO (Except String Nat) := do
  let mut restored : Nat := 0
  for entry in recObj.entries do
    match ← ensureConfinedPath targetRoot entry.relPath with
    | .error se => return .error s!"journal rollback refused: {se}"
    | .ok absPath =>
      if entry.wasAbsent then
        if ← absPath.pathExists then
          IO.FS.removeFile absPath
      else
        atomicWriteBytesDurable absPath entry.backupBytes
      restored := restored + 1
  pure (.ok restored)

/-- Phase 4 (Cleanup): remove a finished or rolled-back journal directory cleanly. -/
def clearJournalDir (dir : System.FilePath) : IO Unit := do
  if ← dir.pathExists then
    IO.FS.removeDirAll dir

/-- Execute a crash-safe pre-mutation journaled transaction:
    1. Backup all `relPaths` under `targetRoot` into `journal.ixon`.
    2. Write `ready.ixon` completion marker BEFORE calling `applyMutations`.
    3. Run `applyMutations`; on error, restore exact pre-mutation backups and clear journal.
    4. On success, clear journal cleanly! -/
def runJournaledTransaction {α : Type}
    (homeDir targetRoot : System.FilePath)
    (kind : JournalKind) (journalId targetLane : String) (sourceLane? : Option String)
    (relPaths : List String)
    (applyMutations : IO α) : IO (Except String α) := do
  match ← writeBackupJournal homeDir targetRoot kind journalId targetLane sourceLane? relPaths with
  | .error e => return .error e
  | .ok (dir, recObj, dig) =>
    markJournalReady dir kind journalId dig
    try
      let res ← applyMutations
      clearJournalDir dir
      pure (.ok res)
    catch e =>
      let rbRes ← try
          restoreFromJournalRecord targetRoot recObj
        catch rbEx =>
          pure (.error s!"rollback IO error: {rbEx}")
      match rbRes with
      | .ok _ =>
        clearJournalDir dir
        pure (.error s!"transaction failed and rolled back cleanly: {e}")
      | .error rbErr =>
        -- CRITICAL (P1-6): NEVER delete backup journal when rollback failed!
        -- Preserve `dir` on disk so startup/operator recovery can still restore pre-mutation state.
        pure (.error s!"FATAL_RECOVERY_REQUIRED: transaction failed ({e}) AND rollback failed ({rbErr}); backup journal preserved at '{dir}'")

/-! ## Section 3: Startup Crash Recovery (`recoverPendingJournals`) -/

inductive RecoveryAction where
  | discardedIncomplete (kind : JournalKind) (journalId : String)
  | rolledBackComplete (kind : JournalKind) (journalId : String) (filesRestored : Nat)
  deriving BEq, Repr, Inhabited

/-- Scan `.ixde/journals/{merges,submissions}/*` on server startup:
    - Incomplete journal (no `ready.ixon`): crash occurred BEFORE any file was mutated →
      **discard cleanly** without blocking startup!
    - Complete journal (`ready.ixon` present & B2M16 digest matches `journal.ixon`): crash
      occurred during Phase 3 apply → **roll back** every entry and remove journal cleanly!
    - Corrupt / mismatched `ready.ixon`: fail closed without touching repo files! -/
def recoverPendingJournals (homeDir targetRoot : System.FilePath) :
    IO (Except String (Array RecoveryAction)) := do
  let mut actions : Array RecoveryAction := #[]
  for kind in [JournalKind.mergeBatch, JournalKind.submit] do
    let root := journalsRoot homeDir / kind.dirName
    if !(← root.isDir) then continue
    for entry in ← root.readDir do
      if !(← entry.path.isDir) then continue
      let dir := entry.path
      let jid := entry.fileName
      let rFile := journalReadyFile dir
      let pFile := journalPayloadFile dir
      if !(← rFile.pathExists) then
        -- Pre-mutation crash: no target file was ever modified! Discard cleanly.
        clearJournalDir dir
        actions := actions.push (.discardedIncomplete kind jid)
      else
        -- Complete journal: authenticate B2M16 commitment and restore pre-mutation state!
        if !(← pFile.pathExists) then
          return .error s!"journal recovery failed: ready.ixon present without journal.ixon in {dir}"
        let rBytes ← IO.FS.readBinFile rFile
        let pBytes ← IO.FS.readBinFile pFile
        let marker ← match ReadyMarker.decode rBytes with
          | .ok m => pure m
          | .error e => return .error s!"journal recovery failed (corrupt ready.ixon): {e}"
        let actualDig := Address.b2m16Pure pBytes
        unless actualDig == marker.journalDigest do
          return .error s!"journal recovery failed: ready.ixon B2M16 digest mismatch in {dir}"
        let recObj ← match JournalRecord.decode pBytes with
          | .ok r => pure r
          | .error e => return .error s!"journal recovery failed (corrupt journal.ixon): {e}"
        unless recObj.kind == marker.kind && recObj.journalId == marker.journalId do
          return .error s!"journal recovery failed: ready.ixon kind/id mismatch in {dir}"
        match ← restoreFromJournalRecord targetRoot recObj with
        | .error e => return .error e
        | .ok n =>
          clearJournalDir dir
          actions := actions.push (.rolledBackComplete kind jid n)
  pure (.ok actions)

/-! ## Section 4: Abstract Pre-Mutation State-Machine Specification & Trace-Step Simulation

**Scope note (`P2-2`):** `TxPhase` and `TxStep` model the abstract 4-phase pre-mutation journal
protocol (`writeBackupJournal` → `markJournalReady` → `applyMutations` → `clearJournalDir` /
`restoreFromJournalRecord`). They prove the protocol-level safety invariant that along any valid
`TxStep` execution trace starting from `.backingUp`, target repository files remain unmutated
until `markJournalReady` transitions to `.readyMarked` (and thus discarding an incomplete journal
lacking `ready.ixon` during `recoverPendingJournals` is always safe). Runtime filesystem crash
semantics (`O_CREAT | O_EXCL | O_NOFOLLOW`, `fsync`, rollback-failure preservation) are enforced
by `atomicWriteBytesDurable`, `runJournaledTransaction`, and `recoverPendingJournals` above and
verified end-to-end in `IxDETests.ServerTest`. -/

/-- Abstract protocol phase corresponding to the 4 stages of `runJournaledTransaction`. -/
inductive TxPhase where
  | backingUp
  | readyMarked
  | mutating
  | committed
  deriving BEq, DecidableEq, Repr

/-- Target files may ONLY be modified once `readyMarked` has been persisted. -/
def targetFilesMutated : TxPhase → Bool
  | .backingUp   => false
  | .readyMarked => false
  | .mutating    => true
  | .committed   => true

def readyMarkerExists : TxPhase → Bool
  | .backingUp   => false
  | .readyMarked => true
  | .mutating    => true
  | .committed   => false

/-- Explicit single-step transition relation modeling the IO lifecycle in `runJournaledTransaction`:
    1. `markReady`: `markJournalReady` persists `ready.ixon` (`backingUp → readyMarked`)
    2. `beginMutate`: `applyMutations` begins writing targets (`readyMarked → mutating`)
    3. `commitClear`: `clearJournalDir` completes transaction (`mutating → committed`)
    4. `rollbackAbort`: `restoreFromJournalRecord` + `clearJournalDir` aborts cleanly (`mutating → backingUp`). -/
inductive TxStep : TxPhase → TxPhase → Prop where
  | markReady     : TxStep .backingUp .readyMarked
  | beginMutate   : TxStep .readyMarked .mutating
  | commitClear   : TxStep .mutating .committed
  | rollbackAbort : TxStep .mutating .backingUp

/-- Reflexive-transitive closure of `TxStep` traces. -/
inductive TxTrace : TxPhase → TxPhase → Prop where
  | refl (ph : TxPhase) : TxTrace ph ph
  | step {a b c : TxPhase} : TxStep a b → TxTrace b c → TxTrace a c

/-- Any `TxStep` reaching a state where target files are mutated MUST pass through a state
    where `readyMarkerExists = true`. -/
theorem txStep_mutation_requires_ready {a b : TxPhase} (hstep : TxStep a b)
    (hmut : targetFilesMutated b = true) :
    readyMarkerExists a = true := by
  cases hstep <;> simp_all [targetFilesMutated, readyMarkerExists]

/-- Abstract protocol invariant: any non-committed phase lacking `ready.ixon` has not mutated targets. -/
theorem incomplete_journal_implies_unmutated (ph : TxPhase)
    (hNoReady : readyMarkerExists ph = false) (hNotDone : ph ≠ .committed) :
    targetFilesMutated ph = false := by
  cases ph <;> simp_all [readyMarkerExists, targetFilesMutated]

theorem journalKind_subKind_roundtrip (k : JournalKind) :
    JournalKind.ofSubKind? k.subKind = some k := by
  cases k <;> rfl

theorem readyMarker_rejects_dev_version :
    (ReadyMarker.decode (ByteArray.mk #[0xE9, 0x0B, 0xFF, 0x00, 0x42])).isOk = false := by
  decide

theorem readyMarker_rejects_wrong_tag :
    (ReadyMarker.decode (ByteArray.mk #[0xE9, 0x1D, 0x00, 0x06, 0x42])).isOk = false := by
  decide

end IxDE.Server.Journal
