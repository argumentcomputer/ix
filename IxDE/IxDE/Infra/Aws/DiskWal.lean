import Ix.Address
import IxDE.Infra.Spec
import IxDE.Infra.Aws.SigV4

/-!
# `IxDE.Infra.Aws.DiskWal` — Crash-Safe E0 `PendingBoundary` Disk WAL (`E9 23`)

Persists canonical binary `E9 23` `InfraWalEntry` records with atomic
`write-tmp -> fsync(file) -> rename -> fsync(dir)` durability (ZERO JSON, ZERO `partial`):
- **Full `64 B` (`128`-hex) `B2M16` digest** in entry filenames (`wal_<128-hex>_<step>.e923`),
  NEVER a 96-bit truncated hash (closes P1-13!).
- **Identity verification on read:** `readEntry` verifies `entry.leaseId == leaseId` AND
  `entry.stepIdx == stepIdx` fail-closed!
- **Propagates directory `fsync` errors** (NEVER swallows `sync_all` failures!).
- **Collision-free temp filenames** combining monotonic nanosecond clock + counter + retry
  (prevents PID-reuse stale-tmp crashes!).
- **`loadAll` validates regular files only** (`mdata.type == .file`, skipping dirs/symlinks).

Standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.Infra.Aws

open IxDE.Infra

/-- Durable path-sync hook (default executes OS `sync <path>` calling `fsync(file/dir)`
    and propagating any non-zero exit code fail-closed!). Injectable for fault tests. -/
abbrev PathSyncFn := System.FilePath → IO (Except String Unit)

/-- Default OS-level `fsync` barrier for a regular file or directory (`P2-8`):
    - Rejects symlinks via `symlinkMetadata` BEFORE invoking `sync` (symlink-safe!).
    - Prefers absolute `/usr/bin/sync` or `/bin/sync` over `PATH` lookup.
    - Propagates any non-zero exit code fail-closed! -/
def osFsyncPath (path : System.FilePath) : IO (Except String Unit) := do
  try
    let md ← path.symlinkMetadata
    if md.type != .file && md.type != .dir then
      return .error s!"wal: refusing to fsync non-regular/non-dir path (type={repr md.type}): {path}"
    let syncCmd ←
      if ← (System.FilePath.mk "/usr/bin/sync").pathExists then pure "/usr/bin/sync"
      else if ← (System.FilePath.mk "/bin/sync").pathExists then pure "/bin/sync"
      else pure "sync"
    let out ← IO.Process.output { cmd := syncCmd, args := #["--", path.toString] }
    if out.exitCode != 0 then
      return .error s!"wal: fsync failed for {path}: exit={out.exitCode} stderr={out.stderr.trimAscii}"
    return .ok ()
  catch e =>
    return .error s!"wal: fsync invocation failed for {path}: {e}"

/-- Atomic on-disk WAL storing canonical binary `E9 23` `InfraWalEntry` files. -/
structure DiskWal where
  dir       : System.FilePath
  nonceRef  : IO.Ref Nat
  fsyncPath : PathSyncFn := osFsyncPath

namespace DiskWal

private def padStepIdx (stepIdx : UInt64) : String :=
  let s := toString stepIdx.toNat
  if s.length >= 6 then s
  else String.ofList (List.replicate (6 - s.length) '0') ++ s

/-- Open or create a WAL directory. -/
def openDir (dir : System.FilePath) (fsyncPath : PathSyncFn := osFsyncPath) :
    IO (Except String DiskWal) := do
  try
    IO.FS.createDirAll dir
    let nonceRef ← IO.mkRef 1
    return .ok { dir, nonceRef, fsyncPath }
  catch e =>
    return .error s!"wal: create dir {dir} failed: {e}"

/-- Deterministic canonical filename for `(leaseId, stepIdx)` using the FULL `64 B`
    (`128`-hex) `B2M16` digest of `leaseId` (prevents path traversal and hash truncation!). -/
def entryPath (wal : DiskWal) (leaseId : String) (stepIdx : UInt64) : System.FilePath :=
  let keyHash := bytesToHexLower (Address.b2m16Pure leaseId.toUTF8).hash
  wal.dir / s!"wal_{keyHash}_{padStepIdx stepIdx}.e923"

/-- Atomically persist an `E9 23` `InfraWalEntry` BEFORE dispatching any mutating AWS call:
    `create-unique-tmp (O_EXCL retry) -> write -> flush -> fsync(file) -> rename -> fsync(dir)`.
    Propagates EVERY error including directory `fsync` failures! -/
def writeEntry (wal : DiskWal) (entry : InfraWalEntry) : IO (Except String System.FilePath) := do
  let bytes := entry.encode
  let finalPath := wal.entryPath entry.leaseId entry.stepIdx
  let nanos ← IO.monoNanosNow
  -- Atomically create a guaranteed-fresh sibling temp file via `.writeNew` (`O_CREAT|O_EXCL`),
  -- retrying on collision (closes P2-8 TOCTOU race!).
  let mut created? : Option (System.FilePath × IO.FS.Handle) := none
  let mut lastCreateErr : String := "exhausted temp-file attempts"
  for _ in [:32] do
    let nonce ← wal.nonceRef.modifyGet fun n => (n, n + 1)
    let cand := wal.dir / s!".wal_tmp_{nanos}_{nonce}.tmp"
    try
      let h ← IO.FS.Handle.mk cand .writeNew
      created? := some (cand, h)
      break
    catch e =>
      lastCreateErr := toString e
  let some (tmpPath, h) := created?
    | return .error s!"wal: failed to allocate fresh temporary path in {wal.dir}: {lastCreateErr}"

  try
    h.write bytes
    h.flush
  catch e =>
    try IO.FS.removeFile tmpPath catch _ => pure ()
    return .error s!"wal: write temp {tmpPath} failed: {e}"

  -- 1. Durability barrier on temp file BEFORE rename.
  match ← wal.fsyncPath tmpPath with
  | .error e =>
      try IO.FS.removeFile tmpPath catch _ => pure ()
      return .error s!"wal: file fsync failed: {e}"
  | .ok () => pure ()

  -- 2. Atomic POSIX rename over final WAL path.
  try
    IO.FS.rename tmpPath finalPath
  catch e =>
    try IO.FS.removeFile tmpPath catch _ => pure ()
    return .error s!"wal: atomic rename {tmpPath} -> {finalPath} failed: {e}"

  -- 3. Durability barrier on parent directory metadata (NEVER swallowed!).
  match ← wal.fsyncPath wal.dir with
  | .error e => return .error s!"wal: directory fsync failed: {e}"
  | .ok () => return .ok finalPath

/-- Read, decode, and identity-verify one `E9 23` WAL entry fail-closed. -/
def readEntry (wal : DiskWal) (leaseId : String) (stepIdx : UInt64) :
    IO (Except String (Option InfraWalEntry)) := do
  let path := wal.entryPath leaseId stepIdx
  if !(← path.pathExists) then
    return .ok none
  let bytes ←
    try
      IO.FS.readBinFile path
    catch e =>
      return .error s!"wal: read {path} failed: {e}"
  match InfraWalEntry.decode bytes with
  | .error e => return .error s!"wal: decode {path} failed: {e}"
  | .ok entry =>
      if entry.leaseId != leaseId || entry.stepIdx != stepIdx then
        return .error s!"wal: identity mismatch in {path}: expected ({leaseId}, {stepIdx}), got ({entry.leaseId}, {entry.stepIdx})"
      return .ok (some entry)

private def insertSortedPath (p : System.FilePath) : List System.FilePath → List System.FilePath
  | [] => [p]
  | q :: qs => if p.toString < q.toString then p :: q :: qs else q :: insertSortedPath p qs

/-- Load and validate all committed regular `.e923` WAL entries in deterministic sorted order. -/
def loadAll (wal : DiskWal) : IO (Except String (List InfraWalEntry)) := do
  let entries ←
    try
      wal.dir.readDir
    catch e =>
      return .error s!"wal: readDir {wal.dir} failed: {e}"
  let mut paths : List System.FilePath := []
  for de in entries do
    let p := de.path
    if de.fileName.endsWith ".e923" then
      let mdata? ←
        try
          pure (some (← p.symlinkMetadata))
        catch _ => pure none
      match mdata? with
      | some md =>
          if md.type == .file then
            paths := insertSortedPath p paths
      | none => pure ()
  let mut out : Array InfraWalEntry := #[]
  for p in paths do
    let bytes ←
      try
        IO.FS.readBinFile p
      catch e =>
        return .error s!"wal: read {p} failed: {e}"
    match InfraWalEntry.decode bytes with
    | .error e => return .error s!"wal: decode {p} failed: {e}"
    | .ok entry =>
        let expectedPath := wal.entryPath entry.leaseId entry.stepIdx
        if p != expectedPath then
          return .error s!"wal: filename/identity mismatch in {p}: expected {expectedPath}"
        out := out.push entry
  return .ok out.toList

/-- Find the latest WAL entry matching `leaseId` (by highest `stepIdx`). -/
def findByLease (wal : DiskWal) (leaseId : String) :
    IO (Except String (Option InfraWalEntry)) := do
  match ← wal.loadAll with
  | .error e => return .error e
  | .ok all =>
      let matching := all.filter (fun e => e.leaseId == leaseId)
      let best := matching.foldl (fun acc e =>
        match acc with
        | none => some e
        | some cur => if e.stepIdx >= cur.stepIdx then some e else some cur) none
      return .ok best

end DiskWal

end IxDE.Infra.Aws
