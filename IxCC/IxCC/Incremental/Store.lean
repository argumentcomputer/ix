import IxCC.Incremental.Key
import Std.Time.DateTime.Timestamp

/-!
# Content-Addressed On-Disk Cache Store (`IxCC.Incremental.Store`)

Hardened, sharded, atomic, HMAC-authenticated on-disk store for producer-side
incremental compilation artifacts:

- **Layout:** `<cacheDir>/v2/<kind.dirName>/<hex[0..2]>/<hex[0..128]>.ixcc`
  (256-bucket prefix sharding prevents ext4 directory bottlenecks even at
  100,000+ cached functions).
- **Authentication & Integrity (`HMAC-B2M16`):** By default (`useAutoKey := true`),
  every entry is authenticated with a 256-bit per-cache-directory secret key
  (`IXCC_CACHE_KEY` env var if set, else `<cacheDir>/.ixcc-cache.key` created
  atomically with mode `0600` via `Mode.writeNew` + `IO.FS.renameIfNew`).
  Every read verifies magic, `schemaVersion = 2`, artifact kind, auth mode,
  64-byte cache key, exact payload length (`< 2^64`), and 64-byte `HMAC-B2M16`
  tag before decoding.
- **Filesystem Hardening:**
  - Refuses symlinks and non-regular files on cache root, shard subdirs, key
    files, and entry files (`symlinkMetadata` checked before and after reads).
  - Enforces a strict pre-read file-size cap (`maxEntryBytes`, default `64 MiB`)
    and bounded chunked reading (immune to `/dev/zero`, FIFOs, and TOCTOU swaps).
  - Creates cache-owned subdirectories with mode `0700` and writes temporary
    files with `Mode.writeNew` (`O_WRONLY | O_CREAT | O_EXCL`, refusing symlinks
    and existing files atomically), mode `0600`, and a 128-bit CSPRNG nonce
    (`IO.getRandomBytes 16`, safe across PID namespaces and concurrent workers),
    publishing atomically via POSIX `rename`.
  - Distinguishes missing entries (`.miss`), authentication/decode failures
    (`.corrupt`), and filesystem permission/symlink/I/O failures (`.ioError`).
  - Prunes stale `.tmp.*` files left behind by killed/crashed runs.
- **Producer-only:** Never imported or invoked by `Recheck.run`, `RcReplay`,
  `Verify`, `check-cert`, or `verify-exe`.
-/

set_option autoImplicit false

namespace IxCC.Incremental.Store

open System
open IxCC.Crypto.B2M16
open IxCC.Incremental.Codec
  (ArtifactKind envelopeHeaderSize wrapEntryKeyed unwrapEntryKeyed)
open IxCC.Incremental.Key (CacheKey)

/-- Default strict upper bound on any single on-disk cache entry (`64 MiB`). -/
def defaultMaxEntryBytes : Nat := 64 * 1024 * 1024

/-- Default age threshold (`3600` seconds) for cleaning up stale `.tmp.*` files. -/
def defaultStaleTempSecs : Int := 3600

/-- Per-cache-directory secret HMAC key filename (mode `0600`). -/
def cacheKeyFileName : String := ".ixcc-cache.key"

private def mode0600 : IO.FileRight :=
  { user := { read := true, write := true } }

private def mode0700 : IO.FileRight :=
  { user := { read := true, write := true, execution := true } }

private def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

private def bytesToHex (bs : ByteArray) : String := Id.run do
  let mut s := ""
  for i in [:bs.size] do
    let b := bs[i]!
    s := s.push (hexDigit (b >>> 4))
    s := s.push (hexDigit (b &&& 0x0F))
  return s

/-- Per-stage incremental cache accounting. -/
structure StageStats where
  hits : Nat := 0
  misses : Nat := 0
  corrupt : Nat := 0
  ioErrors : Nat := 0
  writes : Nat := 0
  wallMs : Nat := 0
  deriving DecidableEq, BEq, Repr, Inhabited

namespace StageStats

def total (s : StageStats) : Nat := s.hits + s.misses

def add (a b : StageStats) : StageStats :=
  { hits := a.hits + b.hits
    misses := a.misses + b.misses
    corrupt := a.corrupt + b.corrupt
    ioErrors := a.ioErrors + b.ioErrors
    writes := a.writes + b.writes
    wallMs := a.wallMs + b.wallMs }

def hitRateTenths (s : StageStats) : Nat :=
  let t := s.total
  if t == 0 then 0 else (s.hits * 1000) / t

def hitRateStr (s : StageStats) : String :=
  if s.total == 0 then "n/a"
  else
    let tenths := s.hitRateTenths
    s!"{tenths / 10}.{tenths % 10}%"

def render (label : String) (s : StageStats) : String :=
  let cStr := if s.corrupt > 0 then s!", corrupt={s.corrupt}" else ""
  let ioStr := if s.ioErrors > 0 then s!", io-errors={s.ioErrors}" else ""
  s!"{label}: hits={s.hits}, misses={s.misses} ({s.hitRateStr}{cStr}{ioStr}, writes={s.writes}), wall={s.wallMs} ms"

end StageStats

/-- Aggregate cache & stage timing statistics across an incremental build. -/
structure CacheStats where
  anf : StageStats := {}
  lirOpt : StageStats := {}
  xvSelect : StageStats := {}
  xvAllocStack : StageStats := {}
  backendCombined : StageStats := {}
  frontMs : Nat := 0
  layFinishMs : Nat := 0
  totalMs : Nat := 0
  stageBreakdown : Array (String × Nat) := #[]
  deriving DecidableEq, BEq, Repr, Inhabited

namespace CacheStats

def allStages (s : CacheStats) : StageStats :=
  s.anf.add (s.lirOpt.add (s.xvSelect.add (s.xvAllocStack.add s.backendCombined)))

def totalHits (s : CacheStats) : Nat := s.allStages.hits
def totalMisses (s : CacheStats) : Nat := s.allStages.misses
def totalCorrupt (s : CacheStats) : Nat := s.allStages.corrupt
def totalIoErrors (s : CacheStats) : Nat := s.allStages.ioErrors
def totalWrites (s : CacheStats) : Nat := s.allStages.writes

/-- Primary per-function back-end hit count (combined or split select+alloc/stack). -/
def backendHits (s : CacheStats) : Nat :=
  s.backendCombined.hits + s.xvSelect.hits + s.xvAllocStack.hits

def backendMisses (s : CacheStats) : Nat :=
  s.backendCombined.misses + s.xvSelect.misses + s.xvAllocStack.misses

def renderLines (s : CacheStats) : Array String := Id.run do
  let agg := s.allStages
  let cStr := if agg.corrupt > 0 then s!", corrupt={agg.corrupt}" else ""
  let ioStr := if agg.ioErrors > 0 then s!", io-errors={agg.ioErrors}" else ""
  let mut lines := #[
    s!"cache: hits={agg.hits}, misses={agg.misses}, hit-rate={agg.hitRateStr}{cStr}{ioStr}, writes={agg.writes}"
  ]
  if s.anf.total > 0 then
    lines := lines.push s!"  {s.anf.render "anf-const"}"
  if s.lirOpt.total > 0 then
    lines := lines.push s!"  {s.lirOpt.render "lir-opt"}"
  if s.backendCombined.total > 0 then
    lines := lines.push s!"  {s.backendCombined.render "backend-fn"}"
  if s.xvSelect.total > 0 then
    lines := lines.push s!"  {s.xvSelect.render "xv-select"}"
  if s.xvAllocStack.total > 0 then
    lines := lines.push s!"  {s.xvAllocStack.render "xv-alloc-stack"}"
  lines := lines.push
    s!"stages: front={s.frontMs} ms, lir-opt={s.lirOpt.wallMs} ms, \
      backend-fn={s.backendCombined.wallMs + s.xvSelect.wallMs + s.xvAllocStack.wallMs} ms, \
      lay+finish={s.layFinishMs} ms, total={s.totalMs} ms"
  if !s.stageBreakdown.isEmpty then
    let parts := s.stageBreakdown.toList.map fun (lbl, ms) => s!"{lbl}={ms}ms"
    lines := lines.push s!"profile: {", ".intercalate parts}"
  return lines

end CacheStats

/-- Configuration of an on-disk incremental cache directory. -/
structure CacheConfig where
  dir : FilePath
  readOnly : Bool := false
  /-- Hard pre-read size cap per entry file (default `64 MiB`). -/
  maxEntryBytes : Nat := defaultMaxEntryBytes
  /-- Explicit secret key for `HMAC-B2M16` entry authentication. When `none` and
  `useAutoKey = true`, resolved automatically from `IXCC_CACHE_KEY` or
  `<dir>/.ixcc-cache.key` (mode `0600`). -/
  hmacKey? : Option ByteArray := none
  /-- Automatically resolve or atomically create `<dir>/.ixcc-cache.key` (`0600`) for
  keyed `HMAC-B2M16` entry authentication. Set `false` only to opt into unkeyed `B2M16`. -/
  useAutoKey : Bool := true
  deriving Inhabited

/-- Redacted `Repr` instance that never leaks secret HMAC key material. -/
instance : Repr CacheConfig where
  reprPrec cfg _ :=
    let keyStr := match cfg.hmacKey? with
      | some _ => "some <redacted>"
      | none => "none"
    s!"\{ dir := {repr cfg.dir}, readOnly := {repr cfg.readOnly}, \
      maxEntryBytes := {cfg.maxEntryBytes}, hmacKey? := {keyStr}, \
      useAutoKey := {repr cfg.useAutoKey} }"

/-- Result of attempting to load and authenticate a cached entry. -/
inductive ReadOutcome (α : Type) where
  | hit (val : α)
  | miss
  | corrupt
  | ioError (msg : String)
  deriving Repr

/-- Sharded shard directory `<dir>/v2/<kind.dirName>/<hex[0..2]>`. -/
def shardDirOf (dir : FilePath) (kind : ArtifactKind) (key : CacheKey) : FilePath :=
  let hex := key.toHex
  let shard := (hex.take 2).toString
  dir / "v2" / kind.dirName / shard

/-- Sharded entry path `<dir>/v2/<kind.dirName>/<hex[0..2]>/<hex>.ixcc`. -/
def entryPath (dir : FilePath) (kind : ArtifactKind) (key : CacheKey) : FilePath :=
  let hex := key.toHex
  let shard := (hex.take 2).toString
  dir / "v2" / kind.dirName / shard / s!"{hex}.ixcc"

/-- Path of the per-cache-directory `0600` HMAC key file `<dir>/.ixcc-cache.key`. -/
def cacheKeyPath (dir : FilePath) : FilePath :=
  dir / cacheKeyFileName

private def removeQuiet (p : FilePath) : IO Unit := do
  let _ ← (IO.FS.removeFile p).toBaseIO
  pure ()

/-- Read at most `maxBytes + 1` bytes from `h` using fuel-bounded chunked reads
(immune to `/dev/zero`, FIFOs, or growing files during TOCTOU races; zero `partial`). -/
private def readHandleBoundedLoop (h : IO.FS.Handle) (limit : Nat) :
    Nat → ByteArray → IO ByteArray
  | 0, acc => pure acc
  | fuel + 1, acc => do
      if acc.size ≥ limit then
        pure acc
      else
        let want := min 65536 (limit - acc.size)
        let chunk ← h.read want.toUSize
        if chunk.isEmpty then
          pure acc
        else
          readHandleBoundedLoop h limit fuel (acc ++ chunk)

/-- Open and read a regular non-symlink file capped at `maxBytes` bytes, checking
`symlinkMetadata` both before and after reading to close TOCTOU symlink-swap windows.
Returns `.error none` if missing (`ENOENT`), `.error (some msg)` on permission/symlink/I/O
errors, or `.ok (some bytes)` when valid (`≤ maxBytes`) and `.ok none` when oversized. -/
private def readRegularFileBounded (path : FilePath) (maxBytes : Nat) :
    IO (Except (Option String) (Option ByteArray)) := do
  match ← path.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return .error none
  | .error e => return .error (some (toString e))
  | .ok m =>
      if m.type != .file then
        return .error (some s!"{path}: refusing non-regular cache file (symlink or special file)")
      if m.byteSize.toNat > maxBytes then
        return .ok none
      match ← (IO.FS.Handle.mk path .read).toBaseIO with
      | .error (.noFileOrDirectory ..) => return .error none
      | .error e => return .error (some (toString e))
      | .ok h =>
          let fuel := (maxBytes / 65536) + 4
          match ← (readHandleBoundedLoop h (maxBytes + 1) fuel .empty).toBaseIO with
          | .error e => return .error (some (toString e))
          | .ok raw =>
              if raw.size > maxBytes then
                return .ok none
              match ← path.symlinkMetadata.toBaseIO with
              | .ok m2 =>
                  if m2.type != .file then
                    return .error (some s!"{path}: file type changed during read")
                  return .ok (some raw)
              | .error (.noFileOrDirectory ..) => return .error none
              | .error e => return .error (some (toString e))

/-- Verify `dir` is an existing non-symlink directory, optionally creating it with mode `0700`.
Returns `.error none` when absent and `allowCreate = false`, or `.error (some msg)` on
symlink/type/permission errors. -/
private def ensureRootDirSafe (dir : FilePath) (allowCreate : Bool) :
    IO (Except (Option String) Unit) := do
  match ← dir.symlinkMetadata.toBaseIO with
  | .ok m =>
      if m.type == .dir then return .ok ()
      else return .error (some s!"{dir}: refusing symlink or non-directory cache root")
  | .error (.noFileOrDirectory ..) =>
      if !allowCreate then return .error none
      if let some parent := dir.parent then
        if !parent.toString.isEmpty then
          let _ ← (IO.FS.createDirAll parent).toBaseIO
      match ← (IO.FS.createDir dir).toBaseIO with
      | .ok () =>
          let _ ← (IO.setAccessRights dir mode0700).toBaseIO
          match ← dir.symlinkMetadata.toBaseIO with
          | .ok m2 =>
              if m2.type == .dir then return .ok ()
              else return .error (some s!"{dir}: cache root is not a directory after create")
          | .error e => return .error (some (toString e))
      | .error (.alreadyExists ..) =>
          match ← dir.symlinkMetadata.toBaseIO with
          | .ok m2 =>
              if m2.type == .dir then return .ok ()
              else return .error (some s!"{dir}: refusing symlink or non-directory cache root")
          | .error e => return .error (some (toString e))
      | .error e => return .error (some (toString e))
  | .error e => return .error (some (toString e))

/-- Verify a cache-owned child directory is a real non-symlink `.dir`, optionally creating it
with mode `0700`. Never traverses or follows symlinks. -/
private def ensureChildDirSafe (dir : FilePath) (allowCreate : Bool) :
    IO (Except (Option String) Unit) := do
  match ← dir.symlinkMetadata.toBaseIO with
  | .ok m =>
      if m.type == .dir then return .ok ()
      else return .error (some s!"{dir}: refusing symlink or non-directory cache subdirectory")
  | .error (.noFileOrDirectory ..) =>
      if !allowCreate then return .error none
      match ← (IO.FS.createDir dir).toBaseIO with
      | .ok () =>
          let _ ← (IO.setAccessRights dir mode0700).toBaseIO
          match ← dir.symlinkMetadata.toBaseIO with
          | .ok m2 =>
              if m2.type == .dir then return .ok ()
              else return .error (some s!"{dir}: subdirectory is not a directory after create")
          | .error e => return .error (some (toString e))
      | .error (.alreadyExists ..) =>
          match ← dir.symlinkMetadata.toBaseIO with
          | .ok m2 =>
              if m2.type == .dir then return .ok ()
              else return .error (some s!"{dir}: refusing symlink or non-directory cache subdirectory")
          | .error e => return .error (some (toString e))
      | .error e => return .error (some (toString e))
  | .error e => return .error (some (toString e))

/-- Verify (and optionally create with `0700`) every directory component from `dir` down to
`<dir>/v2/<kind>/<shard>`, refusing symlinks at every level. -/
private def ensureShardChainSafe (dir : FilePath) (kind : ArtifactKind) (shard : String)
    (allowCreate : Bool) : IO (Except (Option String) FilePath) := do
  match ← ensureRootDirSafe dir allowCreate with
  | .error e => return .error e
  | .ok () =>
      let v2Dir := dir / "v2"
      match ← ensureChildDirSafe v2Dir allowCreate with
      | .error e => return .error e
      | .ok () =>
          let kindDir := v2Dir / kind.dirName
          match ← ensureChildDirSafe kindDir allowCreate with
          | .error e => return .error e
          | .ok () =>
              let sDir := kindDir / shard
              match ← ensureChildDirSafe sDir allowCreate with
              | .error e => return .error e
              | .ok () => return .ok sDir

/-- Distinguished failure categories when resolving `<dir>/.ixcc-cache.key` (`P2-1`):
`ioError` for symlink, hard-link, non-`0600` mode, permission, or OS I/O errors;
`corrupt` for missing/oversized/malformed key contents. -/
private inductive KeyResolveError where
  | ioError (msg : String)
  | corrupt (msg : String)

/-- Verify a pre-existing key file is a regular, non-symlink, single-link file with exact
POSIX mode `0600` (`P2-1`). Returns `.error none` if absent (`ENOENT`), or
`.error (some msg)` on symlink/hardlink/non-`0600`/permission/stat errors. -/
private def checkKeyFileMode0600 (kp : FilePath) : IO (Except (Option String) Unit) := do
  match ← kp.symlinkMetadata.toBaseIO with
  | .error (.noFileOrDirectory ..) => return .error none
  | .error e => return .error (some (toString e))
  | .ok m =>
      if m.type != .file then
        return .error (some s!"{kp}: refusing non-regular cache key file (symlink or special file)")
      if m.numLinks != 1 then
        return .error (some s!"{kp}: refusing hard-linked cache key file (nlink={m.numLinks})")
      let statArgs : Array String :=
        if System.Platform.isOSX then #["-f", "%Lp", "--", kp.toString]
        else #["-c", "%a", "--", kp.toString]
      match ← (IO.Process.output { cmd := "stat", args := statArgs }).toBaseIO with
      | .error e => return .error (some s!"{kp}: failed to verify key file mode: {e}")
      | .ok out =>
          if out.exitCode != 0 then
            return .error (some s!"{kp}: stat failed (rc={out.exitCode}): {out.stderr.trimAscii}")
          let modeStr := out.stdout.trimAscii.toString
          if modeStr != "600" then
            return .error (some s!"{kp}: refusing cache key file with mode {modeStr} (expected 0600)")
          return .ok ()

private def readKeyFile (kp : FilePath) : IO (Except (Option KeyResolveError) ByteArray) := do
  match ← checkKeyFileMode0600 kp with
  | .error none => return .error none
  | .error (some msg) => return .error (some (.ioError msg))
  | .ok () =>
      match ← readRegularFileBounded kp 64 with
      | .error none => return .error none
      | .error (some msg) => return .error (some (.ioError msg))
      | .ok none => return .error (some (.corrupt s!"{kp}: oversized cache key file"))
      | .ok (some bs) =>
          if bs.size < 32 || bs.size > 64 then
            return .error (some (.corrupt s!"{kp}: invalid cache key length ({bs.size} bytes, expected 32..64)"))
          match ← checkKeyFileMode0600 kp with
          | .ok () => return .ok bs
          | .error none => return .error none
          | .error (some msg) => return .error (some (.ioError msg))

/-- Resolve the `HMAC-B2M16` authentication key for `cfg`.
- If `cfg.hmacKey?` is already populated, returns it with zero syscalls.
- If `!cfg.useAutoKey`, returns `.ok none` (explicit unkeyed `B2M16` mode).
- Otherwise checks `IXCC_CACHE_KEY`, else loads `<dir>/.ixcc-cache.key` (verifying regular
  non-symlink, single hard-link, and exact `0600` mode bits), or (when `allowCreate && !cfg.readOnly`)
  atomically creates a 256-bit CSPRNG key with `Mode.writeNew`, mode `0600`, and
  `IO.FS.renameIfNew` (race-safe across concurrent `--workers`). -/
private def resolveMacKey (cfg : CacheConfig) (allowCreate : Bool) :
    IO (Except KeyResolveError (Option ByteArray)) := do
  if let some k := cfg.hmacKey? then
    return .ok (some k)
  if !cfg.useAutoKey then
    return .ok none
  if let some envVal ← IO.getEnv "IXCC_CACHE_KEY" then
    if !envVal.isEmpty then
      return .ok (some (root envVal.toUTF8).toBytes)
  let canCreate := allowCreate && !cfg.readOnly
  match ← ensureRootDirSafe cfg.dir canCreate with
  | .error none => return .error (.corrupt "cache directory does not exist")
  | .error (some msg) => return .error (.ioError msg)
  | .ok () =>
      let kp := cacheKeyPath cfg.dir
      match ← readKeyFile kp with
      | .ok k => return .ok (some k)
      | .error (some err) => return .error err
      | .error none =>
          if !canCreate then
            return .error (.corrupt s!"{kp}: missing cache HMAC key")
          let keyBytes ← IO.getRandomBytes 32
          if keyBytes.size != 32 then
            return .error (.ioError "getRandomBytes returned insufficient key entropy")
          let nonce ← IO.getRandomBytes 16
          let pid ← IO.Process.getPID
          let stamp ← IO.monoNanosNow
          let tmpKey := cfg.dir / s!"{cacheKeyFileName}.tmp.{pid}.{stamp}.{bytesToHex nonce}"
          match ← (IO.FS.Handle.mk tmpKey .writeNew).toBaseIO with
          | .error e => return .error (.ioError (toString e))
          | .ok h =>
              match ← (do
                IO.setAccessRights tmpKey mode0600
                h.write keyBytes
                h.flush).toBaseIO with
              | .error e =>
                  removeQuiet tmpKey
                  return .error (.ioError (toString e))
              | .ok () =>
                  match ← (IO.FS.renameIfNew tmpKey kp).toBaseIO with
                  | .ok () => return .ok (some keyBytes)
                  | .error (.alreadyExists ..) =>
                      removeQuiet tmpKey
                      match ← readKeyFile kp with
                      | .ok k => return .ok (some k)
                      | .error (some err) => return .error err
                      | .error none => return .error (.ioError s!"{kp}: vanished after race")
                  | .error e =>
                      removeQuiet tmpKey
                      return .error (.ioError (toString e))

private def isTempFileName (name : String) : Bool :=
  (name.splitOn ".tmp.").length > 1

private def pruneTempLoop (nowSecs maxAgeSecs : Int) :
    Nat → FilePath → Nat → IO Nat
  | 0, _, _ => pure 0
  | _, _, 0 => pure 0
  | depth + 1, dir, budget => do
      match ← dir.symlinkMetadata.toBaseIO with
      | .ok m =>
          if m.type != .dir then return 0
          match ← dir.readDir.toBaseIO with
          | .error _ => return 0
          | .ok entries =>
              let mut removed : Nat := 0
              for entry in entries do
                if removed ≥ budget then break
                let p := entry.path
                match ← p.symlinkMetadata.toBaseIO with
                | .ok em =>
                    if em.type == .file && isTempFileName entry.fileName then
                      if nowSecs - em.modified.sec ≥ maxAgeSecs then
                        if let .ok () ← (IO.FS.removeFile p).toBaseIO then
                          removed := removed + 1
                    else if em.type == .dir && depth > 0 then
                      let sub ← pruneTempLoop nowSecs maxAgeSecs depth p (budget - removed)
                      removed := removed + sub
                | .error _ => pure ()
              return removed
      | .error _ => pure 0

/-- Best-effort bounded cleanup of stale `.tmp.*` files left behind by crashed/killed runs
under `dir` (and `<dir>/v2`). Never follows symlinks and never deletes non-temporary files.
Returns the number of stale temporary files removed. -/
def pruneStaleTempFiles (dir : FilePath) (maxAgeSecs : Int := defaultStaleTempSecs)
    (maxRemovals : Nat := 1024) : IO Nat := do
  let nowSecs : Int := (← Std.Time.Timestamp.now).val.second.val
  let mut removed := 0
  match ← dir.symlinkMetadata.toBaseIO with
  | .ok m =>
      if m.type != .dir then return 0
      -- Prune stale key temp files in cache root (depth 1: files only)
      removed := removed + (← pruneTempLoop nowSecs maxAgeSecs 1 dir maxRemovals)
      -- Prune stale artifact temp files under `<dir>/v2/<kind>/<shard>/` (depth 4)
      if removed < maxRemovals then
        let v2Dir := dir / "v2"
        removed := removed + (← pruneTempLoop nowSecs maxAgeSecs 4 v2Dir (maxRemovals - removed))
      return removed
  | .error _ => return 0

/-- Prepare a `CacheConfig` once before launching parallel workers: resolves (or atomically
creates with `0600`) the per-cache-dir HMAC key so all parallel workers authenticate with the
exact same key in O(1) without per-entry key-file I/O, and performs best-effort cleanup of
stale `.tmp.*` files. Never throws. -/
def prepareCache (cfg : CacheConfig) : IO CacheConfig := do
  let cfg' ← match ← resolveMacKey cfg (!cfg.readOnly) with
    | .ok (some k) => pure { cfg with hmacKey? := some k }
    | _ => pure cfg
  if !cfg'.readOnly then
    let _ ← (pruneStaleTempFiles cfg'.dir defaultStaleTempSecs 256).toBaseIO
  return cfg'

/-- Read, authenticate (`HMAC-B2M16` / `B2M16` envelope + embedded key/kind/authMode/length),
and decode one entry. Never throws:
- missing entry or missing shard dir → `.miss`,
- symlink, non-regular file, or permission/I/O error → `.ioError msg`,
- oversized entry (`> cfg.maxEntryBytes`), truncated entry, bad MAC/digest, wrong kind/key,
  or malformed payload → `.corrupt`. -/
def readEntry {α : Type} (cfg : CacheConfig) (kind : ArtifactKind) (key : CacheKey)
    (decode : ByteArray → Option α) : IO (ReadOutcome α) := do
  let hex := key.toHex
  let shard := (hex.take 2).toString
  match ← ensureShardChainSafe cfg.dir kind shard false with
  | .error none => return .miss
  | .error (some msg) => return .ioError msg
  | .ok sDir =>
      let path := sDir / s!"{hex}.ixcc"
      match ← readRegularFileBounded path cfg.maxEntryBytes with
      | .error none => return .miss
      | .error (some msg) => return .ioError msg
      | .ok none => return .corrupt
      | .ok (some raw) =>
          if raw.size < envelopeHeaderSize then
            return .corrupt
          match ← resolveMacKey cfg false with
          | .error (.ioError msg) => return .ioError msg
          | .error (.corrupt _) => return .corrupt
          | .ok macKey? =>
              match unwrapEntryKeyed macKey? kind key raw >>= decode with
              | some val => return .hit val
              | none => return .corrupt

/-- Atomically write a self-validating `HMAC-B2M16`-wrapped cache entry via `Mode.writeNew`
(`O_WRONLY | O_CREAT | O_EXCL`), mode `0600`, 128-bit CSPRNG temp nonce, and POSIX `rename`.
Refuses symlinks at every path component and refuses payloads exceeding `cfg.maxEntryBytes`
or `UInt64.size`. Never throws: returns `true` on publish, `false` otherwise. -/
def writeEntry (cfg : CacheConfig) (kind : ArtifactKind) (key : CacheKey)
    (payload : ByteArray) (workerTag : Nat := 0) : IO Bool := do
  if cfg.readOnly then return false
  if payload.size ≥ UInt64.size then return false
  if envelopeHeaderSize + payload.size > cfg.maxEntryBytes then return false
  let hex := key.toHex
  let shard := (hex.take 2).toString
  match ← ensureShardChainSafe cfg.dir kind shard true with
  | .error _ => return false
  | .ok sDir =>
      let finalPath := sDir / s!"{hex}.ixcc"
      -- Refuse overwriting an existing symlink, directory, or special file
      match ← finalPath.symlinkMetadata.toBaseIO with
      | .ok m =>
          if m.type != .file then return false
      | .error (.noFileOrDirectory ..) => pure ()
      | .error _ => return false
      match ← resolveMacKey cfg true with
      | .error _ => return false
      | .ok macKey? =>
          let nonce ← match ← (IO.getRandomBytes 16).toBaseIO with
            | .ok b => if b.size == 16 then pure b else return false
            | .error _ => return false
          let pid ← IO.Process.getPID
          let stamp ← IO.monoNanosNow
          let tmpPath := sDir / s!".{hex}.tmp.{pid}.{stamp}.{workerTag}.{bytesToHex nonce}"
          let wrapped := wrapEntryKeyed macKey? kind key payload
          match ← (IO.FS.Handle.mk tmpPath .writeNew).toBaseIO with
          | .error _ => return false
          | .ok h =>
              match ← (do
                IO.setAccessRights tmpPath mode0600
                h.write wrapped
                h.flush).toBaseIO with
              | .error _ =>
                  removeQuiet tmpPath
                  return false
              | .ok () =>
                  match ← tmpPath.symlinkMetadata.toBaseIO with
                  | .ok tm =>
                      if tm.type != .file then
                        removeQuiet tmpPath
                        return false
                      match ← (IO.FS.rename tmpPath finalPath).toBaseIO with
                      | .ok () => return true
                      | .error _ =>
                          removeQuiet tmpPath
                          return false
                  | .error _ =>
                      removeQuiet tmpPath
                      return false

/-- Lookup `(kind, key)` in `store?`, validating any decoded hit with `validate`; on miss,
validation failure, corruption, or I/O error, run `compute`, publish the result atomically
(when `canWrite val = true`), and return `(value, singleItemStats)`. -/
def getOrCompute {α : Type} (store? : Option CacheConfig) (kind : ArtifactKind) (key : CacheKey)
    (encode : α → ByteArray) (decode : ByteArray → Option α)
    (compute : Unit → α) (workerTag : Nat := 0)
    (validate : α → Bool := fun _ => true)
    (canWrite : α → Bool := fun _ => true) : IO (α × StageStats) := do
  match store? with
  | none =>
      let val := compute ()
      pure (val, { misses := 1 })
  | some cfg =>
      match ← readEntry cfg kind key decode with
      | .hit val =>
          if validate val then
            pure (val, { hits := 1 })
          else
            let fresh := compute ()
            let wrote ← if canWrite fresh then
                writeEntry cfg kind key (encode fresh) workerTag
              else pure false
            pure (fresh, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
      | .miss =>
          let val := compute ()
          let wrote ← if canWrite val then
              writeEntry cfg kind key (encode val) workerTag
            else pure false
          pure (val, { misses := 1, writes := if wrote then 1 else 0 })
      | .corrupt =>
          let val := compute ()
          let wrote ← if canWrite val then
              writeEntry cfg kind key (encode val) workerTag
            else pure false
          pure (val, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })
      | .ioError _ =>
          let val := compute ()
          let wrote ← if canWrite val then
              writeEntry cfg kind key (encode val) workerTag
            else pure false
          pure (val, { misses := 1, ioErrors := 1, writes := if wrote then 1 else 0 })

/-- Error-propagating variant of `getOrCompute` (`Except ε α`). On error, nothing is written. -/
def getOrComputeE {ε α : Type} (store? : Option CacheConfig) (kind : ArtifactKind) (key : CacheKey)
    (encode : α → ByteArray) (decode : ByteArray → Option α)
    (compute : Unit → Except ε α) (workerTag : Nat := 0)
    (validate : α → Bool := fun _ => true)
    (canWrite : α → Bool := fun _ => true) :
    IO (Except ε (α × StageStats)) := do
  match store? with
  | none =>
      match compute () with
      | .ok val => pure (.ok (val, { misses := 1 }))
      | .error e => pure (.error e)
  | some cfg =>
      match ← readEntry cfg kind key decode with
      | .hit val =>
          if validate val then
            pure (.ok (val, { hits := 1 }))
          else
            match compute () with
            | .error e => pure (.error e)
            | .ok fresh =>
                let wrote ← if canWrite fresh then
                    writeEntry cfg kind key (encode fresh) workerTag
                  else pure false
                pure (.ok (fresh, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }))
      | .miss =>
          match compute () with
          | .error e => pure (.error e)
          | .ok val =>
              let wrote ← if canWrite val then
                  writeEntry cfg kind key (encode val) workerTag
                else pure false
              pure (.ok (val, { misses := 1, writes := if wrote then 1 else 0 }))
      | .corrupt =>
          match compute () with
          | .error e => pure (.error e)
          | .ok val =>
              let wrote ← if canWrite val then
                  writeEntry cfg kind key (encode val) workerTag
                else pure false
              pure (.ok (val, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }))
      | .ioError _ =>
          match compute () with
          | .error e => pure (.error e)
          | .ok val =>
              let wrote ← if canWrite val then
                  writeEntry cfg kind key (encode val) workerTag
                else pure false
              pure (.ok (val, { misses := 1, ioErrors := 1, writes := if wrote then 1 else 0 }))

end IxCC.Incremental.Store
