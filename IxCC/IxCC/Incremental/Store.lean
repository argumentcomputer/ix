import IxCC.Incremental.Key

/-!
# Content-Addressed On-Disk Cache Store (`IxCC.Incremental.Store`)

Sharded, atomic, self-validating on-disk store for producer-side incremental
compilation artifacts:

- **Layout:** `<cacheDir>/v1/<kind.dirName>/<hex[0..2]>/<hex[0..128]>.ixcc`
  (256-bucket prefix sharding prevents ext4 directory bottlenecks even at
  100,000+ cached functions).
- **Integrity:** Every read passes through `Codec.unwrapEntry`, verifying the
  embedded magic, schema version, artifact kind, 64-byte cache key, exact byte
  length, and 64-byte `B2M16` integrity digest before decoding. Any corrupt,
  truncated, or mismatched file is reported as `.corrupt` and falls back
  transparently to recomputation.
- **Atomicity:** Every write goes to a worker/PID/timestamp-unique temporary
  file in the same shard directory and is published via POSIX `rename`
  (`IO.FS.rename`), so concurrent parallel workers never observe torn reads.
- **Producer-only:** Never invoked from `Recheck.run`, `Verify`, or `verify-exe`.
-/

set_option autoImplicit false

namespace IxCC.Incremental.Store

open System
open IxCC.Incremental.Codec (ArtifactKind wrapEntry unwrapEntry)
open IxCC.Incremental.Key (CacheKey)

/-- Per-stage incremental cache accounting. -/
structure StageStats where
  hits : Nat := 0
  misses : Nat := 0
  corrupt : Nat := 0
  writes : Nat := 0
  wallMs : Nat := 0
  deriving DecidableEq, BEq, Repr, Inhabited

namespace StageStats

def total (s : StageStats) : Nat := s.hits + s.misses

def add (a b : StageStats) : StageStats :=
  { hits := a.hits + b.hits
    misses := a.misses + b.misses
    corrupt := a.corrupt + b.corrupt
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
  s!"{label}: hits={s.hits}, misses={s.misses} ({s.hitRateStr}{cStr}, writes={s.writes}), wall={s.wallMs} ms"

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
  deriving DecidableEq, BEq, Repr, Inhabited

namespace CacheStats

def allStages (s : CacheStats) : StageStats :=
  s.anf.add (s.lirOpt.add (s.xvSelect.add (s.xvAllocStack.add s.backendCombined)))

def totalHits (s : CacheStats) : Nat := s.allStages.hits
def totalMisses (s : CacheStats) : Nat := s.allStages.misses
def totalCorrupt (s : CacheStats) : Nat := s.allStages.corrupt
def totalWrites (s : CacheStats) : Nat := s.allStages.writes

/-- Primary per-function back-end hit count (combined or split select+alloc/stack). -/
def backendHits (s : CacheStats) : Nat :=
  s.backendCombined.hits + s.xvSelect.hits + s.xvAllocStack.hits

def backendMisses (s : CacheStats) : Nat :=
  s.backendCombined.misses + s.xvSelect.misses + s.xvAllocStack.misses

def renderLines (s : CacheStats) : Array String := Id.run do
  let agg := s.allStages
  let cStr := if agg.corrupt > 0 then s!", corrupt={agg.corrupt}" else ""
  let mut lines := #[
    s!"cache: hits={agg.hits}, misses={agg.misses}, hit-rate={agg.hitRateStr}{cStr}, writes={agg.writes}"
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
  return lines

end CacheStats

/-- Configuration of an on-disk incremental cache directory. -/
structure CacheConfig where
  dir : FilePath
  readOnly : Bool := false
  deriving Repr, Inhabited

/-- Result of attempting to load and authenticate a cached entry. -/
inductive ReadOutcome (α : Type) where
  | hit (val : α)
  | miss
  | corrupt
  deriving Repr

/-- Sharded shard directory `<dir>/v1/<kind.dirName>/<hex[0..2]>`. -/
def shardDirOf (dir : FilePath) (kind : ArtifactKind) (key : CacheKey) : FilePath :=
  let hex := key.toHex
  let shard := (hex.take 2).toString
  dir / "v1" / kind.dirName / shard

/-- Sharded entry path `<dir>/v1/<kind.dirName>/<hex[0..2]>/<hex>.ixcc`. -/
def entryPath (dir : FilePath) (kind : ArtifactKind) (key : CacheKey) : FilePath :=
  let hex := key.toHex
  let shard := (hex.take 2).toString
  dir / "v1" / kind.dirName / shard / s!"{hex}.ixcc"

/-- Read, verify (`B2M16` envelope + embedded key/kind/length), and decode one entry.
Never throws: missing files return `.miss`, any integrity/decode failure returns `.corrupt`. -/
def readEntry {α : Type} (cfg : CacheConfig) (kind : ArtifactKind) (key : CacheKey)
    (decode : ByteArray → Option α) : IO (ReadOutcome α) := do
  let path := entryPath cfg.dir kind key
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .error _ => pure .miss
  | .ok raw =>
      match unwrapEntry kind key raw >>= decode with
      | some val => pure (.hit val)
      | none => pure .corrupt

private def removeQuiet (p : FilePath) : IO Unit := do
  let _ ← (IO.FS.removeFile p).toBaseIO
  pure ()

/-- Atomically write a self-validating `B2M16`-wrapped cache entry via write-temp-then-rename.
Never throws: returns `true` on publish, `false` if `readOnly` or any filesystem error occurs. -/
def writeEntry (cfg : CacheConfig) (kind : ArtifactKind) (key : CacheKey)
    (payload : ByteArray) (workerTag : Nat := 0) : IO Bool := do
  if cfg.readOnly then return false
  let shardDir := shardDirOf cfg.dir kind key
  let finalPath := entryPath cfg.dir kind key
  match ← (IO.FS.createDirAll shardDir).toBaseIO with
  | .error _ => return false
  | .ok () =>
      let pid ← IO.Process.getPID
      let stamp ← IO.monoNanosNow
      let tmpPath := FilePath.mk s!"{finalPath}.tmp.{pid}.{stamp}.{workerTag}"
      let wrapped := wrapEntry kind key payload
      match ← (IO.FS.writeBinFile tmpPath wrapped).toBaseIO with
      | .error _ =>
          removeQuiet tmpPath
          return false
      | .ok () =>
          match ← (IO.FS.rename tmpPath finalPath).toBaseIO with
          | .ok () => return true
          | .error _ =>
              removeQuiet tmpPath
              return false

/-- Lookup `(kind, key)` in `store?`; on miss or corruption, run `compute`, publish the result
atomically to `store?`, and return `(value, singleItemStats)`. -/
def getOrCompute {α : Type} (store? : Option CacheConfig) (kind : ArtifactKind) (key : CacheKey)
    (encode : α → ByteArray) (decode : ByteArray → Option α)
    (compute : Unit → α) (workerTag : Nat := 0) : IO (α × StageStats) := do
  match store? with
  | none =>
      let val := compute ()
      pure (val, { misses := 1 })
  | some cfg =>
      match ← readEntry cfg kind key decode with
      | .hit val => pure (val, { hits := 1 })
      | .miss =>
          let val := compute ()
          let wrote ← writeEntry cfg kind key (encode val) workerTag
          pure (val, { misses := 1, writes := if wrote then 1 else 0 })
      | .corrupt =>
          let val := compute ()
          let wrote ← writeEntry cfg kind key (encode val) workerTag
          pure (val, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 })

/-- Error-propagating variant of `getOrCompute` (`Except ε α`). On error, nothing is written. -/
def getOrComputeE {ε α : Type} (store? : Option CacheConfig) (kind : ArtifactKind) (key : CacheKey)
    (encode : α → ByteArray) (decode : ByteArray → Option α)
    (compute : Unit → Except ε α) (workerTag : Nat := 0) :
    IO (Except ε (α × StageStats)) := do
  match store? with
  | none =>
      match compute () with
      | .ok val => pure (.ok (val, { misses := 1 }))
      | .error e => pure (.error e)
  | some cfg =>
      match ← readEntry cfg kind key decode with
      | .hit val => pure (.ok (val, { hits := 1 }))
      | .miss =>
          match compute () with
          | .error e => pure (.error e)
          | .ok val =>
              let wrote ← writeEntry cfg kind key (encode val) workerTag
              pure (.ok (val, { misses := 1, writes := if wrote then 1 else 0 }))
      | .corrupt =>
          match compute () with
          | .error e => pure (.error e)
          | .ok val =>
              let wrote ← writeEntry cfg kind key (encode val) workerTag
              pure (.ok (val, { misses := 1, corrupt := 1, writes := if wrote then 1 else 0 }))

end IxCC.Incremental.Store
