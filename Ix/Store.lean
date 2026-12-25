module

public import Ix.Address
public import Ix.Address.Admission
public import Ix.TagRegistry

public section

open System

inductive StoreError
| unknownAddress (a: Address)
| ioError (e: IO.Error)
| ixonError (e: String)
| noHome

def storeErrorToIOError : StoreError -> IO.Error
| .unknownAddress a => IO.Error.userError s!"unknown address {repr a}"
| .ioError e => e
| .ixonError e => IO.Error.userError s!"ixon error {e}"
| .noHome => IO.Error.userError s!"no HOME environment variable"

abbrev StoreIO := EIO StoreError

def StoreIO.toIO (sio: StoreIO α) : IO α :=
  EIO.toIO storeErrorToIOError sio

namespace Store

/-- Process-level override for the content-addressed store directory, set by the
global `--store <dir>` CLI flag. Takes precedence over `IX_STORE_DIR` and the
default `$HOME/.ix/store`. -/
private initialize storeDirOverrideRef : IO.Ref (Option FilePath) ← IO.mkRef none

/-- Set or clear the process-level store directory override (`--store`). -/
def setStoreDirOverride (dir? : Option FilePath) : IO Unit :=
  storeDirOverrideRef.set dir?

/-- Read the current process-level store directory override, if any. -/
def getStoreDirOverride : IO (Option FilePath) :=
  storeDirOverrideRef.get

def getHomeDir : StoreIO FilePath := do
  match ← IO.getEnv "HOME" with
  | .some path => return ⟨path⟩
  | .none => throw .noHome

/-- Return the explicit custom store directory if `--store` or non-empty
`IX_STORE_DIR` is active, else `none` (default `$HOME/.ix/store`). -/
def customStoreDir? : BaseIO (Option FilePath) := do
  match ← storeDirOverrideRef.get with
  | some p => return some p
  | none =>
    match ← IO.getEnv "IX_STORE_DIR" with
    | some s => if s.isEmpty then return none else return some ⟨s⟩
    | none => return none

/-- Resolve the store directory in order: `--store` override, `IX_STORE_DIR`
environment variable, then `$HOME/.ix/store`. Creates the directory if absent. -/
def storeDir : StoreIO FilePath := do
  let path ←
    match ← customStoreDir? with
    | some p => pure p
    | none => pure ((← getHomeDir) / ".ix" / "store")
  if !(<- path.pathExists) then
    IO.toEIO .ioError (IO.FS.createDirAll path)
  return path

/-- Resolve the cache root directory:
1. `IX_CACHE_DIR` (if set and non-empty),
2. `<store>/.cache` when `--store` or `IX_STORE_DIR` is active (so an isolated
   store does not read from or pollute `$HOME/.ix/cache`),
3. `$HOME/.ix/cache` otherwise. -/
def cacheRoot : StoreIO FilePath := do
  if let some s ← IO.getEnv "IX_CACHE_DIR" then
    if !s.isEmpty then return ⟨s⟩
  if let some custom ← customStoreDir? then
    return custom / ".cache"
  return (← getHomeDir) / ".ix" / "cache"

/-- Resolve the cache directory for `namespace'` under `cacheRoot`. Filenames
here are caller-defined lookup keys and their contents must always be treated
as untrusted hints. -/
def cacheDir (namespace' : String) : StoreIO FilePath := do
  let path := (← cacheRoot) / namespace'
  if !(<- path.pathExists) then
    IO.toEIO .ioError (IO.FS.createDirAll path)
  return path

def storePath (addr: Address): StoreIO FilePath := do
  let store <- storeDir
  let hex := hexOfBytes addr.hash
  let s := hex.toSlice
  let dir1 := (s.take 2).toString
  let dir2 := (s.drop 2 |>.take 2).toString
  let dir3 := (s.drop 4 |>.take 2).toString
  let file := (s.drop 6).toString
  let path := store / dir1 / dir2 / dir3
  if !(<- path.pathExists) then
    IO.toEIO .ioError (IO.FS.createDirAll path)
  return path / file

/-- Write `bytes` to `path` through a temporary name unique to this
    process and moment, then rename: a reader never sees a partial object,
    and concurrent writers of one object each move a complete copy into
    place. -/
private def publish (path : System.FilePath) (bytes : ByteArray) : IO Unit := do
  let pid ← IO.Process.getPID
  let stamp ← IO.monoNanosNow
  let tmp := System.FilePath.mk s!"{path}.tmp.{pid}.{stamp}"
  IO.FS.writeBinFile tmp bytes
  IO.FS.rename tmp path

def write (bytes: ByteArray) : StoreIO Address := do
  let addr  := Address.admissionHash bytes
  let path <- storePath addr
  let _ <- IO.toEIO .ioError (publish path bytes)
  return addr

/-- Persist `bytes` keyed by an explicit caller-supplied address. Used
    for content whose canonical key isn't `blake3(bytes)` — e.g.
    `AssumptionTree` blobs that key by merkle root, not by their Ixon
    byte-serialization hash. -/
def writeAt (addr: Address) (bytes: ByteArray) : StoreIO Unit := do
  let path <- storePath addr
  IO.toEIO .ioError (publish path bytes)

def read (a: Address) : StoreIO ByteArray := do
  let path <- storePath a
  IO.toEIO .ioError (IO.FS.readBinFile path)

/-! ## Side-by-side `v0.5` (read-only archive) / `v1.0` (`B2M16` 64 B) store & `E9 00..03` framing -/

/-- `Ix.TagRegistry` Bank `0xE9` storage container kinds (`00..03`). -/
inductive StoreObjectKind where
  | ixeEnv        -- E9 00
  | ixsSlab       -- E9 01
  | ixspSlabIndex -- E9 02
  | gitPointer    -- E9 03
  deriving BEq, DecidableEq, Repr, Inhabited

namespace StoreObjectKind

def toObjectTag : StoreObjectKind → Ix.TagRegistry.ObjectTag
  | .ixeEnv        => .ixeEnv
  | .ixsSlab       => .ixsSlab
  | .ixspSlabIndex => .ixspSlabIndex
  | .gitPointer    => .gitPointer

def ofObjectTag? : Ix.TagRegistry.ObjectTag → Option StoreObjectKind
  | .ixeEnv        => some .ixeEnv
  | .ixsSlab       => some .ixsSlab
  | .ixspSlabIndex => some .ixspSlabIndex
  | .gitPointer    => some .gitPointer
  | _              => none

def headerBytes (k : StoreObjectKind) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  Ix.TagRegistry.encodeHeader k.toObjectTag ver

end StoreObjectKind

/-- Frame `payload` with `[0xE9, kind, major, minor]`. -/
def wrapContainer (k : StoreObjectKind) (payload : ByteArray)
    (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  k.headerBytes ver ++ payload

/-- Validate and strip an `E9 00..03` container header fail-closed. -/
def unwrapContainer (bytes : ByteArray) (maxMinor? : Option UInt8 := none) :
    Except String (StoreObjectKind × Ix.IxVersion × ByteArray) := do
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false) (maxMinor? := maxMinor?) with
  | .error e => throw s!"store: invalid E9 header: {repr e}"
  | .ok h =>
    match StoreObjectKind.ofObjectTag? h.tag, h.version? with
    | some kind, some ver =>
      return (kind, ver, bytes.extract h.payloadOffset bytes.size)
    | _, _ =>
      throw s!"store: tag {repr h.tag} is not an E9 00..03 storage container"

/-- Validate an `E9 00..03` container header enforcing an exact `expected` kind. -/
def unwrapContainerKind (expected : StoreObjectKind) (bytes : ByteArray)
    (maxMinor? : Option UInt8 := none) : Except String (Ix.IxVersion × ByteArray) := do
  let (actual, ver, payload) ← unwrapContainer bytes maxMinor?
  if actual != expected then
    throw s!"store: expected container {repr expected}, got {repr actual}"
  return (ver, payload)

private def shardedPath (base : FilePath) (hex : String) : StoreIO FilePath := do
  let s := hex.toSlice
  let dir1 := (s.take 2).toString
  let dir2 := (s.drop 2 |>.take 2).toString
  let dir3 := (s.drop 4 |>.take 2).toString
  let file := (s.drop 6).toString
  let path := base / dir1 / dir2 / dir3
  return path / file

/-- Read/write `v1.0` object path under `<store>/v10/<b0>/<b1>/<b2>/<122-hex>`. -/
def storePathV10 (addr : AddressV1) (ensureDir : Bool := false) : StoreIO FilePath := do
  let store ← storeDir
  let path ← shardedPath (store / "v10") (hexOfBytes addr.hash)
  if ensureDir then
    if let some parent := path.parent then
      if !(← parent.pathExists) then
        IO.toEIO .ioError (IO.FS.createDirAll parent)
  return path

/-- Read-only `v0.5` archive path under `<store>/v05/<b0>/<b1>/<b2>/<58-hex>`. -/
def storePathV05Archive (addr : AddressV05) : StoreIO FilePath := do
  let store ← storeDir
  shardedPath (store / "v05") (hexOfBytes addr.hash)

/-- Write `bytes` to `v10/`, keyed by its 64-byte `B2M16` address. -/
def writeV10 (bytes : ByteArray) : StoreIO AddressV1 := do
  let addr := AddressV1.admissionHash bytes
  let path ← storePathV10 addr (ensureDir := true)
  IO.toEIO .ioError (publish path bytes)
  return addr

/-- Write `bytes` to `v10/` under an explicit `AddressV1` key. -/
def writeV10At (addr : AddressV1) (bytes : ByteArray) : StoreIO Unit := do
  let path ← storePathV10 addr (ensureDir := true)
  IO.toEIO .ioError (publish path bytes)

/-- Wrap `payload` in `[0xE9, kind, 0x00, 0x06]` and persist into `v10/`. -/
def writeV10Container (kind : StoreObjectKind) (payload : ByteArray) : StoreIO AddressV1 :=
  writeV10 (wrapContainer kind payload)

/-- Read raw bytes from `v10/`. -/
def readV10 (addr : AddressV1) : StoreIO ByteArray := do
  let path ← storePathV10 addr
  IO.toEIO .ioError (IO.FS.readBinFile path)

/-- Read raw bytes from `v10/` and verify their `B2M16` digest matches `addr`. -/
def readV10Verified (addr : AddressV1) : StoreIO ByteArray := do
  let bytes ← readV10 addr
  let actual := AddressV1.admissionHash bytes
  if actual != addr then
    throw (.ixonError s!"store v10 digest mismatch: expected {addr}, got {actual}")
  return bytes

/-- Read, verify `B2M16` digest, and unwrap an `E9 00..03` container from `v10/`. -/
def readV10Container (expected : StoreObjectKind) (addr : AddressV1)
    (maxMinor? : Option UInt8 := none) : StoreIO (Ix.IxVersion × ByteArray) := do
  let bytes ← readV10Verified addr
  match unwrapContainerKind expected bytes maxMinor? with
  | .ok r => return r
  | .error e => throw (.ixonError e)

/-- Strictly read-only `v0.5` archive reader: checks `<store>/v05/...` first,
then falls back to flat legacy `<store>/...` (zero `writeV05` API exposed). -/
def readV05Archive (addr : AddressV05) : StoreIO ByteArray := do
  let archived ← storePathV05Archive addr
  if ← archived.pathExists then
    return ← IO.toEIO .ioError (IO.FS.readBinFile archived)
  let store ← storeDir
  let flat ← shardedPath store (hexOfBytes addr.hash)
  if ← flat.pathExists then
    return ← IO.toEIO .ioError (IO.FS.readBinFile flat)
  throw (.ixonError s!"unknown v0.5 archive address {addr}")

/-- Strictly read-only `v0.5` archive reader verifying the legacy BLAKE3 digest. -/
def readV05ArchiveVerified (addr : AddressV05) : StoreIO ByteArray := do
  let bytes ← readV05Archive addr
  let actual := AddressV05.blake3Pure bytes
  if actual != addr then
    throw (.ixonError s!"store v05 digest mismatch: expected {addr}, got {actual}")
  return bytes

end Store

end
