module

public import Ix.Address
public import Ix.Address.Admission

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

/-- Resolve the store directory in order: `--store` override, `IX_STORE_DIR`
environment variable, then `$HOME/.ix/store`. Creates the directory if absent. -/
def storeDir : StoreIO FilePath := do
  let path ←
    match ← storeDirOverrideRef.get with
    | some p => pure p
    | none =>
      match ← IO.getEnv "IX_STORE_DIR" with
      | some s =>
        if s.isEmpty then pure ((← getHomeDir) / ".ix" / "store")
        else pure ⟨s⟩
      | none => pure ((← getHomeDir) / ".ix" / "store")
  if !(<- path.pathExists) then
    IO.toEIO .ioError (IO.FS.createDirAll path)
  return path

/-- Resolve the cache directory for `namespace'`: `IX_CACHE_DIR/<namespace'>` if
set, else `$HOME/.ix/cache/<namespace'>` (or `<storeDir>/../cache/<namespace'>`
when a custom store is set without `HOME`). Filenames here are caller-defined
lookup keys and their contents must always be treated as untrusted hints. -/
def cacheDir (namespace' : String) : StoreIO FilePath := do
  let base ←
    match ← IO.getEnv "IX_CACHE_DIR" with
    | some s =>
      if !s.isEmpty then pure ⟨s⟩
      else
        match ← IO.getEnv "HOME" with
        | some h => pure (FilePath.mk h / ".ix" / "cache")
        | none =>
          match ← storeDirOverrideRef.get with
          | some p => pure (p / ".." / "cache")
          | none =>
            match ← IO.getEnv "IX_STORE_DIR" with
            | some sd => if !sd.isEmpty then pure (FilePath.mk sd / ".." / "cache") else throw .noHome
            | none => throw .noHome
    | none =>
      match ← IO.getEnv "HOME" with
      | some h => pure (FilePath.mk h / ".ix" / "cache")
      | none =>
        match ← storeDirOverrideRef.get with
        | some p => pure (p / ".." / "cache")
        | none =>
          match ← IO.getEnv "IX_STORE_DIR" with
          | some sd => if !sd.isEmpty then pure (FilePath.mk sd / ".." / "cache") else throw .noHome
          | none => throw .noHome
  let path := base / namespace'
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

end Store

end
