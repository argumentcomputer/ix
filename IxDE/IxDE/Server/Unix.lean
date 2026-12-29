/-!
# `IxDE.Server.Unix` — POSIX Unix Socket (`0o600`), `dup2(2,1)` FD Hygiene, `fsync`, and `lstat`

Minimal FFI wrapper over `IxDE/IxDE/Server/ixde_unix.c` providing:
- `0o600` owner-only `AF_UNIX` `SOCK_STREAM` sockets (`listen`, `accept`, `connect`, `close`)
- Length-prefixed binary frame I/O (`writeFrame`, `readFrame`) with strict max-frame bounds
- `dup2(2, 1)` protocol FD isolation (`dupStdoutToStderr` / `restoreStdout`) so stray
  stdout diagnostics never corrupt binary `IxON v6` frames
- Crash-safe `fsync` (`syncPath`) for binary journals
- `lstat` symlink inspection (`isSymlink`) & POSIX permission mode inspection (`statMode`)

Zero JSON; standard axioms only (`opaque` declarations depend solely on `Classical.choice`).
-/

set_option autoImplicit false

namespace IxDE.Server.Unix

/-- Default maximum binary RPC frame size: 64 MiB. -/
def defaultMaxFrameBytes : UInt32 := 64 * 1024 * 1024

/-- Bind and listen on an `AF_UNIX` socket path with strict `0o600` owner-only permissions. -/
@[extern "ixde_unix_listen"]
opaque listen (path : @& String) : IO UInt32

/-- Accept one client connection on a listening `AF_UNIX` socket FD. -/
@[extern "ixde_unix_accept"]
opaque accept (listenFd : UInt32) : IO UInt32

/-- Connect to an `AF_UNIX` socket path. -/
@[extern "ixde_unix_connect"]
opaque connect (path : @& String) : IO UInt32

/-- Close an open file descriptor. -/
@[extern "ixde_unix_close"]
opaque close (fd : UInt32) : IO Unit

/-- Write a 4-byte little-endian length-prefixed binary frame to `fd`. -/
@[extern "ixde_unix_write_frame"]
opaque writeFrame (fd : UInt32) (payload : @& ByteArray) : IO Unit

/-- Read a 4-byte little-endian length-prefixed binary frame from `fd`,
    failing closed if length exceeds `maxBytes` or EOF occurs mid-frame. -/
@[extern "ixde_unix_read_frame"]
opaque readFrame (fd : UInt32) (maxBytes : UInt32 := defaultMaxFrameBytes) : IO ByteArray

/-- Save original stdout (`dup(1)`) and redirect stdout to stderr (`dup2(2, 1)`).
    Returns the saved protocol FD so binary frames can be written exclusively to it. -/
@[extern "ixde_unix_dup_stdout_to_stderr"]
opaque dupStdoutToStderr : IO UInt32

/-- Restore stdout from a saved FD previously returned by `dupStdoutToStderr`, closing `savedFd`. -/
@[extern "ixde_unix_restore_stdout"]
opaque restoreStdout (savedFd : UInt32) : IO Unit

/-- Flush file or directory metadata/contents to stable storage via `fsync`. -/
@[extern "ixde_unix_sync_path"]
opaque syncPath (path : @& String) : IO Unit

/-- True iff `path` exists as a symbolic link (`lstat` + `S_ISLNK`). Returns `false` on `ENOENT`. -/
@[extern "ixde_unix_is_symlink"]
opaque isSymlink (path : @& String) : IO Bool

/-- Return the low 12 POSIX permission bits (`st_mode & 07777`) of `path`. -/
@[extern "ixde_unix_stat_mode"]
opaque statMode (path : @& String) : IO UInt32

/-- Create a symbolic link `linkPath -> target` (used in confinement tests and setup). -/
@[extern "ixde_unix_symlink"]
opaque createSymlink (target linkPath : @& String) : IO Unit

/-- Current Unix epoch time in seconds. -/
@[extern "ixde_unix_time_sec"]
opaque timeSec : IO Nat

/-- Create an anonymous OS pipe `(readFd, writeFd)` for in-process FD-isolation tests. -/
@[extern "ixde_unix_pipe_pair"]
opaque pipePair : IO (UInt32 × UInt32)

/-- Run `action` with stdout redirected to stderr via `dup2(2, 1)`, passing the saved
    clean protocol FD to `action` and always restoring stdout on exit. -/
def withIsolatedProtocolStdout {α : Type} (action : UInt32 → IO α) : IO α := do
  let protoFd ← dupStdoutToStderr
  try
    action protoFd
  finally
    restoreStdout protoFd

/-- Send one binary length-framed request over a Unix domain socket and receive one framed reply. -/
def callSocket (socketPath : String) (reqBytes : ByteArray)
    (maxBytes : UInt32 := defaultMaxFrameBytes) : IO ByteArray := do
  let fd ← connect socketPath
  try
    writeFrame fd reqBytes
    readFrame fd maxBytes
  finally
    close fd

end IxDE.Server.Unix
