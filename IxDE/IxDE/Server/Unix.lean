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

/-- Default maximum binary RPC frame size: 16 MiB (read incrementally from <= 64 KiB). -/
def defaultMaxFrameBytes : UInt32 := 16 * 1024 * 1024

/-- Bind and listen on an `AF_UNIX` socket path inside a verified owner-only `0700` parent
    directory (opened via `O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`, `fstat(dirfd)` verified,
    ZERO process-wide `umask()` mutation, `0o600` socket permissions). -/
@[extern "ixde_unix_listen"]
opaque listen (path : @& String) : IO UInt32

/-- Atomically create (if absent) or harden (if owned by euid) a non-symlink `0700` private
    directory via `O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC` + `fstat` + `fchmod(dirfd, 0700)`. -/
@[extern "ixde_unix_ensure_private_dir"]
opaque ensurePrivateDir (path : @& String) : IO Unit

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

/-- Configure `SO_RCVTIMEO` and `SO_SNDTIMEO` (in milliseconds) on an open socket FD. -/
@[extern "ixde_unix_set_timeout"]
opaque setSocketTimeout (fd : UInt32) (timeoutMs : UInt32) : IO Unit

/-- Create and durably write a brand-new file exclusively (`O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC`,
    mode `0600`, followed by `fsync`), refusing symlinks and pre-existing files fail-closed. -/
@[extern "ixde_unix_write_file_excl"]
opaque writeFileExcl (path : @& String) (bytes : @& ByteArray) : IO Unit

/-- Read exact `[offset, offset + len)` bytes from a regular file using `pread` with
    `O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK` and `fstat` `S_ISREG` + exact/max size checks.
    Pass `expectedTotalSize = 0xFFFFFFFFFFFFFFFF` to disable exact total-size matching,
    and `maxTotalSize = 0` to disable the extra ceiling. -/
@[extern "ixde_unix_read_file_range_strict"]
opaque readFileRangeStrict (path : @& String) (offset len expectedTotalSize maxTotalSize : UInt64) :
    IO ByteArray

/-- Read an entire regular file strictly (`O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK`,
    `fstat` `S_ISREG`, exact `expectedTotalSize` when `≠ 0xFFFFFFFFFFFFFFFF`, and `maxTotalSize`
    ceiling when `> 0`) via `pread`. -/
@[extern "ixde_unix_read_file_strict"]
opaque readFileStrict (path : @& String) (expectedTotalSize maxTotalSize : UInt64) : IO ByteArray

/-- Read exact `count` cryptographically secure random bytes from OS CSPRNG (`/dev/urandom`). -/
@[extern "ixde_unix_csprng_bytes"]
opaque csprngBytes (count : UInt32) : IO ByteArray

/-- Generate a lowercase hex string of `2 * numBytes` chars from OS CSPRNG (`/dev/urandom`). -/
def csprngHex (numBytes : UInt32 := 32) : IO String := do
  let bs ← csprngBytes numBytes
  let hexNib (n : UInt8) : Char :=
    let v := n.toNat % 16
    if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)
  let mut cs : List Char := []
  for b in bs.data do
    cs := hexNib (b &&& 0x0F) :: hexNib (b >>> 4) :: cs
  pure (String.ofList cs.reverse)

/-- Create an anonymous OS pipe `(readFd, writeFd)` (`O_CLOEXEC`) for in-process FD-isolation tests. -/
@[extern "ixde_unix_pipe_pair"]
opaque pipePair : IO (UInt32 × UInt32)

/-- Bind & listen on TCP strictly on `127.0.0.1` (`INADDR_LOOPBACK` hardcoded in C).
    When `port = 0`, assigns an ephemeral port and returns `(listenFd, actualPort)`. -/
@[extern "ixde_unix_tcp_listen_loopback"]
opaque tcpListenLoopback (port : UInt16) : IO (UInt32 × UInt32)

/-- Read a bounded HTTP/1.1 request header block (up to `\r\n\r\n`, capped at `maxBytes ≤ 64 KiB`)
    under a monotonic per-request deadline. -/
@[extern "ixde_unix_read_http_request"]
opaque readHttpRequest (fd : UInt32) (maxBytes : UInt32 := 16384) : IO ByteArray

/-- Write all raw bytes to an open socket FD (`MSG_NOSIGNAL`). -/
@[extern "ixde_unix_write_all"]
opaque writeAll (fd : UInt32) (payload : @& ByteArray) : IO Unit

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
    (maxBytes : UInt32 := defaultMaxFrameBytes)
    (timeoutMs? : Option UInt32 := none) : IO ByteArray := do
  let fd ← connect socketPath
  try
    if let some ms := timeoutMs? then
      setSocketTimeout fd ms
    writeFrame fd reqBytes
    readFrame fd maxBytes
  finally
    close fd

end IxDE.Server.Unix
