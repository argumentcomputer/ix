import IxCC.Sys.Op
import IxCC.Sys.Prog

/-!
# Development `IO` handler and deterministic POSIX simulator (`IxCCTests.Sys.RunIO`)

Untrusted test-only interpreters for `IxCC.Sys.Prog` (never imported by production `IxCC`).
Both interpreters are bounded by an explicit `maxSteps : Nat` budget (zero `partial`),
record the exact `(Op, Answer)` trace so tests can replay the recorded answers against
`Prog.next` and `Prog.machine`, and verify bit-identical behavior between real host files
and pure kernel semantics.
-/

set_option autoImplicit false

namespace IxCCTests.Sys

open IxCC.Sys

/-! ## Deterministic in-memory POSIX simulator (with fault injection) -/

/-- Deterministic virtual POSIX environment for testing `Prog` traces under short reads,
short writes, `EINTR` retries, and `ENOENT` failures. -/
structure SimEnv where
  stdin : ByteArray := .empty
  stdinPos : Nat := 0
  files : List (ByteArray × ByteArray) := []
  openFds : List (UInt32 × ByteArray × Nat) := []
  nextFd : UInt32 := 3
  maxReadChunk : Nat := 4096
  maxWriteChunk : Nat := 4096
  eintrEvery : Nat := 0
  stepCount : Nat := 0
  stdout : ByteArray := .empty
  stderr : ByteArray := .empty
  clockSec : UInt64 := 1700000000
  clockNsec : UInt64 := 123456789
  deriving Inhabited

private def byteArrayEq (a b : ByteArray) : Bool :=
  a.data == b.data

private def shouldEintr (env : SimEnv) : Bool :=
  env.eintrEvery != 0 && (env.stepCount + 1) % env.eintrEvery == 0

private def updateFdPos (fd : UInt32) (newPos : Nat) :
    List (UInt32 × ByteArray × Nat) → List (UInt32 × ByteArray × Nat)
  | [] => []
  | (f, data, pos) :: rest =>
      if f == fd then (f, data, newPos) :: rest
      else (f, data, pos) :: updateFdPos fd newPos rest

private def removeFd (fd : UInt32) :
    List (UInt32 × ByteArray × Nat) → List (UInt32 × ByteArray × Nat)
  | [] => []
  | (f, data, pos) :: rest =>
      if f == fd then rest else (f, data, pos) :: removeFd fd rest

/-- Handle one `Op` against `SimEnv`, returning `none` for terminating `exitGroup`. -/
def SimEnv.handleOp (env : SimEnv) (op : Op) : Option Answer × SimEnv :=
  let env' := { env with stepCount := env.stepCount + 1 }
  match op with
  | .exitGroup _ => (none, env')
  | .read fd maxBytes =>
      if shouldEintr env then
        (some (.err Errno.eintr), env')
      else if fd == Fd.stdin then
        let avail := env.stdin.size - env.stdinPos
        let take := min avail (min maxBytes (max 1 env.maxReadChunk))
        let chunk := env.stdin.extract env.stdinPos (env.stdinPos + take)
        (some (.readOk chunk), { env' with stdinPos := env.stdinPos + take })
      else
        match env.openFds.find? (fun e => e.1 == fd.raw) with
        | none => (some (.err Errno.ebadf), env')
        | some (_, data, pos) =>
            let avail := data.size - pos
            let take := min avail (min maxBytes (max 1 env.maxReadChunk))
            let chunk := data.extract pos (pos + take)
            (some (.readOk chunk), { env' with openFds := updateFdPos fd.raw (pos + take) env.openFds })
  | .write fd bytes =>
      if shouldEintr env then
        (some (.err Errno.eintr), env')
      else
        let n := min bytes.size (max 1 env.maxWriteChunk)
        let chunk := bytes.extract 0 n
        if fd == Fd.stdout then
          (some (.writeOk n), { env' with stdout := env.stdout ++ chunk })
        else if fd == Fd.stderr then
          (some (.writeOk n), { env' with stderr := env.stderr ++ chunk })
        else
          (some (.err Errno.ebadf), env')
  | .openat _ path _ _ =>
      match env.files.find? (fun e => byteArrayEq e.1 path) with
      | none => (some (.err Errno.enoent), env')
      | some (_, data) =>
          let fd := env.nextFd
          (some (.openatOk ⟨fd⟩),
            { env' with
              openFds := (fd, data, 0) :: env.openFds
              nextFd := fd + 1 })
  | .close fd =>
      match env.openFds.find? (fun e => e.1 == fd.raw) with
      | none => (some (.err Errno.ebadf), env')
      | some _ => (some .closeOk, { env' with openFds := removeFd fd.raw env.openFds })
  | .lseek fd offset whence =>
      match env.openFds.find? (fun e => e.1 == fd.raw) with
      | none => (some (.err Errno.ebadf), env')
      | some (_, data, pos) =>
          let base : Int :=
            match whence with
            | .seekSet => 0
            | .seekCur => Int.ofNat pos
            | .seekEnd => Int.ofNat data.size
          let target := base + offset
          if target < 0 then
            (some (.err Errno.einval), env')
          else
            let newPos := target.toNat
            (some (.lseekOk newPos), { env' with openFds := updateFdPos fd.raw newPos env.openFds })
  | .clockGettime _ =>
      (some (.clockOk { sec := env.clockSec, nsec := env.clockNsec }),
        { env' with clockNsec := env.clockNsec + 1000 })
  | .getrandom len _ =>
      let bs : ByteArray := ⟨(List.range len).map (fun i => UInt8.ofNat ((env.stepCount + i * 37) % 256)) |>.toArray⟩
      (some (.getrandomOk bs), env')

/-- Result of running a `Prog Unit` under an interpreter. -/
structure RunTrace where
  exitCode : Option UInt8
  completed : Bool
  ops : List Op
  answers : List Answer
  stdout : ByteArray
  stderr : ByteArray
  deriving Inhabited

private def runSimLoop :
    Nat → Prog Unit → SimEnv → List Op → List Answer → RunTrace
  | 0, _, env, opsRev, ansRev =>
      { exitCode := none, completed := false, ops := opsRev.reverse, answers := ansRev.reverse,
        stdout := env.stdout, stderr := env.stderr }
  | fuel + 1, p, env, opsRev, ansRev =>
      match p.head with
      | .done () =>
          { exitCode := some 0, completed := true, ops := opsRev.reverse, answers := ansRev.reverse,
            stdout := env.stdout, stderr := env.stderr }
      | .req (.exitGroup status) _ =>
          { exitCode := some status, completed := true,
            ops := (.exitGroup status :: opsRev).reverse,
            answers := ansRev.reverse,
            stdout := env.stdout, stderr := env.stderr }
      | .req op k =>
          let (ans?, env') := env.handleOp op
          match ans? with
          | none =>
              { exitCode := none, completed := false,
                ops := (op :: opsRev).reverse, answers := ansRev.reverse,
                stdout := env'.stdout, stderr := env'.stderr }
          | some ans =>
              match Answer.decode op ans with
              | none =>
                  { exitCode := none, completed := false,
                    ops := (op :: opsRev).reverse, answers := (ans :: ansRev).reverse,
                    stdout := env'.stdout, stderr := env'.stderr }
              | some r =>
                  runSimLoop fuel (k r) env' (op :: opsRev) (ans :: ansRev)

/-- Run `p` deterministically against `SimEnv` (bounded by `maxSteps`, zero `partial`). -/
def runSimulated (p : Prog Unit) (env : SimEnv) (maxSteps : Nat := 100000) : RunTrace :=
  runSimLoop maxSteps p env [] []

/-! ## Host `IO` development handler (untrusted, test-only) -/

private structure HostState where
  stdin : ByteArray
  stdinPos : Nat := 0
  openFds : List (UInt32 × ByteArray × Nat) := []
  nextFd : UInt32 := 3
  stdout : ByteArray := .empty
  stderr : ByteArray := .empty

private def handleHostOp (st : HostState) (op : Op) : IO (Option Answer × HostState) := do
  match op with
  | .exitGroup _ => pure (none, st)
  | .read fd maxBytes =>
      if fd == Fd.stdin then
        let avail := st.stdin.size - st.stdinPos
        let take := min avail maxBytes
        let chunk := st.stdin.extract st.stdinPos (st.stdinPos + take)
        pure (some (.readOk chunk), { st with stdinPos := st.stdinPos + take })
      else
        match st.openFds.find? (fun e => e.1 == fd.raw) with
        | none => pure (some (.err Errno.ebadf), st)
        | some (_, data, pos) =>
            let avail := data.size - pos
            let take := min avail maxBytes
            let chunk := data.extract pos (pos + take)
            pure (some (.readOk chunk), { st with openFds := updateFdPos fd.raw (pos + take) st.openFds })
  | .write fd bytes =>
      if fd == Fd.stdout then
        pure (some (.writeOk bytes.size), { st with stdout := st.stdout ++ bytes })
      else if fd == Fd.stderr then
        pure (some (.writeOk bytes.size), { st with stderr := st.stderr ++ bytes })
      else
        pure (some (.err Errno.ebadf), st)
  | .openat _ path _ _ =>
      match String.fromUTF8? path with
      | none => pure (some (.err Errno.einval), st)
      | some pathStr =>
          try
            let data ← IO.FS.readBinFile ⟨pathStr⟩
            let fd := st.nextFd
            pure (some (.openatOk ⟨fd⟩),
              { st with openFds := (fd, data, 0) :: st.openFds, nextFd := fd + 1 })
          catch _ =>
            pure (some (.err Errno.enoent), st)
  | .close fd =>
      match st.openFds.find? (fun e => e.1 == fd.raw) with
      | none => pure (some (.err Errno.ebadf), st)
      | some _ => pure (some .closeOk, { st with openFds := removeFd fd.raw st.openFds })
  | .lseek fd offset whence =>
      match st.openFds.find? (fun e => e.1 == fd.raw) with
      | none => pure (some (.err Errno.ebadf), st)
      | some (_, data, pos) =>
          let base : Int :=
            match whence with
            | .seekSet => 0
            | .seekCur => Int.ofNat pos
            | .seekEnd => Int.ofNat data.size
          let target := base + offset
          if target < 0 then
            pure (some (.err Errno.einval), st)
          else
            let newPos := target.toNat
            pure (some (.lseekOk newPos), { st with openFds := updateFdPos fd.raw newPos st.openFds })
  | .clockGettime _ =>
      let ns ← IO.monoNanosNow
      pure (some (.clockOk { sec := UInt64.ofNat (ns / 1000000000), nsec := UInt64.ofNat (ns % 1000000000) }), st)
  | .getrandom len _ =>
      let bs ← IO.getRandomBytes (USize.ofNat len)
      pure (some (.getrandomOk bs), st)

private def runIOLoop :
    Nat → Prog Unit → HostState → List Op → List Answer → IO RunTrace
  | 0, _, st, opsRev, ansRev =>
      pure {
        exitCode := none, completed := false, ops := opsRev.reverse, answers := ansRev.reverse,
        stdout := st.stdout, stderr := st.stderr
      }
  | fuel + 1, p, st, opsRev, ansRev => do
      match p.head with
      | .done () =>
          pure {
            exitCode := some 0, completed := true, ops := opsRev.reverse, answers := ansRev.reverse,
            stdout := st.stdout, stderr := st.stderr
          }
      | .req (.exitGroup status) _ =>
          pure {
            exitCode := some status, completed := true,
            ops := (.exitGroup status :: opsRev).reverse,
            answers := ansRev.reverse,
            stdout := st.stdout, stderr := st.stderr
          }
      | .req op k =>
          let (ans?, st') ← handleHostOp st op
          match ans? with
          | none =>
              pure {
                exitCode := none, completed := false,
                ops := (op :: opsRev).reverse, answers := ansRev.reverse,
                stdout := st'.stdout, stderr := st'.stderr
              }
          | some ans =>
              match Answer.decode op ans with
              | none =>
                  pure {
                    exitCode := none, completed := false,
                    ops := (op :: opsRev).reverse, answers := (ans :: ansRev).reverse,
                    stdout := st'.stdout, stderr := st'.stderr
                  }
              | some r =>
                  runIOLoop fuel (k r) st' (op :: opsRev) (ans :: ansRev)

/-- Execute `p` under Lean's host `IO` against real files on disk (bounded by `maxSteps`,
zero `partial`), returning its exit code, captured stdout/stderr, and recorded `(Op, Answer)` trace. -/
def runIO (p : Prog Unit) (stdinBytes : ByteArray := .empty) (maxSteps : Nat := 100000) : IO RunTrace :=
  runIOLoop maxSteps p { stdin := stdinBytes } [] []

end IxCCTests.Sys
