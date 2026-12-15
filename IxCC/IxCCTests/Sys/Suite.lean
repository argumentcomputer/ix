import IxCC.Sys.Op
import IxCC.Sys.Prog
import IxCC.Sys.Programs
import IxCC.X86.Exe.CallSpec
import IxCC.X86.Exe.Startup
import IxCC.X86.Exe.IoShell
import IxCC.X86.Exe.IoShellProof
import IxCC.X86.Exe.Validate
import IxCC.X86.ELF
import IxCCTests.Sys.RunIO
import IxCCTests.Exe.Run

/-!
# P3 Real I/O & System Calls Suite (`IxCCTests.Sys.Suite`)

Verifies:
1. **`IxCC.Sys.Prog` kernel-pure interaction semantics (`Prog.next`, `Prog.machine_next`,
   and universe-0 Stage-1 `StepMachine` bisimulation `catMachine_eq_next`/`wcMachine_eq_next`):**
   - `catProg` on empty stdin, ASCII text, binary payloads with NULs, adversarial 7-byte short
     reads + 3-byte short writes + periodic `EINTR` injection, multi-file `cat`, and `ENOENT`
     error handling.
   - `wcProg` on empty, single-word, multi-line, and binary inputs, verifying exact chunk-boundary
     invariance (4096-byte vs 1-byte vs 3-byte + `EINTR`) and multi-file counting.
   - Prefix-by-prefix replay of every recorded answer list against `Prog.next`, `Prog.machine`,
     AND the universe-0 Stage-1 `StepMachine` (`catMachine`/`wcMachine`).
2. **Host `IO` development handler (`RunIO.runIO`) differential:**
   - Runs the exact same `catProg` and `wcProg` against real temporary files on disk, verifying
     byte-identical output AND step-for-step syscall trace identity with `Prog.next`/`Prog.machine`.
3. **Single-source-of-truth `CallSpec` P0 table (15 rows) & deduplicated BPF seccomp filter:**
   - All 15 `p0Table` rows encode cleanly (`Shell.Program.valid`, `Shell.encode`) and emit ledger rows.
   - `seccompBpf` deduplication & encoding soundness (`List.replicate 260 .read` encodes to 48 bytes,
     losslessly decodes via `BpfProgram.decode`, every `jt`/`jf < 256`, zero mod-256 wraparound).
   - `seccompBpf` allows reached syscalls on x86-64 and kills disallowed syscalls / non-x86-64 arch.
4. **Live Linux x86-64 ELF verification (`--run`):**
   - Positive P0 binary (`getrandom`, `clock_gettime`, `write`, `exit_group`) + seccomp kill control;
   - Duplicate-laden seccomp filter binary (`522` entries with `260×` duplicates) + negative control;
   - Extended P0 filesystem binary (`openat`, `pwrite64`, `pread64`, `statx` checking `stx_size`,
     `getdents64`, `close`, `write`, `exit_group`) under generated `CallSpec.seccompFilter`;
   - Startup `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` broken-pipe test (`-EPIPE` returned cleanly)
     plus negative control without `rt_sigaction` (killed by `SIGPIPE`);
   - All 4 certified standalone `IoShell` ELFs (`cat`/`wc` × `stdio`/`files`, 200 KiB multi-chunk
     binary with NULs, multi-file, `ENOENT`, and `/proc/self/status` verifying `NoNewPrivs: 1` &
     `Seccomp: 2`).
-/

set_option autoImplicit false

namespace IxCCTests.Sys.Suite

open IxCC IxCC.Sys IxCC.Sys.Programs IxCC.X86 IxCC.X86.Exe IxCC.X86.Exe.CallSpec IxCC.X86.Exe.IoShell
open IxCCTests.Src IxCCTests.Exe.Suite
open System

/-! ## Helpers -/

private def checkPrefixParity (a : Assert) (label : String) (p : Prog Unit) (tr : RunTrace) : IO Unit := do
  let m := Prog.machine p
  for i in [:tr.ops.length] do
    let pref := tr.answers.take i
    let expected := Action.request tr.ops[i]!
    let nextAct := Prog.next p pref
    let machAct := m.run m.init pref
    expect a (nextAct == expected)
      s!"{label}: Prog.next diverged at step {i}"
    expect a (machAct == expected)
      s!"{label}: Prog.machine diverged at step {i}"

private def checkStepMachineParity {S : Type} (a : Assert) (label : String)
    (m : Prog.StepMachine S) (tr : RunTrace) : IO Unit := do
  for i in [:tr.ops.length] do
    let pref := tr.answers.take i
    let expected := Action.request tr.ops[i]!
    let act := m.run m.init pref
    expect a (act == expected)
      s!"{label}: Type-0 StepMachine diverged at step {i}"

private def dummyProvenance : ELF.Provenance :=
  .ixir2 ⟨⟨Array.replicate 32 0x5a⟩, by decide⟩

private def buildMinimalObject : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[{ instructions := #[X86.Instr.mov .w64 .rax (.imm 0)], terminator := .ret }]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun e => s!"encode failed: {repr e}"
  (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := []
    provenance := dummyProvenance
  }).mapError fun e => s!"ELF.write failed: {repr e}"

private def movI (r : GPR) (v : Nat) : Shell.Instr :=
  .instr (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))

private def movR (d s : GPR) : Shell.Instr :=
  .instr (X86.Instr.mov .w64 d (.reg s))

private def at_ (b : GPR) (disp : Nat := 0) : MemAddr :=
  { base := some b, index := none, scale := .one, displacement := UInt32.ofNat disp }

private def ld (d : GPR) (a : MemAddr) : Shell.Instr :=
  .instr (X86.Instr.load .w64 d a)

private def addI (r : GPR) (v : Nat) : Shell.Instr :=
  .instr (X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v)))

private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
    c (UInt32.ofNat t) (UInt32.ofNat f)

private def cmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s }
    c (UInt32.ofNat t) (UInt32.ofNat f)

private def ifNonzero (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne (UInt32.ofNat t) (UInt32.ofNat f)

private def callBlk (b : Nat) : Shell.Instr :=
  .instr (.call (UInt32.ofNat b))

private def jumpBlk (b : Nat) : Terminator :=
  .jump (UInt32.ofNat b)

private def p0DataBytes (allowed : List P0Call) (addr : Nat) : ByteArray :=
  let filt := seccompFilter allowed
  let filtLen := (seccompBpf allowed).length
  let msg := "P0OK\n".toUTF8.data.toList
  ⟨(filt ++ le16 filtLen ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++ msg).toArray⟩

/-- Standalone shell program built directly from `CallSpec.seccompFilter` and
`CallSpec.emitBlock` templates for `prctl`, `seccomp`, `getrandom`, `clock_gettime`,
`write`, and `exit_group`. -/
private def p0TestShell (allowed : List P0Call) (dataAddr : Nat) : Shell.Program :=
  let filtLen := (seccompBpf allowed).length
  let fprog := dataAddr + 8 * filtLen
  let msgAddr := fprog + 16
  let stackTop := dataBase + 0xF000
  let bufAddr := dataBase + 0x1000
  let blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block := { instructions := is, terminator := t }
  { blocks := #[
      -- 0: setup stack, prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) via generated block 10
      blk #[movI .rsp stackTop, movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .rcx 0, movI .r8 0,
            callBlk 10]
        (ifNonzero .rax 6 1),
      -- 1: seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog) via generated block 11
      blk #[movI .rdi 1, movI .rsi 0, movI .rdx fprog, callBlk 11]
        (ifNonzero .rax 6 2),
      -- 2: getrandom(buf, 8, 0) via generated block 12; require rax == 8
      blk #[movI .rdi bufAddr, movI .rsi 8, movI .rdx 0, callBlk 12]
        (cmpI .rax 8 .ne 7 3),
      -- 3: clock_gettime(CLOCK_MONOTONIC=1, buf) via generated block 13; require rax == 0
      blk #[movI .rdi 1, movI .rsi bufAddr, callBlk 13]
        (ifNonzero .rax 8 4),
      -- 4: write(1, "P0OK\n", 5) via generated block 14; require rax == 5
      blk #[movI .rdi 1, movI .rsi msgAddr, movI .rdx 5, callBlk 14]
        (cmpI .rax 5 .ne 9 5),
      -- 5: exit_group(0) via generated block 15
      blk #[movI .rdi 0] (jumpBlk 15),
      -- 6..9: distinct failure exit statuses 75..78
      blk #[movI .rdi 75] (jumpBlk 15),
      blk #[movI .rdi 76] (jumpBlk 15),
      blk #[movI .rdi 77] (jumpBlk 15),
      blk #[movI .rdi 78] (jumpBlk 15),
      -- 10..15: generated CallSpec procedure blocks!
      (p0Spec .prctl).emitBlock,
      (p0Spec .seccomp).emitBlock,
      (p0Spec .getrandom).emitBlock,
      (p0Spec .clockGettime).emitBlock,
      (p0Spec .write).emitBlock,
      (p0Spec .exitGroup).emitBlock 15
    ] }

private def p0TestFrame (allowed : List P0Call) : Frame where
  data := p0DataBytes allowed
  code := p0TestShell allowed
  exports := []
  segments := [(dataBase, 0x10000)]

/-! ## Extended P0 Filesystem ELF (`openat`, `pwrite64`, `pread64`, `statx`, `getdents64`) -/

private def p0FsAllowed : List P0Call :=
  [.openat, .pwrite64, .pread64, .statx, .getdents64, .close, .write, .exitGroup]

private def p0FsDataBytes (addr : Nat) : ByteArray :=
  let filt := seccompFilter p0FsAllowed
  let filtLen := (seccompBpf p0FsAllowed).length
  let payload := "HELLO_P0_WORLD\n".toUTF8.data.toList
  ⟨(filt ++ le16 filtLen ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++ payload).toArray⟩

/-- Standalone shell exercising `openat`, `pwrite64`, `pread64`, `statx` (checking `stx_size == 20`),
`getdents64` (checking `rax > 0`), `close`, `write`, and `exit_group` under generated `CallSpec`
seccomp confinement. Expects `argv[1]` = temp file path, `argv[2]` = temp directory path. -/
private def p0FsShell (dataAddr : Nat) : Shell.Program :=
  let filtLen := (seccompBpf p0FsAllowed).length
  let fprog := dataAddr + 8 * filtLen
  let payAddr := fprog + 16
  let stackTop := dataBase + 0xF000
  let readBuf := dataBase + 0x1000
  let statxBuf := dataBase + 0x2000
  let dirBuf := dataBase + 0x3000
  let atFdcwdWord : Nat := 2 ^ 64 - 100
  let blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block := { instructions := is, terminator := t }
  { blocks := #[
      -- 0: read argv[1] -> r12, argv[2] -> r13, setup stack, prctl(NO_NEW_PRIVS)
      blk #[ld .r12 (at_ .rsp 16), ld .r13 (at_ .rsp 24),
            movI .rsp stackTop,
            movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .rcx 0, movI .r8 0,
            callBlk 13]
        (ifNonzero .rax 12 1),
      -- 1: seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog)
      blk #[movI .rdi 1, movI .rsi 0, movI .rdx fprog, callBlk 14]
        (ifNonzero .rax 12 2),
      -- 2: openat(AT_FDCWD, argv[1], O_RDWR|O_CREAT|O_TRUNC=0x242, 0o644=0x1a4)
      blk #[movI .rdi atFdcwdWord, movR .rsi .r12, movI .rdx 0x242, movI .rcx 0x1a4,
            callBlk 15]
        (cmpI .rax 0 .signedLt 12 3),
      -- 3: pwrite64(fd, "HELLO_P0_WORLD\n", 15, offset=5) -> require rax == 15
      blk #[movR .r14 .rax, movR .rdi .r14, movI .rsi payAddr, movI .rdx 15, movI .rcx 5,
            callBlk 16]
        (cmpI .rax 15 .ne 12 4),
      -- 4: pread64(fd, readBuf, 10, offset=5) -> require rax == 10 ("HELLO_P0_W")
      blk #[movR .rdi .r14, movI .rsi readBuf, movI .rdx 10, movI .rcx 5,
            callBlk 17]
        (cmpI .rax 10 .ne 12 5),
      -- 5: close(fd)
      blk #[movR .rdi .r14, callBlk 20]
        (ifNonzero .rax 12 6),
      -- 6: statx(AT_FDCWD, argv[1], 0, STATX_BASIC_STATS=0x7ff, statxBuf) -> require rax == 0
      blk #[movI .rdi atFdcwdWord, movR .rsi .r12, movI .rdx 0, movI .rcx 0x7ff, movI .r8 statxBuf,
            callBlk 18]
        (ifNonzero .rax 12 7),
      -- 7: verify stx_size at offset 0x28 == 20 (5 leading zero bytes + 15 payload bytes)
      blk #[movI .r10 statxBuf, ld .rax (at_ .r10 0x28)]
        (cmpI .rax 20 .ne 12 8),
      -- 8: openat(AT_FDCWD, argv[2], O_RDONLY|O_DIRECTORY=0x10000, 0)
      blk #[movI .rdi atFdcwdWord, movR .rsi .r13, movI .rdx 0x10000, movI .rcx 0,
            callBlk 15]
        (cmpI .rax 0 .signedLt 12 9),
      -- 9: getdents64(dirfd, dirBuf, 4096) -> require rax > 0
      blk #[movR .r14 .rax, movR .rdi .r14, movI .rsi dirBuf, movI .rdx 4096,
            callBlk 19]
        (cmpI .rax 0 .signedLe 12 10),
      -- 10: close(dirfd) and write(1, readBuf, 10) -> "HELLO_P0_W"
      blk #[movR .rdi .r14, callBlk 20,
            movI .rdi 1, movI .rsi readBuf, movI .rdx 10, callBlk 21]
        (cmpI .rax 10 .ne 12 11),
      -- 11: exit_group(0)
      blk #[movI .rdi 0] (jumpBlk 22),
      -- 12: failure exit_group(79)
      blk #[movI .rdi 79] (jumpBlk 22),
      -- 13..22: CallSpec generated syscall procedure blocks
      (p0Spec .prctl).emitBlock,
      (p0Spec .seccomp).emitBlock,
      (p0Spec .openat).emitBlock,
      (p0Spec .pwrite64).emitBlock,
      (p0Spec .pread64).emitBlock,
      (p0Spec .statx).emitBlock,
      (p0Spec .getdents64).emitBlock,
      (p0Spec .close).emitBlock,
      (p0Spec .write).emitBlock,
      (p0Spec .exitGroup).emitBlock 22
    ] }

private def p0FsFrame : Frame where
  data := p0FsDataBytes
  code := p0FsShell
  exports := []
  segments := [(dataBase, 0x10000)]

/-! ## Startup `SIGPIPE` Ignore ELF (`rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)`) -/

private def sigpipeAllowed : List P0Call := [.write, .exitGroup]

private def sigpipeDataBytes (addr : Nat) : ByteArray :=
  let filt := seccompFilter sigpipeAllowed
  let filtLen := (seccompBpf sigpipeAllowed).length
  -- Two 32-byte x86-64 struct kernel_sigaction records:
  -- 1. sigDfl: sa_handler=SIG_DFL(0), sa_flags=0, sa_restorer=0, sa_mask=0
  -- 2. sigIgn: sa_handler=SIG_IGN(1), sa_flags=0, sa_restorer=0, sa_mask=0
  let sigDfl := List.replicate 32 (0 : UInt8)
  let sigIgn := le64 1 ++ List.replicate 24 (0 : UInt8)
  let okMsg := "EPIPE_OK\n".toUTF8.data.toList
  ⟨(filt ++ le16 filtLen ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++ sigDfl ++ sigIgn ++ okMsg).toArray⟩

/-- Standalone shell testing startup `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)`:
First explicitly resets `SIGPIPE` to `SIG_DFL` (because Lean's runtime sets `SIG_IGN` which
POSIX `execve(2)` preserves across child processes):
- When `installSigIgn = true`: then calls `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)`, installs
  seccomp `[write, exitGroup]`, writes 4 KiB chunks to stdout until `write` returns `-EPIPE`
  (`2^64 - 32`), writes `"EPIPE_OK\n"` to stderr, and exits `0`.
- When `installSigIgn = false` (negative control): leaves `SIGPIPE` at `SIG_DFL`; writing to
  the broken pipe causes the kernel to kill the process with `SIGPIPE` (exit `141`, empty stderr). -/
private def sigpipeShell (installSigIgn : Bool) (dataAddr : Nat) : Shell.Program :=
  let filtLen := (seccompBpf sigpipeAllowed).length
  let fprog := dataAddr + 8 * filtLen
  let sigDflAddr := fprog + 16
  let sigIgnAddr := sigDflAddr + 32
  let okMsgAddr := sigIgnAddr + 32
  let stackTop := dataBase + 0xF000
  let writeBuf := dataBase + 0x1000
  let negEpipe : Nat := 2 ^ 64 - 32
  let blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block := { instructions := is, terminator := t }
  { blocks := #[
      -- 0: setup stack, force SIGPIPE -> SIG_DFL regardless of parent disposition
      blk #[movI .rsp stackTop,
            movI .rdi 13, movI .rsi sigDflAddr, movI .rdx 0, movI .rcx 8,
            callBlk 10]
        (ifNonzero .rax 9 1),
      -- 1: optional startup guard rt_sigaction(SIGPIPE=13, &sigIgn, NULL=0, 8)
      if installSigIgn then
        blk #[movI .rdi 13, movI .rsi sigIgnAddr, movI .rdx 0, movI .rcx 8,
              callBlk 10]
          (ifNonzero .rax 9 2)
      else
        blk #[] (jumpBlk 2),
      -- 2: prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
      blk #[movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .rcx 0, movI .r8 0, callBlk 11]
        (ifNonzero .rax 9 3),
      -- 3: seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog); r12 := 0 loop counter
      blk #[movI .rdi 1, movI .rsi 0, movI .rdx fprog, callBlk 12, movI .r12 0]
        (ifNonzero .rax 9 4),
      -- 4: write(1, writeBuf, 4096) in loop (up to 256 iterations = 1 MiB > 64 KiB pipe buffer)
      blk #[movI .rdi 1, movI .rsi writeBuf, movI .rdx 4096, callBlk 13]
        (cmpI .rax 0 .signedLt 6 5),
      -- 5: succeeded (pipe buffer not yet full), iterate up to 256 times
      blk #[addI .r12 1] (cmpI .r12 256 .unsignedLt 4 9),
      -- 6: got negative errno; require rax == -EPIPE (-32)
      blk #[movI .rcx negEpipe] (cmpR .rax .rcx .eq 7 9),
      -- 7: write(2, "EPIPE_OK\n", 9) to stderr
      blk #[movI .rdi 2, movI .rsi okMsgAddr, movI .rdx 9, callBlk 13]
        (cmpI .rax 9 .ne 9 8),
      -- 8: exit_group(0)
      blk #[movI .rdi 0] (jumpBlk 14),
      -- 9: fail exit_group(79)
      blk #[movI .rdi 79] (jumpBlk 14),
      -- 10..14: CallSpec generated syscall procedure blocks
      (p0Spec .rtSigaction).emitBlock,
      (p0Spec .prctl).emitBlock,
      (p0Spec .seccomp).emitBlock,
      (p0Spec .write).emitBlock,
      (p0Spec .exitGroup).emitBlock 14
    ] }

private def sigpipeFrame (installSigIgn : Bool) : Frame where
  data := sigpipeDataBytes
  code := sigpipeShell installSigIgn
  exports := []
  segments := [(dataBase, 0x10000)]

private def runExeStdin (exe : FilePath) (args : Array String) (stdinBytes : ByteArray) :
    IO (UInt32 × ByteArray × String) := do
  let child ← IO.Process.spawn {
    cmd := exe.toString
    args
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let (stdin, child) ← child.takeStdin
  let stdoutTask ← IO.asTask (child.stdout.readBinToEnd)
  let stderrTask ← IO.asTask (child.stderr.readToEnd)
  stdin.write stdinBytes
  stdin.flush
  drop stdin
  let code ← child.wait
  let outBytes ← IO.ofExcept stdoutTask.get
  let errStr ← IO.ofExcept stderrTask.get
  pure (code, outBytes, errStr)
where
  drop {α : Type} (_ : α) : IO Unit := pure ()

private def runWithBrokenStdoutPipe (exe : FilePath) : IO (UInt32 × String) := do
  -- Run `<exe> | :` under bash so stdout is a real pipe whose reader exits immediately.
  -- `:` is a shell builtin (zero external binaries) and `<exe>` writes > 64 KiB pipe buffer,
  -- guaranteeing deterministic SIGPIPE / -EPIPE delivery with zero timing race.
  let out ← IO.Process.output {
    cmd := "bash"
    args := #["-c", s!"\"{exe.toString}\" | :; exit $\{PIPESTATUS[0]}"]
  }
  pure (out.exitCode, out.stderr)

private def runFileArgWithBrokenStdoutPipe (exe argFile : FilePath) : IO (UInt32 × String) := do
  let out ← IO.Process.output {
    cmd := "bash"
    args := #["-c", s!"\"{exe.toString}\" \"{argFile.toString}\" | :; exit $\{PIPESTATUS[0]}"]
  }
  pure (out.exitCode, out.stderr)

private def runStdinFileWithBrokenStdoutPipe (exe stdinFile : FilePath) : IO (UInt32 × String) := do
  let out ← IO.Process.output {
    cmd := "bash"
    args := #["-c", s!"\"{exe.toString}\" < \"{stdinFile.toString}\" | :; exit $\{PIPESTATUS[0]}"]
  }
  pure (out.exitCode, out.stderr)

/-! ## Test suite entry point -/

def part : Part := fun a o work => do
  let mut lines : Array String := #[]

  -- 1. `catProg` deterministic trace, `Prog.machine_next`, & Type-0 `catMachine` prefix parity
  let binPayload : ByteArray := ⟨(List.range 256).map UInt8.ofNat |>.toArray⟩
  let asciiPayload : ByteArray := "hello rust-parity p3!\nsecond line\n".toUTF8
  for (label, payload, rChunk, wChunk, eintr) in [
    ("cat empty", ByteArray.empty, 4096, 4096, 0),
    ("cat ascii", asciiPayload, 4096, 4096, 0),
    ("cat 256B binary NULs + short r/w + EINTR", binPayload, 7, 3, 5)
  ] do
    let p := catProg [] 64
    let m0 := catMachine [] 64
    let tr := runSimulated p
      { stdin := payload, maxReadChunk := rChunk, maxWriteChunk := wChunk, eintrEvery := eintr }
    expect a (tr.completed && tr.exitCode == some 0 && tr.stdout.data == payload.data && tr.stderr.isEmpty)
      s!"{label}: completed={tr.completed} exit={repr tr.exitCode} outLen={tr.stdout.size} expLen={payload.size}"
    checkPrefixParity a label p tr
    checkStepMachineParity a label m0 tr

  -- Multi-file `catProg` and `ENOENT` error path
  let f1Name := "a.txt".toUTF8
  let f2Name := "b.bin".toUTF8
  let f1Data := "part one\n".toUTF8
  let f2Data : ByteArray := ⟨#[0x00, 0x42, 0xff, 0x0a]⟩
  let catMulti := catProg [f1Name, f2Name] 8
  let trCatMulti := runSimulated catMulti
    { files := [(f1Name, f1Data), (f2Name, f2Data)], maxReadChunk := 3, maxWriteChunk := 2, eintrEvery := 7 }
  expect a (trCatMulti.completed && trCatMulti.exitCode == some 0 &&
      trCatMulti.stdout.data == (f1Data ++ f2Data).data && trCatMulti.stderr.isEmpty)
    s!"cat multi-file: exit={repr trCatMulti.exitCode} outLen={trCatMulti.stdout.size}"
  checkPrefixParity a "cat multi-file" catMulti trCatMulti
  checkStepMachineParity a "cat multi-file" (catMachine [f1Name, f2Name] 8) trCatMulti

  let catMissing := catProg ["missing.txt".toUTF8] 64
  let trCatMissing := runSimulated catMissing { files := [] }
  expect a (trCatMissing.completed && trCatMissing.exitCode == some 1 &&
      trCatMissing.stdout.isEmpty && !trCatMissing.stderr.isEmpty)
    s!"cat missing file: exit={repr trCatMissing.exitCode}"
  checkPrefixParity a "cat missing" catMissing trCatMissing
  checkStepMachineParity a "cat missing" (catMachine ["missing.txt".toUTF8] 64) trCatMissing

  -- 2. `wcProg` counts, chunk-boundary invariance, `Prog.machine_next`, & Type-0 `wcMachine` parity
  let wcCases : List (String × ByteArray × String) := [
    ("wc empty", ByteArray.empty, "0 0 0\n"),
    ("wc single word no nl", "hello".toUTF8, "0 1 5\n"),
    ("wc multi-line spaces", "  one\ttwo\nthree\r\nfour five \n".toUTF8, "3 5 28\n"),
    ("wc binary with NUL", ⟨#[0x00, 0x20, 0x0a, 0x41, 0x00, 0x0a]⟩, "2 2 6\n")
  ]
  for (label, payload, expectedOut) in wcCases do
    let p := wcProg [] 64
    let m0 := wcMachine [] 64
    let trFull := runSimulated p { stdin := payload, maxReadChunk := 4096 }
    let tr1B := runSimulated p { stdin := payload, maxReadChunk := 1, maxWriteChunk := 2, eintrEvery := 4 }
    expect a (trFull.completed && trFull.exitCode == some 0 && trFull.stdout.data == expectedOut.toUTF8.data)
      s!"{label} (full): got {repr ((String.fromUTF8? trFull.stdout).getD "<bin>")} expected {repr expectedOut}"
    expect a (tr1B.completed && tr1B.exitCode == some 0 && tr1B.stdout.data == expectedOut.toUTF8.data)
      s!"{label} (1B chunks + EINTR): got {repr ((String.fromUTF8? tr1B.stdout).getD "<bin>")} expected {repr expectedOut}"
    checkPrefixParity a s!"{label} (1B)" p tr1B
    checkStepMachineParity a s!"{label} (1B)" m0 tr1B

  let wcMulti := wcProg [f1Name, f2Name] 5
  let trWcMulti := runSimulated wcMulti { files := [(f1Name, f1Data), (f2Name, f2Data)], maxReadChunk := 2 }
  expect a (trWcMulti.completed && trWcMulti.exitCode == some 0 &&
      trWcMulti.stdout.data == "2 3 13\n".toUTF8.data)
    s!"wc multi-file: got {repr ((String.fromUTF8? trWcMulti.stdout).getD "<bin>")}"
  checkPrefixParity a "wc multi-file" wcMulti trWcMulti
  checkStepMachineParity a "wc multi-file" (wcMachine [f1Name, f2Name] 5) trWcMulti

  -- 3. Host `RunIO` differential on real temp files on disk
  let disk1 := work / "sys_cat_1.txt"
  let disk2 := work / "sys_cat_2.bin"
  IO.FS.writeBinFile disk1 f1Data
  IO.FS.writeBinFile disk2 f2Data
  let diskPaths := [disk1.toString.toUTF8, disk2.toString.toUTF8]
  let catDisk := catProg diskPaths 5
  let trCatIO ← runIO catDisk
  expect a (trCatIO.completed && trCatIO.exitCode == some 0 &&
      trCatIO.stdout.data == (f1Data ++ f2Data).data && trCatIO.stderr.isEmpty)
    s!"RunIO cat on real files: exit={repr trCatIO.exitCode} outLen={trCatIO.stdout.size}"
  checkPrefixParity a "RunIO cat real files" catDisk trCatIO
  checkStepMachineParity a "RunIO cat real files" (catMachine diskPaths 5) trCatIO

  let wcDisk := wcProg diskPaths 5
  let trWcIO ← runIO wcDisk
  expect a (trWcIO.completed && trWcIO.exitCode == some 0 &&
      trWcIO.stdout.data == "2 3 13\n".toUTF8.data && trWcIO.stderr.isEmpty)
    s!"RunIO wc on real files: got {repr ((String.fromUTF8? trWcIO.stdout).getD "<bin>")}"
  checkPrefixParity a "RunIO wc real files" wcDisk trWcIO
  checkStepMachineParity a "RunIO wc real files" (wcMachine diskPaths 5) trWcIO
  lines := lines.push "Prog.next / Prog.machine_next / Type-0 StepMachine / RunIO differential (cat & wc): OK"

  -- 4. `CallSpec` 15-row P0 table, deduplicated BPF seccomp encoding soundness, and ledger generation
  expect a (p0Table.length == 15) s!"expected 15 CallSpec rows, got {p0Table.length}"
  for spec in p0Table do
    expect a (spec.emitProc.valid) s!"CallSpec.emitProc invalid for {spec.name}"
    expect a ((Shell.encode spec.emitProc).isOk) s!"CallSpec.emitProc failed to encode for {spec.name}"
  expect a ((p0LedgerTable.splitOn "clock_gettime(2)").length > 1 &&
      (p0LedgerTable.splitOn "getrandom(2)").length > 1 &&
      (p0LedgerTable.splitOn "pread64(2)").length > 1 &&
      (p0LedgerTable.splitOn "pwrite64(2)").length > 1 &&
      (p0LedgerTable.splitOn "statx(2)").length > 1 &&
      (p0LedgerTable.splitOn "getdents64(2)").length > 1 &&
      (p0LedgerTable.splitOn "rt_sigaction(2)").length > 1)
    "p0LedgerTable contains all P0 man pages"

  -- Duplicate-laden seccomp filter negative control (`List.replicate 260 .read`, P1 #3)
  let dupRead : List P0Call := List.replicate 260 .read
  let dupBpf := seccompBpf dupRead
  let dupBytes := seccompFilter dupRead
  expect a (dupBpf.length == 6 && dupBytes.length == 48)
    s!"seccompBpf deduplication failed: len={dupBpf.length} bytes={dupBytes.length}"
  expect a (BpfProgram.decode dupBytes == some dupBpf)
    "seccompFilter(List.replicate 260 .read) decodes losslessly without mod-256 wraparound"
  expect a (dupBpf.all fun ins => ins.jt < 256 && ins.jf < 256 && ins.k < 2 ^ 32)
    "seccompBpf(List.replicate 260 .read) fits u8 jumps and u32 k"
  expect a (dupBpf.eval auditArchX8664 0 == some seccompRetAllow &&
      dupBpf.eval auditArchX8664 257 == some seccompRetKillProcess &&
      dupBpf.eval 0x40000003 0 == some seccompRetKillProcess)
    "deduplicated dupRead BPF allows read and kills openat/wrong-arch"

  let stdioFilter := seccompBpf [.read, .write, .exitGroup]
  expect a (stdioFilter.eval auditArchX8664 0 == some seccompRetAllow) "stdio BPF allows read"
  expect a (stdioFilter.eval auditArchX8664 1 == some seccompRetAllow) "stdio BPF allows write"
  expect a (stdioFilter.eval auditArchX8664 231 == some seccompRetAllow) "stdio BPF allows exit_group"
  expect a (stdioFilter.eval auditArchX8664 257 == some seccompRetKillProcess) "stdio BPF kills openat"
  expect a (stdioFilter.eval auditArchX8664 41 == some seccompRetKillProcess) "stdio BPF kills socket"
  expect a (stdioFilter.eval auditArchX8664 59 == some seccompRetKillProcess) "stdio BPF kills execve"
  expect a (stdioFilter.eval 0x40000003 0 == some seccompRetKillProcess) "stdio BPF kills non-x86-64 arch"

  -- P0Event.toAnswer? `.openat` (< 2^31) and `.close` (== 0) return-value bounds
  expect a ((P0Event.call .openat [] [] [] (some 3)).toAnswer? == some (.openatOk ⟨3⟩))
    "P0Event.toAnswer? accepts openat fd=3"
  expect a ((P0Event.call .openat [] [] [] (some 0x80000000)).toAnswer? == none)
    "P0Event.toAnswer? rejects openat res=0x80000000 (>= 2^31)"
  expect a ((P0Event.call .openat [] [] [] (some 0x100000003)).toAnswer? == none)
    "P0Event.toAnswer? rejects openat res=0x100000003 (truncation guard)"
  expect a ((P0Event.call .close [] [] [] (some 0)).toAnswer? == some .closeOk)
    "P0Event.toAnswer? accepts close res=0"
  expect a ((P0Event.call .close [] [] [] (some 1)).toAnswer? == none)
    "P0Event.toAnswer? rejects close res=1 (nonzero)"

  -- 5. Standalone ELF assembly + Shell.check for all P0, duplicate-BPF, FS, and SIGPIPE binaries
  let minObj ← IO.ofExcept buildMinimalObject
  let okAllowed : List P0Call := [.clockGettime, .getrandom, .write, .exitGroup]
  let badAllowed : List P0Call := [.write, .exitGroup]
  let dupOkAllowed : List P0Call :=
    List.replicate 260 .write ++ List.replicate 260 .exitGroup ++ [.clockGettime, .getrandom]
  let dupBadAllowed : List P0Call :=
    List.replicate 260 .write ++ List.replicate 260 .exitGroup
  let checkFrame := fun (lbl : String) (fr : Frame) => do
    let c ← match writeFor fr minObj with
      | .ok c => pure c
      | .error e => throw (IO.userError s!"{lbl} writeFor failed: {e.render}")
    expect a (shellOk fr minObj c.plan c.bytes) s!"Shell.check accepts {lbl}"
    pure c.bytes

  let okBytes ← checkFrame "CallSpec P0 ELF (positive)" (p0TestFrame okAllowed)
  let badBytes ← checkFrame "CallSpec P0 ELF (seccomp kill control)" (p0TestFrame badAllowed)
  let dupOkBytes ← checkFrame "CallSpec dup-522 BPF ELF (positive)" (p0TestFrame dupOkAllowed)
  let dupBadBytes ← checkFrame "CallSpec dup-522 BPF ELF (kill control)" (p0TestFrame dupBadAllowed)
  let fsBytes ← checkFrame "CallSpec P0 FS ELF (pread64/pwrite64/statx/getdents64)" p0FsFrame
  let sigIgnBytes ← checkFrame "CallSpec SIGPIPE ignore ELF" (sigpipeFrame true)
  let sigDflBytes ← checkFrame "CallSpec SIGPIPE default negative control ELF" (sigpipeFrame false)
  let auxvBytes ← checkFrame "Startup envp/auxv probe ELF" Startup.startupProbeFrame

  -- 6. Certified standalone streaming `cat` & `wc` ELFs (`IoShell`)
  let catStdioElf ← match IoShell.emitStandalone .cat .stdio with
    | .ok bs => pure bs
    | .error e => throw (IO.userError s!"IoShell.emitStandalone(cat, stdio) failed: {e.render}")
  let catFilesElf ← match IoShell.emitStandalone .cat .files with
    | .ok bs => pure bs
    | .error e => throw (IO.userError s!"IoShell.emitStandalone(cat, files) failed: {e.render}")
  let wcStdioElf ← match IoShell.emitStandalone .wc .stdio with
    | .ok bs => pure bs
    | .error e => throw (IO.userError s!"IoShell.emitStandalone(wc, stdio) failed: {e.render}")
  let wcFilesElf ← match IoShell.emitStandalone .wc .files with
    | .ok bs => pure bs
    | .error e => throw (IO.userError s!"IoShell.emitStandalone(wc, files) failed: {e.render}")
  expect a (catStdioElf.size > 0 && catFilesElf.size > 0 && wcStdioElf.size > 0 && wcFilesElf.size > 0)
    "IoShell emits non-empty certified ELFs for cat/wc x stdio/files"

  if o.run then
    -- 5a. Positive P0 & seccomp negative control
    let okPath := work / "callspec_p0_ok"
    IxCCTests.Exe.writeExe okPath okBytes
    let rOk ← IxCCTests.Exe.run okPath []
    expect a (rOk.code == 0 && rOk.stdout == "P0OK\n" && rOk.stderr == "")
      s!"live CallSpec P0 ELF (getrandom+clock_gettime+write+exit_group): code={rOk.code} out={repr rOk.stdout} err={repr rOk.stderr}"

    let badPath := work / "callspec_p0_killed"
    IxCCTests.Exe.writeExe badPath badBytes
    let rBad ← IxCCTests.Exe.run badPath []
    expect a (rBad.code != 0 && rBad.stdout == "")
      s!"live CallSpec P0 seccomp negative control: expected kill, got code={rBad.code} out={repr rBad.stdout}"

    -- 5b. Live duplicate-522 BPF seccomp filter test & negative control
    let dupOkPath := work / "callspec_dup_ok"
    IxCCTests.Exe.writeExe dupOkPath dupOkBytes
    let rDupOk ← IxCCTests.Exe.run dupOkPath []
    expect a (rDupOk.code == 0 && rDupOk.stdout == "P0OK\n" && rDupOk.stderr == "")
      s!"live dup-522 BPF ELF: code={rDupOk.code} out={repr rDupOk.stdout} err={repr rDupOk.stderr}"

    let dupBadPath := work / "callspec_dup_killed"
    IxCCTests.Exe.writeExe dupBadPath dupBadBytes
    let rDupBad ← IxCCTests.Exe.run dupBadPath []
    expect a (rDupBad.code != 0 && rDupBad.stdout == "")
      s!"live dup-522 BPF kill control: code={rDupBad.code} out={repr rDupBad.stdout}"

    -- 5c. Live P0 filesystem binary (`openat`, `pwrite64`, `pread64`, `statx`, `getdents64`)
    let fsPath := work / "callspec_p0_fs"
    let fsTarget := work / "p0_fs_rw_test.bin"
    IxCCTests.Exe.writeExe fsPath fsBytes
    let rFs ← IxCCTests.Exe.run fsPath [fsTarget.toString, work.toString]
    expect a (rFs.code == 0 && rFs.stdout == "HELLO_P0_W" && rFs.stderr == "")
      s!"live CallSpec P0 FS ELF (pread64/pwrite64/statx/getdents64): code={rFs.code} out={repr rFs.stdout} err={repr rFs.stderr}"

    -- 5d. Live `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` broken-pipe test + negative control
    let sigIgnPath := work / "callspec_sigpipe_ign"
    let sigDflPath := work / "callspec_sigpipe_dfl"
    IxCCTests.Exe.writeExe sigIgnPath sigIgnBytes
    IxCCTests.Exe.writeExe sigDflPath sigDflBytes
    let (cIgn, eIgn) ← runWithBrokenStdoutPipe sigIgnPath
    expect a (cIgn == 0 && eIgn == "EPIPE_OK\n")
      s!"live SIGPIPE ignore ELF: expected exit 0 & EPIPE_OK, got code={cIgn} err={repr eIgn}"
    let (cDfl, eDfl) ← runWithBrokenStdoutPipe sigDflPath
    expect a (cDfl != 0 && eDfl == "")
      s!"live SIGPIPE default negative control: expected kill, got code={cDfl} err={repr eDfl}"

    -- 5e. Live Linux x86-64 `argv`/`envp`/`auxv` startup probe (`AT_PAGESZ == 4096`, `AT_RANDOM != 0`)
    let auxvPath := work / "startup_auxv_probe"
    IxCCTests.Exe.writeExe auxvPath auxvBytes
    let rAuxv ← IxCCTests.Exe.run auxvPath ["arg1", "arg2"]
    expect a (rAuxv.code == 0 && rAuxv.stdout == "AUXV_OK\n" && rAuxv.stderr == "")
      s!"live Startup envp/auxv probe ELF: code={rAuxv.code} out={repr rAuxv.stdout} err={repr rAuxv.stderr}"

    -- Write certified standalone `cat` and `wc` ELFs
    let catStdioPath := work / "ixcc_cat_stdio"
    let catFilesPath := work / "ixcc_cat_files"
    let wcStdioPath := work / "ixcc_wc_stdio"
    let wcFilesPath := work / "ixcc_wc_files"
    IxCCTests.Exe.writeExe catStdioPath catStdioElf
    IxCCTests.Exe.writeExe catFilesPath catFilesElf
    IxCCTests.Exe.writeExe wcStdioPath wcStdioElf
    IxCCTests.Exe.writeExe wcFilesPath wcFilesElf

    -- Multi-chunk (> 3 * 64 KiB) binary + text payload
    let big200k : ByteArray :=
      ⟨(List.range 200000).map (fun i =>
        if i % 40 == 39 then (0x0a : UInt8)
        else if i % 7 == 0 then (0x20 : UInt8)
        else if i % 101 == 0 then (0x00 : UInt8)
        else UInt8.ofNat (0x41 + i % 26)) |>.toArray⟩

    -- 6a. Live `cat` (.stdio) on empty, ASCII, and 200 KiB multi-chunk binary
    for (label, payload) in [("empty", ByteArray.empty), ("ascii", asciiPayload), ("200KiB multi-chunk", big200k)] do
      let (code, outBytes, errStr) ← runExeStdin catStdioPath #[] payload
      expect a (code == 0 && outBytes.data == payload.data && errStr == "")
        s!"live IoShell cat(stdio) {label}: code={code} outLen={outBytes.size} expLen={payload.size} err={repr errStr}"

    -- 6b. Live `cat` (.files): stdin fallback, multi-file concat, ENOENT, broken-pipe EPIPE, and /proc/self/status!
    let big200kPath := work / "big_200k.bin"
    IO.FS.writeBinFile big200kPath big200k
    let (cPipeStdio, ePipeStdio) ← runStdinFileWithBrokenStdoutPipe catStdioPath big200kPath
    expect a (cPipeStdio == 1 && ePipeStdio == "cat: I/O error\n")
      s!"live IoShell cat(stdio) broken-pipe EPIPE: expected exit 1 & cat: I/O error, got code={cPipeStdio} err={repr ePipeStdio}"
    let (cPipeFiles, ePipeFiles) ← runFileArgWithBrokenStdoutPipe catFilesPath big200kPath
    expect a (cPipeFiles == 1 && ePipeFiles == "cat: I/O error\n")
      s!"live IoShell cat(files) broken-pipe EPIPE: expected exit 1 & cat: I/O error, got code={cPipeFiles} err={repr ePipeFiles}"

    let (cFb, oFb, eFb) ← runExeStdin catFilesPath #[] big200k
    expect a (cFb == 0 && oFb.data == big200k.data && eFb == "")
      s!"live IoShell cat(files) stdin fallback: code={cFb} outLen={oFb.size}"

    let (cMf, oMf, eMf) ← runExeStdin catFilesPath #[disk1.toString, disk2.toString] ByteArray.empty
    expect a (cMf == 0 && oMf.data == (f1Data ++ f2Data).data && eMf == "")
      s!"live IoShell cat(files) multi-file: code={cMf} outLen={oMf.size} err={repr eMf}"

    let (cNo, oNo, eNo) ← runExeStdin catFilesPath #[(work / "no_such_file_xyz").toString] ByteArray.empty
    expect a (cNo == 1 && oNo.isEmpty && eNo == "cat: I/O error\n")
      s!"live IoShell cat(files) ENOENT: code={cNo} outLen={oNo.size} err={repr eNo}"

    -- Kernel seccomp confinement proof via /proc/self/status!
    let (cSec, oSec, eSec) ← runExeStdin catFilesPath #["/proc/self/status"] ByteArray.empty
    let secText := (String.fromUTF8? oSec).getD ""
    expect a (cSec == 0 && eSec == "" &&
        (secText.splitOn "NoNewPrivs:\t1").length > 1 &&
        (secText.splitOn "Seccomp:\t2").length > 1)
      s!"live IoShell /proc/self/status confinement check failed: code={cSec} err={repr eSec}"

    -- 6c. Live `wc` (.stdio) matching `WcCounts` on all edge cases + 200 KiB multi-chunk payload
    for (label, payload, expectedOut) in wcCases do
      let (code, outBytes, errStr) ← runExeStdin wcStdioPath #[] payload
      expect a (code == 0 && outBytes.data == expectedOut.toUTF8.data && errStr == "")
        s!"live IoShell wc(stdio) {label}: code={code} got={repr ((String.fromUTF8? outBytes).getD "<bin>")} exp={repr expectedOut} err={repr errStr}"

    let expBig200k := (({} : WcCounts).update big200k).render
    let (cWb, oWb, eWb) ← runExeStdin wcStdioPath #[] big200k
    expect a (cWb == 0 && oWb.data == expBig200k.data && eWb == "")
      s!"live IoShell wc(stdio) 200KiB: code={cWb} got={repr ((String.fromUTF8? oWb).getD "<bin>")} exp={repr ((String.fromUTF8? expBig200k).getD "<bin>")}"

    -- 6d. Live `wc` (.files): stdin fallback, multi-file, ENOENT, and /proc/self/status
    let (cWmf, oWmf, eWmf) ← runExeStdin wcFilesPath #[disk1.toString, disk2.toString] ByteArray.empty
    expect a (cWmf == 0 && oWmf.data == "2 3 13\n".toUTF8.data && eWmf == "")
      s!"live IoShell wc(files) multi-file: code={cWmf} got={repr ((String.fromUTF8? oWmf).getD "<bin>")} err={repr eWmf}"

    let (cWno, oWno, eWno) ← runExeStdin wcFilesPath #[(work / "no_such_file_xyz").toString] ByteArray.empty
    expect a (cWno == 1 && oWno.isEmpty && eWno == "wc: I/O error\n")
      s!"live IoShell wc(files) ENOENT: code={cWno} outLen={oWno.size} err={repr eWno}"

    let (cWps, oWps, eWps) ← runExeStdin wcFilesPath #["/proc/self/status"] ByteArray.empty
    expect a (cWps == 0 && !oWps.isEmpty && eWps == "")
      s!"live IoShell wc(files) /proc/self/status: code={cWps} err={repr eWps}"

    lines := lines.push "live Linux x86-64 CallSpec P0 (15 syscalls, dup-522 BPF, pread64/pwrite64/statx/getdents64, SIGPIPE ignore) + IoShell cat/wc ELFs: OK"
  else
    lines := lines.push "live Linux x86-64 CallSpec P0 + IoShell cat/wc ELFs skipped (pass --run)"

  return lines

end IxCCTests.Sys.Suite
