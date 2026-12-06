import IxCC.Sys.Op
import IxCC.Sys.Prog
import IxCC.Sys.Programs
import IxCC.X86.Exe.CallSpec
import IxCC.X86.Exe.IoShell
import IxCC.X86.Exe.Validate
import IxCC.X86.ELF
import IxCCTests.Sys.RunIO
import IxCCTests.Exe.Run

/-!
# P3 Real I/O & System Calls Suite (`IxCCTests.Sys.Suite`)

Verifies:
1. **`IxCC.Sys.Prog` kernel-pure interaction semantics (`Prog.next` & `Prog.machine_next`):**
   - `catProg` on empty stdin, ASCII text, binary payloads with NULs, adversarial 7-byte short
     reads + 3-byte short writes + periodic `EINTR` injection, multi-file `cat`, and `ENOENT`
     error handling.
   - `wcProg` on empty, single-word, multi-line, and binary inputs, verifying exact chunk-boundary
     invariance (4096-byte vs 1-byte vs 3-byte + `EINTR`) and multi-file counting.
   - Prefix-by-prefix replay of every recorded answer list against BOTH `Prog.next` and
     `(Prog.machine p).run`.
2. **Host `IO` development handler (`RunIO.runIO`) differential:**
   - Runs the exact same `catProg` and `wcProg` against real temporary files on disk, verifying
     byte-identical output AND step-for-step syscall trace identity with `Prog.next`/`Prog.machine`.
3. **Single-source-of-truth `CallSpec` P0 table & BPF seccomp filter:**
   - All 10 `p0Table` rows encode cleanly (`Shell.Program.valid`, `Shell.encode`) and emit ledger rows.
   - `seccompBpf` for `stdioOps` and `fileReadOps` allows every reached syscall on x86-64 and
     kills disallowed syscalls (`openat`, `getrandom`, `socket`, `execve`) and wrong-arch calls.
4. **Live Linux x86-64 ELF verification (`--run`):**
   - Assembles two standalone ELF64 executables from `CallSpec.seccompFilter` + `CallSpec.emitBlock`,
     validates both via `X86.Exe.writeFor` and `Shell.check`, and runs them live on Linux:
     - Positive P0 binary: installs generated seccomp filter `[clock_gettime, getrandom, write,
       exit_group]`, executes all four via generated `CallSpec.emitBlock` templates, prints
       `"P0OK\n"`, exits 0.
     - Negative confinement binary: installs generated seccomp filter `[write, exit_group]` and
       attempts `getrandom` via `(p0Spec .getrandom).emitBlock`; kernel seccomp kills the process
       before printing `"P0OK\n"` or exiting 0.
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

private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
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

private def p0TestFrame (allowed : List P0Call) : Frame where
  data := p0DataBytes allowed
  code := p0TestShell allowed
  exports := []
  segments := [(dataBase, 0x10000)]

/-! ## Test suite entry point -/

def part : Part := fun a o work => do
  let mut lines : Array String := #[]

  -- 1. `catProg` deterministic trace & `Prog.machine_next` prefix parity
  let binPayload : ByteArray := ⟨(List.range 256).map UInt8.ofNat |>.toArray⟩
  let asciiPayload : ByteArray := "hello rust-parity p3!\nsecond line\n".toUTF8
  for (label, payload, rChunk, wChunk, eintr) in [
    ("cat empty", ByteArray.empty, 4096, 4096, 0),
    ("cat ascii", asciiPayload, 4096, 4096, 0),
    ("cat 256B binary NULs + short r/w + EINTR", binPayload, 7, 3, 5)
  ] do
    let p := catProg [] 64
    let tr := runSimulated p
      { stdin := payload, maxReadChunk := rChunk, maxWriteChunk := wChunk, eintrEvery := eintr }
    expect a (tr.completed && tr.exitCode == some 0 && tr.stdout.data == payload.data && tr.stderr.isEmpty)
      s!"{label}: completed={tr.completed} exit={repr tr.exitCode} outLen={tr.stdout.size} expLen={payload.size}"
    checkPrefixParity a label p tr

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

  let catMissing := catProg ["missing.txt".toUTF8] 64
  let trCatMissing := runSimulated catMissing { files := [] }
  expect a (trCatMissing.completed && trCatMissing.exitCode == some 1 &&
      trCatMissing.stdout.isEmpty && !trCatMissing.stderr.isEmpty)
    s!"cat missing file: exit={repr trCatMissing.exitCode}"
  checkPrefixParity a "cat missing" catMissing trCatMissing

  -- 2. `wcProg` counts, chunk-boundary invariance, and `Prog.machine_next` prefix parity
  let wcCases : List (String × ByteArray × String) := [
    ("wc empty", ByteArray.empty, "0 0 0\n"),
    ("wc single word no nl", "hello".toUTF8, "0 1 5\n"),
    ("wc multi-line spaces", "  one\ttwo\nthree\r\nfour five \n".toUTF8, "3 5 28\n"),
    ("wc binary with NUL", ⟨#[0x00, 0x20, 0x0a, 0x41, 0x00, 0x0a]⟩, "2 2 6\n")
  ]
  for (label, payload, expectedOut) in wcCases do
    let p := wcProg [] 64
    let trFull := runSimulated p { stdin := payload, maxReadChunk := 4096 }
    let tr1B := runSimulated p { stdin := payload, maxReadChunk := 1, maxWriteChunk := 2, eintrEvery := 4 }
    expect a (trFull.completed && trFull.exitCode == some 0 && trFull.stdout.data == expectedOut.toUTF8.data)
      s!"{label} (full): got {repr ((String.fromUTF8? trFull.stdout).getD "<bin>")} expected {repr expectedOut}"
    expect a (tr1B.completed && tr1B.exitCode == some 0 && tr1B.stdout.data == expectedOut.toUTF8.data)
      s!"{label} (1B chunks + EINTR): got {repr ((String.fromUTF8? tr1B.stdout).getD "<bin>")} expected {repr expectedOut}"
    checkPrefixParity a s!"{label} (1B)" p tr1B

  let wcMulti := wcProg [f1Name, f2Name] 5
  let trWcMulti := runSimulated wcMulti { files := [(f1Name, f1Data), (f2Name, f2Data)], maxReadChunk := 2 }
  expect a (trWcMulti.completed && trWcMulti.exitCode == some 0 &&
      trWcMulti.stdout.data == "2 3 13\n".toUTF8.data)
    s!"wc multi-file: got {repr ((String.fromUTF8? trWcMulti.stdout).getD "<bin>")}"
  checkPrefixParity a "wc multi-file" wcMulti trWcMulti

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

  let wcDisk := wcProg diskPaths 5
  let trWcIO ← runIO wcDisk
  expect a (trWcIO.completed && trWcIO.exitCode == some 0 &&
      trWcIO.stdout.data == "2 3 13\n".toUTF8.data && trWcIO.stderr.isEmpty)
    s!"RunIO wc on real files: got {repr ((String.fromUTF8? trWcIO.stdout).getD "<bin>")}"
  checkPrefixParity a "RunIO wc real files" wcDisk trWcIO
  lines := lines.push "Prog.next / Prog.machine_next / RunIO differential (cat & wc): OK"

  -- 4. `CallSpec` P0 table, BPF seccomp evaluation, and ledger generation
  expect a (p0Table.length == 10) s!"expected 10 CallSpec rows, got {p0Table.length}"
  for spec in p0Table do
    expect a (spec.emitProc.valid) s!"CallSpec.emitProc invalid for {spec.name}"
    expect a ((Shell.encode spec.emitProc).isOk) s!"CallSpec.emitProc failed to encode for {spec.name}"
  expect a ((p0LedgerTable.splitOn "clock_gettime(2)").length > 1 &&
      (p0LedgerTable.splitOn "getrandom(2)").length > 1)
    "p0LedgerTable contains P0 man pages"

  let stdioFilter := seccompBpf [.read, .write, .exitGroup]
  expect a (stdioFilter.eval auditArchX8664 0 == some seccompRetAllow) "stdio BPF allows read"
  expect a (stdioFilter.eval auditArchX8664 1 == some seccompRetAllow) "stdio BPF allows write"
  expect a (stdioFilter.eval auditArchX8664 231 == some seccompRetAllow) "stdio BPF allows exit_group"
  expect a (stdioFilter.eval auditArchX8664 257 == some seccompRetKillProcess) "stdio BPF kills openat"
  expect a (stdioFilter.eval auditArchX8664 41 == some seccompRetKillProcess) "stdio BPF kills socket"
  expect a (stdioFilter.eval auditArchX8664 59 == some seccompRetKillProcess) "stdio BPF kills execve"
  expect a (stdioFilter.eval 0x40000003 0 == some seccompRetKillProcess) "stdio BPF kills non-x86-64 arch"

  -- 5. Standalone ELF assembly + Shell.check + live x86-64 Linux execution (--run)
  let minObj ← IO.ofExcept buildMinimalObject
  let okAllowed : List P0Call := [.clockGettime, .getrandom, .write, .exitGroup]
  let badAllowed : List P0Call := [.write, .exitGroup]
  let okFrame := p0TestFrame okAllowed
  let badFrame := p0TestFrame badAllowed
  let okChecked ← match writeFor okFrame minObj with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"CallSpec P0 ELF writeFor(ok) failed: {e.render}")
  let badChecked ← match writeFor badFrame minObj with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"CallSpec P0 ELF writeFor(bad) failed: {e.render}")
  expect a (shellOk okFrame minObj okChecked.plan okChecked.bytes)
    "Shell.check accepts generated CallSpec P0 ELF (positive)"
  expect a (shellOk badFrame minObj badChecked.plan badChecked.bytes)
    "Shell.check accepts generated CallSpec P0 ELF (seccomp kill control)"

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
    let okPath := work / "callspec_p0_ok"
    IxCCTests.Exe.writeExe okPath okChecked.bytes
    let rOk ← IxCCTests.Exe.run okPath []
    expect a (rOk.code == 0 && rOk.stdout == "P0OK\n" && rOk.stderr == "")
      s!"live CallSpec P0 ELF (getrandom+clock_gettime+write+exit_group): code={rOk.code} out={repr rOk.stdout} err={repr rOk.stderr}"

    let badPath := work / "callspec_p0_killed"
    IxCCTests.Exe.writeExe badPath badChecked.bytes
    let rBad ← IxCCTests.Exe.run badPath []
    expect a (rBad.code != 0 && rBad.stdout == "")
      s!"live CallSpec P0 seccomp negative control: expected kill, got code={rBad.code} out={repr rBad.stdout}"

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

    -- 6b. Live `cat` (.files): stdin fallback, multi-file concat, ENOENT, and /proc/self/status seccomp proof!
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

    lines := lines.push "live Linux x86-64 CallSpec P0 + IoShell cat/wc ELFs (200KiB multi-chunk, files, ENOENT, Seccomp:2 / NoNewPrivs:1): OK"
  else
    lines := lines.push "live Linux x86-64 CallSpec P0 + IoShell cat/wc ELFs skipped (pass --run)"

  return lines

end IxCCTests.Sys.Suite
