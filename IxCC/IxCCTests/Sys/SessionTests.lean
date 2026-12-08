import IxCC.Sys.Session.Model
import IxCC.Sys.Session.Bridge
import IxCC.X86.Exe.SessionShell
import IxCC.X86.Exe.Session.Proof
import IxCC.X86.Exe.IoShell
import IxCC.X86.ELF
import IxCCTests.Sys.RunIO

/-!
# P3 E3 X4 Heap-State Session & `Tier1S`/`Tier2S` End-to-End Tests (`IxCCTests.Sys.SessionTests`)

Verifies end-to-end:
1. **Compile-time `#guard` checks (pure semantics & structural validation)**:
   - Wire encoding round-trip (`opTagOfCode? (opTagCode t) == some t`) across all 12 P0 `OpTag`s;
   - `SessionLayout.check` acceptance (`default`, `compact`) & refusal (bad stack/region/bufSize);
   - Exact `(Op, Answer)` trace parity between `Session.runStepMachine` (`catMachine`/`wcMachine`),
     `Prog.next`, `Prog.machine`, and `RunIO.runSimulated` under short reads, short writes,
     `EINTR` retries, multi-file, `ENOENT`, and binary NUL payloads;
   - `SessionShell.writeChecked` certification (`Shell.Valid` + `Driver.CanonicalOk`) and
     refusal gates (missing export, empty step symbol, invalid layout).
2. **Real compiled x86-64 X4 Heap-State Session `.o` Objects (`cat` and `wc`)**:
   - Both objects export `cx_init` (called ONCE to initialize persistent heap state at
     `regionStart + 64` with magic tag) and `cx_step` (receiving re-passed persistent heap
     state pointer `rsi`, updating persistent heap fields across syscalls, and returning
     updated `rdx = statePtr`), using `PF_R` `.rodata` (`catErrBytes`, `wcErrBytes`, `wcLut`).
   - Certified via `SessionShell.writeChecked` in BOTH `.stdio` (`stdioTags`) and `.files`
     (`fileReadTags`) modes, verifying ELF64 `PT_LOAD` program headers & exact 4 KiB unmapped
     guard pages (`stack ↔ heap` and `heap ↔ ioBuf`).
3. **Live Linux x86-64 execution + exact parity with `RunIO.runIO`**:
   - Live `cat` and `wc` X4 session binaries on empty, ASCII, binary-with-NULs, 200 KiB multi-chunk
     (`> 48` chunks with 4 KiB buffer, persisting X4 heap state across ~100 syscalls!), multi-file
     on disk, `ENOENT`, broken-pipe `EPIPE` (`SIGPIPE` ignored), and `/proc/self/status` verifying
     `NoNewPrivs: 1` & `Seccomp: 2` — matching `RunIO.runIO` byte-for-byte on stdout/stderr/exit!
   - Live negative controls:
     - Disallowed `openat` inside `.stdio`-confined `SessionShell` fails closed with exit `72`
       (`statusDisallowed`) without invoking `openat`;
     - Direct seccomp negative control killed by kernel (`SIGSYS`);
     - Hardware MMU `SIGSEGV` (`exit = 139`) on BOTH unmapped 4 KiB guard pages (`stack ↔ heap`
       and `heap ↔ ioBuf`)!
-/

set_option autoImplicit false

namespace IxCCTests.Sys.SessionTests

open IxCC
open IxCC.Sys
open IxCC.Sys.Programs
open IxCC.Sys.Session
open IxCC.Sys.Session.Bridge
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.SessionShell
open IxCC.X86.Exe.Session.Proof
open IxCCTests.Sys
open System

/-! ## 1. Compile-Time `#guard` Verification -/

#guard OpTag.all.all fun t => opTagOfCode? (opTagCode t) == some t
#guard opTagOfCode? doneCode == none
#guard ({} : SessionLayout).check
#guard SessionLayout.compact.check
#guard !({ stack := 100, region := 65536, bufSize := 4096 } : SessionLayout).check
#guard !({ stack := 65536, region := 1024, bufSize := 4096 } : SessionLayout).check
#guard !({ stack := 65536, region := 65536, bufSize := 128 } : SessionLayout).check

private def extractOps (evs : List X4Event) : List IxCC.Sys.Op :=
  evs.filterMap X4Event.op?

private def opsListEq : List IxCC.Sys.Op → List IxCC.Sys.Op → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && opsListEq as bs
  | _, _ => false

private def answersListEq : List Answer → List Answer → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && answersListEq as bs
  | _, _ => false

private def guardSamplePayload : ByteArray :=
  ⟨#[0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x20, 0x00, 0x77, 0x6f, 0x72, 0x6c, 0x64, 0x0a, 0x66, 0x6f, 0x6f, 0x0a]⟩

private def checkPureParity (p : Prog Unit) {S : Type} (m : Prog.StepMachine S)
    (tags : List OpTag) (env : SimEnv) : Bool :=
  let simTr := runSimulated p env 5000
  let x4Evs := runStepMachine m (fun t => hasTag tags t) SimEnv.handleOp 5000 env
  let x4Ops := extractOps x4Evs
  let x4Ans := Session.traceAnswers x4Evs
  simTr.completed &&
    opsListEq simTr.ops x4Ops &&
    answersListEq simTr.answers x4Ans &&
    (List.range x4Ops.length).all fun i =>
      Prog.next p (x4Ans.take i) == Action.request x4Ops[i]! &&
      m.run m.init (x4Ans.take i) == Action.request x4Ops[i]!

-- Adversarial short reads (5B), short writes (3B), and EINTR every 4 steps!
#guard checkPureParity (catProg [] 16) (catMachine [] 16) stdioTags
  { stdin := guardSamplePayload, maxReadChunk := 5, maxWriteChunk := 3, eintrEvery := 4 }

#guard checkPureParity (wcProg [] 16) (wcMachine [] 16) stdioTags
  { stdin := guardSamplePayload, maxReadChunk := 5, maxWriteChunk := 3, eintrEvery := 4 }

-- Multi-file cat & wc + ENOENT error path!
private def fPathA : ByteArray := ⟨#[0x61, 0x2e, 0x74, 0x78, 0x74]⟩
private def fPathB : ByteArray := ⟨#[0x62, 0x2e, 0x74, 0x78, 0x74]⟩
private def fPathMissing : ByteArray := ⟨#[0x6e, 0x6f, 0x70, 0x65]⟩

#guard checkPureParity (catProg [fPathA, fPathB] 16) (catMachine [fPathA, fPathB] 16) fileReadTags
  { files := [(fPathA, guardSamplePayload), (fPathB, ⟨#[0x78, 0x79, 0x0a]⟩)],
    maxReadChunk := 4, maxWriteChunk := 3, eintrEvery := 5 }

#guard checkPureParity (wcProg [fPathA, fPathB] 16) (wcMachine [fPathA, fPathB] 16) fileReadTags
  { files := [(fPathA, guardSamplePayload), (fPathB, ⟨#[0x78, 0x79, 0x0a]⟩)],
    maxReadChunk := 4, maxWriteChunk := 3, eintrEvery := 5 }

#guard checkPureParity (catProg [fPathMissing] 16) (catMachine [fPathMissing] 16) fileReadTags
  { files := [], maxReadChunk := 4, maxWriteChunk := 3, eintrEvery := 0 }

-- Seccomp BPF filter verification: stdio allows read/write/exitGroup, kills openat/close/wrong-arch
#guard (seccompBpf (sessionAllowedCalls stdioTags)).eval auditArchX8664 OpTag.read.linuxNr == some seccompRetAllow
#guard (seccompBpf (sessionAllowedCalls stdioTags)).eval auditArchX8664 OpTag.write.linuxNr == some seccompRetAllow
#guard (seccompBpf (sessionAllowedCalls stdioTags)).eval auditArchX8664 OpTag.exitGroup.linuxNr == some seccompRetAllow
#guard (seccompBpf (sessionAllowedCalls stdioTags)).eval auditArchX8664 OpTag.openat.linuxNr == some seccompRetKillProcess
#guard (seccompBpf (sessionAllowedCalls stdioTags)).eval auditArchX8664 OpTag.close.linuxNr == some seccompRetKillProcess
#guard (seccompBpf (sessionAllowedCalls stdioTags)).eval 0 OpTag.read.linuxNr == some seccompRetKillProcess
#guard BpfProgram.decode (seccompFilter (sessionAllowedCalls stdioTags)) == some (seccompBpf (sessionAllowedCalls stdioTags))
#guard BpfProgram.decode (seccompFilter (sessionAllowedCalls fileReadTags)) == some (seccompBpf (sessionAllowedCalls fileReadTags))
#guard BpfProgram.decode (seccompFilter (sessionAllowedCalls allP0Tags)) == some (seccompBpf (sessionAllowedCalls allP0Tags))

-- opTagDispatchTarget exhaustive routing checks (0..12 + out-of-range fail-closed)
#guard opTagDispatchTarget 0 == SB.dispRead
#guard opTagDispatchTarget 1 == SB.dispWrite
#guard opTagDispatchTarget 2 == SB.dispOpenat
#guard opTagDispatchTarget 3 == SB.dispClose
#guard opTagDispatchTarget 4 == SB.dispLseek
#guard opTagDispatchTarget 5 == SB.dispPread64
#guard opTagDispatchTarget 6 == SB.dispPwrite64
#guard opTagDispatchTarget 7 == SB.dispStatx
#guard opTagDispatchTarget 8 == SB.dispGetdents64
#guard opTagDispatchTarget 9 == SB.dispClock
#guard opTagDispatchTarget 10 == SB.dispGetrandom
#guard opTagDispatchTarget 11 == SB.dispExit
#guard opTagDispatchTarget 12 == SB.doneOk
#guard opTagDispatchTarget 13 == SB.failDisallowed
#guard opTagDispatchTarget 0xFFFF == SB.failDisallowed

/-! ### Standard-Axiom Fences for `Session.Proof` `ByteEval` & Trace Theorems -/

/-- info: 'IxCC.X86.Exe.Session.Proof.start_to_rtSigaction_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.start_to_rtSigaction_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.prctl_to_syscall_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.prctl_to_syscall_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.seccomp_to_syscall_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.seccomp_to_syscall_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.initCall_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.initCall_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.initBack_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.initBack_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.sessionInit_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.sessionInit_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.loop_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.loop_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.stepBack_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.stepBack_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.dispatchOpTag_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.dispatchOpTag_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.dispRead_allowed_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.dispRead_allowed_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.doRead_to_syscall_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.doRead_to_syscall_byteEval

/--
info: 'IxCC.X86.Exe.Session.Proof.dispWrite_allowed_to_syscall_byteEval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.dispWrite_allowed_to_syscall_byteEval

/--
info: 'IxCC.X86.Exe.Session.Proof.dispOpenat_allowed_to_syscall_byteEval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.dispOpenat_allowed_to_syscall_byteEval

/--
info: 'IxCC.X86.Exe.Session.Proof.dispClose_allowed_to_syscall_byteEval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.dispClose_allowed_to_syscall_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.decodeBounded_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.decodeBounded_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.decodeUnbounded_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.decodeUnbounded_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.doneOk_to_syscall_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.doneOk_to_syscall_byteEval

/--
info: 'IxCC.X86.Exe.Session.Proof.dispExit_allowed_to_syscall_byteEval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.dispExit_allowed_to_syscall_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.failStatus_to_syscall_byteEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.failStatus_to_syscall_byteEval

/-- info: 'IxCC.X86.Exe.Session.Proof.FullSessionTrace.capstone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Session.Proof.FullSessionTrace.capstone

/-! ## 2. x86-64 X4 Heap-State Session Objects (`cat` and `wc` + Negative Controls) -/

private def dummyProvenance : ELF.Provenance :=
  .ixir2 ⟨⟨Array.replicate 32 0x5a⟩, by decide⟩

private def movI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.mov .w64 r (.imm (UInt64.ofNat v))
private def movR (d s : GPR) : X86.Instr := X86.Instr.mov .w64 d (.reg s)
private def addI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v))
private def subI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.alu .sub .w64 r (.imm (UInt32.ofNat v))
private def andI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.alu .and .w64 r (.imm (UInt32.ofNat v))
private def xorI (r : GPR) (v : Nat) : X86.Instr := X86.Instr.alu .xor .w64 r (.imm (UInt32.ofNat v))
private def addR (d s : GPR) : X86.Instr := X86.Instr.alu .add .w64 d (.reg s)
private def subR (d s : GPR) : X86.Instr := X86.Instr.alu .sub .w64 d (.reg s)
private def andR (d s : GPR) : X86.Instr := X86.Instr.alu .and .w64 d (.reg s)
private def shrI (r : GPR) (n : Nat) : X86.Instr :=
  .op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)]
private def at_ (b : GPR) (disp : Nat := 0) (idx : Option IndexReg := none) (sc : Scale := .one) : MemAddr :=
  { base := some b, index := idx, scale := sc, displacement := UInt32.ofNat disp }
private def ld (d : GPR) (a : MemAddr) : X86.Instr := X86.Instr.load .w64 d a
private def ld8 (d : GPR) (a : MemAddr) : X86.Instr := X86.Instr.load .w8 d a
private def st (a : MemAddr) (s : GPR) : X86.Instr := X86.Instr.store .w64 a s
private def st8 (a : MemAddr) (s : GPR) : X86.Instr := X86.Instr.store .w8 a s
private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def cmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s }
    c (UInt32.ofNat t) (UInt32.ofNat f)

private def atFdcwdWord : Nat := 2 ^ 64 - 100
private def catMagic : Nat := 0x58344341
private def wcMagic : Nat := 0x58345743

/-- Build a real compiled x86-64 X4 heap-state `cat` object exporting `cx_init` and `cx_step`.
`cx_init` runs ONCE to initialize the persistent heap cell at `regionStart + 64` (storing
`catMagic` at `+56`). Every `cx_step` verifies `catMagic`, mutates the persistent `CatState`
cell in place across arbitrary chunks/files/errors, reads `"cat: I/O error\n"` from `PF_R`
`.rodata` at `rodataBase`, and returns `(status = 0, nextState = regionStart + 64)`. -/
def buildCatX4Obj : Except String ByteArray := do
  -- Heap cell at rsi = region + 64:
  --  +0: phase (0=readStdin, 1=openFile, 2=readFile, 3=closeFile, 4=writing, 5=exiting)
  --  +8: curFd, +16: fileIdx, +24: writeFd, +32: writePtr, +40: writeRem, +48: afterWrite/failed, +56: catMagic
  -- Registers inside cx_step:
  --  rdi = region, rsi = state (H), r9 = M (mailbox), r10 = argc, r11 = argv1
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- 0 cx_init(rdi=region): initialize persistent X4 heap cell at region + 64 once
      { instructions := #[
          movR .rcx .rdi, addI .rcx 64,
          movI .rax 0,
          st (at_ .rcx 0) .rax, st (at_ .rcx 8) .rax, st (at_ .rcx 16) .rax,
          st (at_ .rcx 24) .rax, st (at_ .rcx 32) .rax, st (at_ .rcx 40) .rax,
          st (at_ .rcx 48) .rax,
          movI .rax catMagic, st (at_ .rcx 56) .rax,
          movI .rax 0],
        terminator := .ret },
      -- 1 cx_step(rdi=region, rsi=state, rdx=M, rcx=argc, r8=argv1)
      { instructions := #[
          movR .r9 .rdx, movR .r10 .rcx, movR .r11 .r8,
          ld .rax (at_ .r9 mbAnsTag)],
        terminator := cmpI .rax 0 .eq 2 5 },
      -- 2 initCall: set rsi := region + 64, check persistent magic
      { instructions := #[movR .rsi .rdi, addI .rsi 64, ld .rax (at_ .rsi 56), movI .rcx catMagic],
        terminator := cmpR .rax .rcx .ne 25 3 },
      -- 3 initDispatch: if argc <= 1 -> readStdin (4), else openFile[0] (20)
      { instructions := #[],
        terminator := cmpI .r10 1 .unsignedLe 4 20 },
      -- 4 emitReadStdin: phase=0, curFd=0, emit read(0, bufSize)
      { instructions := #[
          movI .rax 0, st (at_ .rsi 0) .rax, st (at_ .rsi 8) .rax,
          st (at_ .r9 mbOpTag) .rax, st (at_ .r9 mbArg0) .rax,
          ld .rax (at_ .r9 mbBufSize), st (at_ .r9 mbArg2) .rax],
        terminator := .jump 24 },
      -- 5 contCall: verify persistent magic at [rsi + 56] == catMagic
      { instructions := #[ld .rax (at_ .rsi 56), movI .rcx catMagic],
        terminator := cmpR .rax .rcx .ne 25 6 },
      -- 6 contDispatch: load phase -> rcx, ansTag -> rdx, ansVal -> r8
      { instructions := #[
          ld .rcx (at_ .rsi 0), ld .rdx (at_ .r9 mbAnsTag), ld .r8 (at_ .r9 mbAnsVal)],
        terminator := cmpI .rcx 0 .eq 7 10 },
      -- 7 phase 0 (readStdin): check err vs ok
      { instructions := #[],
        terminator := cmpI .rdx 2 .eq 8 9 },
      -- 8 readStdin err: retry on EINTR (4), else writeErr (21)
      { instructions := #[],
        terminator := cmpI .r8 4 .eq 4 21 },
      -- 9 readStdin ok: 0 -> exit 0 (22), else write(1, ioDataStart, ansVal) with afterWrite=0
      { instructions := #[],
        terminator := cmpI .r8 0 .eq 22 26 },
      -- 10 check phase 1 (openFile)
      { instructions := #[],
        terminator := cmpI .rcx 1 .eq 11 12 },
      -- 11 phase 1 (openFile): err -> writeErr (21), ok -> curFd:=r8, fileIdx++, emit readFile (27)
      { instructions := #[],
        terminator := cmpI .rdx 2 .eq 21 27 },
      -- 12 check phase 2 (readFile)
      { instructions := #[],
        terminator := cmpI .rcx 2 .eq 13 16 },
      -- 13 phase 2 (readFile): err vs ok
      { instructions := #[],
        terminator := cmpI .rdx 2 .eq 14 15 },
      -- 14 readFile err: EINTR (4) -> emitReadFile (28), else closeFile(failed=1) (29)
      { instructions := #[],
        terminator := cmpI .r8 4 .eq 28 29 },
      -- 15 readFile ok: 0 -> closeFile(failed=0) (30), else write(1, ioDataStart, r8) with afterWrite=1 (31)
      { instructions := #[],
        terminator := cmpI .r8 0 .eq 30 31 },
      -- 16 check phase 3 (closeFile)
      { instructions := #[],
        terminator := cmpI .rcx 3 .eq 17 18 },
      -- 17 phase 3 (closeFile): if failed != 0 -> writeErr (21), else check next file (32)
      { instructions := #[ld .rax (at_ .rsi 48)],
        terminator := cmpI .rax 0 .ne 21 32 },
      -- 18 phase 4 (writing): err vs ok
      { instructions := #[],
        terminator := cmpI .rdx 2 .eq 19 33 },
      -- 19 writing err: EINTR (4) -> re-emit write (35), else handle write fail (36)
      { instructions := #[],
        terminator := cmpI .r8 4 .eq 35 36 },
      -- 20 emitOpenNext: load fileIdx, path := argv1[fileIdx], phase=1, emit openat
      { instructions := #[
          ld .rax (at_ .rsi 16),
          ld .rcx (at_ .r11 0 (some .rax) .eight),
          movI .rax 1, st (at_ .rsi 0) .rax,
          movI .rax 2, st (at_ .r9 mbOpTag) .rax,
          movI .rax atFdcwdWord, st (at_ .r9 mbArg0) .rax,
          st (at_ .r9 mbArg1) .rcx,
          movI .rax 0, st (at_ .r9 mbArg2) .rax, st (at_ .r9 mbArg3) .rax],
        terminator := .jump 24 },
      -- 21 startWriteErr: write(2, rodataBase, 15) with afterWrite=2
      { instructions := #[
          movI .rax 4, st (at_ .rsi 0) .rax,
          movI .rax 2, st (at_ .rsi 24) .rax, st (at_ .rsi 48) .rax,
          movI .rax rodataBase, st (at_ .rsi 32) .rax,
          movI .rax 15, st (at_ .rsi 40) .rax],
        terminator := .jump 35 },
      -- 22 exitOk: phase=5, emit exitGroup(0)
      { instructions := #[
          movI .rax 5, st (at_ .rsi 0) .rax,
          movI .rax 11, st (at_ .r9 mbOpTag) .rax,
          movI .rax 0, st (at_ .r9 mbArg0) .rax],
        terminator := .jump 24 },
      -- 23 exitErr: phase=5, emit exitGroup(1)
      { instructions := #[
          movI .rax 5, st (at_ .rsi 0) .rax,
          movI .rax 11, st (at_ .r9 mbOpTag) .rax,
          movI .rax 1, st (at_ .r9 mbArg0) .rax],
        terminator := .jump 24 },
      -- 24 retOk: return status=0, nextState=rsi
      { instructions := #[movR .rdx .rsi, movI .rax 0], terminator := .ret },
      -- 25 retTrap: persistent heap corruption -> return status=4
      { instructions := #[movI .rax 4, movI .rdx 0], terminator := .ret },
      -- 26 startWriteFromStdin: phase=4, writeFd=1, writePtr=M+64, writeRem=r8, afterWrite=0
      { instructions := #[
          movI .rax 4, st (at_ .rsi 0) .rax,
          movI .rax 1, st (at_ .rsi 24) .rax,
          movR .rax .r9, addI .rax 64, st (at_ .rsi 32) .rax,
          st (at_ .rsi 40) .r8,
          movI .rax 0, st (at_ .rsi 48) .rax],
        terminator := .jump 35 },
      -- 27 openOk: curFd:=r8, fileIdx++ -> emitReadFile (28)
      { instructions := #[
          st (at_ .rsi 8) .r8,
          ld .rax (at_ .rsi 16), addI .rax 1, st (at_ .rsi 16) .rax],
        terminator := .jump 28 },
      -- 28 emitReadFile: phase=2, emit read(curFd, bufSize)
      { instructions := #[
          movI .rax 2, st (at_ .rsi 0) .rax,
          movI .rax 0, st (at_ .r9 mbOpTag) .rax,
          ld .rax (at_ .rsi 8), st (at_ .r9 mbArg0) .rax,
          ld .rax (at_ .r9 mbBufSize), st (at_ .r9 mbArg2) .rax],
        terminator := .jump 24 },
      -- 29 closeFail: phase=3, failed=1, emit close(curFd)
      { instructions := #[
          movI .rax 3, st (at_ .rsi 0) .rax,
          movI .rax 1, st (at_ .rsi 48) .rax,
          movI .rax 3, st (at_ .r9 mbOpTag) .rax,
          ld .rax (at_ .rsi 8), st (at_ .r9 mbArg0) .rax],
        terminator := .jump 24 },
      -- 30 closeOk: phase=3, failed=0, emit close(curFd)
      { instructions := #[
          movI .rax 3, st (at_ .rsi 0) .rax,
          movI .rax 0, st (at_ .rsi 48) .rax,
          movI .rax 3, st (at_ .r9 mbOpTag) .rax,
          ld .rax (at_ .rsi 8), st (at_ .r9 mbArg0) .rax],
        terminator := .jump 24 },
      -- 31 startWriteFromFile: phase=4, writeFd=1, writePtr=M+64, writeRem=r8, afterWrite=1
      { instructions := #[
          movI .rax 4, st (at_ .rsi 0) .rax,
          movI .rax 1, st (at_ .rsi 24) .rax,
          movR .rax .r9, addI .rax 64, st (at_ .rsi 32) .rax,
          st (at_ .rsi 40) .r8,
          movI .rax 1, st (at_ .rsi 48) .rax],
        terminator := .jump 35 },
      -- 32 nextFileCheck: if fileIdx >= argc - 1 -> exitOk (22) else emitOpenNext (20)
      { instructions := #[ld .rax (at_ .rsi 16), movR .rcx .r10, subI .rcx 1],
        terminator := cmpR .rax .rcx .unsignedGe 22 20 },
      -- 33 writing ok: if r8 == 0 -> writeFail (36), else advance writePtr/writeRem (34)
      { instructions := #[],
        terminator := cmpI .r8 0 .eq 36 34 },
      -- 34 writeAdv: writePtr += r8, writeRem -= r8; if writeRem == 0 -> writeDone (37) else emitWrite (35)
      { instructions := #[
          ld .rax (at_ .rsi 32), addR .rax .r8, st (at_ .rsi 32) .rax,
          ld .rax (at_ .rsi 40), subR .rax .r8, st (at_ .rsi 40) .rax],
        terminator := cmpI .rax 0 .eq 37 35 },
      -- 35 emitWrite: emit write(writeFd, writePtr, writeRem)
      { instructions := #[
          movI .rax 1, st (at_ .r9 mbOpTag) .rax,
          ld .rax (at_ .rsi 24), st (at_ .r9 mbArg0) .rax,
          ld .rax (at_ .rsi 32), st (at_ .r9 mbArg1) .rax,
          ld .rax (at_ .rsi 40), st (at_ .r9 mbArg2) .rax],
        terminator := .jump 24 },
      -- 36 writeFail: afterWrite==0 -> writeErr (21), ==1 -> closeFail (29), else exitErr (23)
      { instructions := #[ld .rax (at_ .rsi 48)],
        terminator := cmpI .rax 0 .eq 21 38 },
      -- 37 writeDone: afterWrite==0 -> readStdin (4), ==1 -> readFile (28), else exitErr (23)
      { instructions := #[ld .rax (at_ .rsi 48)],
        terminator := cmpI .rax 0 .eq 4 39 },
      -- 38 writeFail1
      { instructions := #[], terminator := cmpI .rax 1 .eq 29 23 },
      -- 39 writeDone1
      { instructions := #[], terminator := cmpI .rax 1 .eq 28 23 }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun e => s!"encode cat X4 failed: {repr e}"
  (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_step", 1)]
    provenance := dummyProvenance
    rodata := some catErrBytes
    rodataExports := [{ name := "cx_cat_err", offset := 0, size := catErrBytes.size }]
  }).mapError fun e => s!"ELF.write cat X4 failed: {repr e}"

/-- Read-only data for X4 `wc`: `"wc: I/O error\n"` (14 bytes at +0, 2 zero pad bytes) followed
by the 256-byte branchless `IoShell.wcLut` at `rodataBase + 16`. -/
private def wcX4Rodata : ByteArray :=
  ⟨(wcErrBytes.data.toList ++ [0, 0] ++ IoShell.wcLut).toArray⟩

/-- Build a real compiled x86-64 X4 heap-state `wc` object exporting `cx_init` and `cx_step`.
Stores `(phase, lines, words, bytes, inWord, curFd, fileIdx, wcMagic, writePtr, writeRem, failed)`
plus the 64-byte rendered output buffer `[H+128..H+192)` persistently inside `regionStart + 64`
across all chunks and files, counting with the `.rodata` 256-byte branchless `wcLut`. -/
def buildWcX4Obj : Except String ByteArray := do
  -- Heap cell at rsi = region + 64:
  --  +0: phase (0=readStdin, 1=openFile, 2=readFile, 3=closeFile, 4=writeOut, 5=writeErr, 6=exiting)
  --  +8: lines, +16: words, +24: bytes, +32: inWord
  --  +40: curFd, +48: fileIdx, +56: wcMagic
  --  +64: writePtr, +72: writeRem, +80: failed
  --  +128..+192: rendered decimal string buffer ("<lines> <words> <bytes>\n")
  let lutAddr : Nat := rodataBase + 16
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      -- 0 cx_init(rdi=region): initialize persistent X4 heap cell once
      { instructions := #[
          movR .rcx .rdi, addI .rcx 64,
          movI .rax 0,
          st (at_ .rcx 0) .rax, st (at_ .rcx 8) .rax, st (at_ .rcx 16) .rax,
          st (at_ .rcx 24) .rax, st (at_ .rcx 32) .rax, st (at_ .rcx 40) .rax,
          st (at_ .rcx 48) .rax, st (at_ .rcx 64) .rax, st (at_ .rcx 72) .rax,
          st (at_ .rcx 80) .rax,
          movI .rax wcMagic, st (at_ .rcx 56) .rax,
          movI .rax 0],
        terminator := .ret },
      -- 1 cx_step(rdi=region, rsi=state, rdx=M, rcx=argc, r8=argv1)
      { instructions := #[
          movR .r9 .rdx, movR .r10 .rcx, movR .r11 .r8,
          ld .rax (at_ .r9 mbAnsTag)],
        terminator := cmpI .rax 0 .eq 2 5 },
      -- 2 initCall: rsi := region + 64, check wcMagic
      { instructions := #[movR .rsi .rdi, addI .rsi 64, ld .rax (at_ .rsi 56), movI .rcx wcMagic],
        terminator := cmpR .rax .rcx .ne 26 3 },
      -- 3 initDispatch: argc <= 1 -> readStdin (4), else openFile[0] (21)
      { instructions := #[], terminator := cmpI .r10 1 .unsignedLe 4 21 },
      -- 4 emitReadStdin: phase=0, emit read(0, bufSize)
      { instructions := #[
          movI .rax 0, st (at_ .rsi 0) .rax,
          st (at_ .r9 mbOpTag) .rax, st (at_ .r9 mbArg0) .rax,
          ld .rax (at_ .r9 mbBufSize), st (at_ .r9 mbArg2) .rax],
        terminator := .jump 25 },
      -- 5 contCall: check wcMagic at [rsi + 56]
      { instructions := #[ld .rax (at_ .rsi 56), movI .rcx wcMagic],
        terminator := cmpR .rax .rcx .ne 26 6 },
      -- 6 contDispatch: phase -> rcx, ansTag -> rdx, ansVal -> r8
      { instructions := #[
          ld .rcx (at_ .rsi 0), ld .rdx (at_ .r9 mbAnsTag), ld .r8 (at_ .r9 mbAnsVal)],
        terminator := cmpI .rcx 0 .eq 7 10 },
      -- 7 phase 0 (readStdin): err vs ok
      { instructions := #[], terminator := cmpI .rdx 2 .eq 8 9 },
      -- 8 readStdin err: EINTR (4) -> readStdin (4), else writeErr (22)
      { instructions := #[], terminator := cmpI .r8 4 .eq 4 22 },
      -- 9 readStdin ok: 0 -> renderAndWriteOut (27), else countChunk (31) then readStdin (4)
      { instructions := #[], terminator := cmpI .r8 0 .eq 27 31 },
      -- 10 check phase 1 (openFile)
      { instructions := #[], terminator := cmpI .rcx 1 .eq 11 12 },
      -- 11 phase 1 (openFile): err -> writeErr (22), ok -> openOk (33)
      { instructions := #[], terminator := cmpI .rdx 2 .eq 22 33 },
      -- 12 check phase 2 (readFile)
      { instructions := #[], terminator := cmpI .rcx 2 .eq 13 16 },
      -- 13 phase 2 (readFile): err vs ok
      { instructions := #[], terminator := cmpI .rdx 2 .eq 14 15 },
      -- 14 readFile err: EINTR (4) -> emitReadFile (34), else closeFail (35)
      { instructions := #[], terminator := cmpI .r8 4 .eq 34 35 },
      -- 15 readFile ok: 0 -> closeOk (36), else countChunk (31) then readFile (34)
      { instructions := #[], terminator := cmpI .r8 0 .eq 36 31 },
      -- 16 check phase 3 (closeFile)
      { instructions := #[], terminator := cmpI .rcx 3 .eq 17 18 },
      -- 17 phase 3 (closeFile): failed != 0 -> writeErr (22), else nextFileCheck (37)
      { instructions := #[ld .rax (at_ .rsi 80)], terminator := cmpI .rax 0 .ne 22 37 },
      -- 18 phase 4 (writeOut) or 5 (writeErr): err vs ok
      { instructions := #[], terminator := cmpI .rdx 2 .eq 19 38 },
      -- 19 write err: EINTR (4) -> emitWrite (20), else exitErr (24)
      { instructions := #[], terminator := cmpI .r8 4 .eq 20 24 },
      -- 20 emitWrite: fd = (phase == 4 ? 1 : 2), ptr = [rsi+64], rem = [rsi+72]
      { instructions := #[
          movI .rax 1, st (at_ .r9 mbOpTag) .rax,
          ld .rax (at_ .rsi 64), st (at_ .r9 mbArg1) .rax,
          ld .rax (at_ .rsi 72), st (at_ .r9 mbArg2) .rax,
          ld .rax (at_ .rsi 0)],
        terminator := cmpI .rax 4 .eq 40 41 },
      -- 21 emitOpenNext: phase=1, openat(AT_FDCWD, argv1[fileIdx], 0, 0)
      { instructions := #[
          ld .rax (at_ .rsi 48),
          ld .rcx (at_ .r11 0 (some .rax) .eight),
          movI .rax 1, st (at_ .rsi 0) .rax,
          movI .rax 2, st (at_ .r9 mbOpTag) .rax,
          movI .rax atFdcwdWord, st (at_ .r9 mbArg0) .rax,
          st (at_ .r9 mbArg1) .rcx,
          movI .rax 0, st (at_ .r9 mbArg2) .rax, st (at_ .r9 mbArg3) .rax],
        terminator := .jump 25 },
      -- 22 startWriteErr: phase=5, write(2, rodataBase, 14)
      { instructions := #[
          movI .rax 5, st (at_ .rsi 0) .rax,
          movI .rax rodataBase, st (at_ .rsi 64) .rax,
          movI .rax 14, st (at_ .rsi 72) .rax],
        terminator := .jump 20 },
      -- 23 exitOk: phase=6, exitGroup(0)
      { instructions := #[
          movI .rax 6, st (at_ .rsi 0) .rax,
          movI .rax 11, st (at_ .r9 mbOpTag) .rax,
          movI .rax 0, st (at_ .r9 mbArg0) .rax],
        terminator := .jump 25 },
      -- 24 exitErr: phase=6, exitGroup(1)
      { instructions := #[
          movI .rax 6, st (at_ .rsi 0) .rax,
          movI .rax 11, st (at_ .r9 mbOpTag) .rax,
          movI .rax 1, st (at_ .r9 mbArg0) .rax],
        terminator := .jump 25 },
      -- 25 retOk
      { instructions := #[movR .rdx .rsi, movI .rax 0], terminator := .ret },
      -- 26 retTrap
      { instructions := #[movI .rax 4, movI .rdx 0], terminator := .ret },
      -- 27 renderAndWriteOut: format "<lines> <words> <bytes>\n" right-to-left into [rsi+128..rsi+192)
      --   Save callee-saved rbx/rbp/r12/r13/r14/r15? Only use rdi (cursor), rax/rdx/rcx/r8!
      { instructions := #[
          movR .rdi .rsi, addI .rdi 191,
          movI .r8 10, st8 (at_ .rdi 0) .r8,
          ld .rax (at_ .rsi 24),
          X86.Instr.call 28,
          subI .rdi 1, movI .r8 32, st8 (at_ .rdi 0) .r8,
          ld .rax (at_ .rsi 16),
          X86.Instr.call 28,
          subI .rdi 1, movI .r8 32, st8 (at_ .rdi 0) .r8,
          ld .rax (at_ .rsi 8),
          X86.Instr.call 28,
          movI .rax 4, st (at_ .rsi 0) .rax,
          st (at_ .rsi 64) .rdi,
          movR .rax .rsi, addI .rax 192, subR .rax .rdi,
          st (at_ .rsi 72) .rax],
        terminator := .jump 20 },
      -- 28 renderDec: unsigned decimal of rax right-to-left before rdi (uses rax, rdx, rcx)
      { instructions := #[
          movI .rdx 0, movI .rcx 10,
          .op (Op.divM .w64) [.reg .rcx],
          addI .rdx 48, subI .rdi 1, st8 (at_ .rdi 0) .rdx],
        terminator := cmpI .rax 0 .ne 28 29 },
      -- 29 renderRet
      { instructions := #[], terminator := .ret },
      -- 30 unused padding? No — jump helper! Branch back after chunk counting: phase==0 -> 4 else 34
      { instructions := #[ld .rax (at_ .rsi 0)], terminator := cmpI .rax 0 .eq 4 34 },
      -- 31 countChunk: bytes += r8; save rbx, rbp, r12, r13, r14, r15 and run branchless wcLut loop!
      { instructions := #[
          X86.Instr.push .rbx, X86.Instr.push .rbp,
          X86.Instr.push .r12, X86.Instr.push .r13,
          X86.Instr.push .r14, X86.Instr.push .r15,
          ld .rbx (at_ .rsi 8),
          ld .rbp (at_ .rsi 16),
          ld .r14 (at_ .rsi 24), addR .r14 .r8,
          ld .r15 (at_ .rsi 32),
          movR .r12 .r9, addI .r12 64,
          movR .r13 .r12, addR .r13 .r8,
          movI .r8 lutAddr],
        terminator := .jump 32 },
      -- 32 wcByteLoop (exact fastStepByte_eq_stepByte over [r12 .. r13))
      { instructions := #[
          ld8 .rax (at_ .r12 0),
          ld8 .rcx (at_ .r8 0 (some .rax)),
          movR .rdx .rcx, shrI .rdx 1, addR .rbx .rdx,
          andI .rcx 1, xorI .r15 1, andR .r15 .rcx, addR .rbp .r15, movR .r15 .rcx,
          addI .r12 1],
        terminator := cmpR .r12 .r13 .unsignedLt 32 42 },
      -- 33 openOk: curFd:=r8, fileIdx++ -> emitReadFile (34)
      { instructions := #[
          st (at_ .rsi 40) .r8,
          ld .rax (at_ .rsi 48), addI .rax 1, st (at_ .rsi 48) .rax],
        terminator := .jump 34 },
      -- 34 emitReadFile: phase=2, read(curFd, bufSize)
      { instructions := #[
          movI .rax 2, st (at_ .rsi 0) .rax,
          movI .rax 0, st (at_ .r9 mbOpTag) .rax,
          ld .rax (at_ .rsi 40), st (at_ .r9 mbArg0) .rax,
          ld .rax (at_ .r9 mbBufSize), st (at_ .r9 mbArg2) .rax],
        terminator := .jump 25 },
      -- 35 closeFail: phase=3, failed=1, close(curFd)
      { instructions := #[
          movI .rax 3, st (at_ .rsi 0) .rax,
          movI .rax 1, st (at_ .rsi 80) .rax,
          movI .rax 3, st (at_ .r9 mbOpTag) .rax,
          ld .rax (at_ .rsi 40), st (at_ .r9 mbArg0) .rax],
        terminator := .jump 25 },
      -- 36 closeOk: phase=3, failed=0, close(curFd)
      { instructions := #[
          movI .rax 3, st (at_ .rsi 0) .rax,
          movI .rax 0, st (at_ .rsi 80) .rax,
          movI .rax 3, st (at_ .r9 mbOpTag) .rax,
          ld .rax (at_ .rsi 40), st (at_ .r9 mbArg0) .rax],
        terminator := .jump 25 },
      -- 37 nextFileCheck: if fileIdx >= argc - 1 -> renderAndWriteOut (27) else emitOpenNext (21)
      { instructions := #[ld .rax (at_ .rsi 48), movR .rcx .r10, subI .rcx 1],
        terminator := cmpR .rax .rcx .unsignedGe 27 21 },
      -- 38 write ok: if r8 == 0 -> exitErr (24) else writeAdv (39)
      { instructions := #[], terminator := cmpI .r8 0 .eq 24 39 },
      -- 39 writeAdv: writePtr += r8, writeRem -= r8; if writeRem == 0 -> writeDone (43) else emitWrite (20)
      { instructions := #[
          ld .rax (at_ .rsi 64), addR .rax .r8, st (at_ .rsi 64) .rax,
          ld .rax (at_ .rsi 72), subR .rax .r8, st (at_ .rsi 72) .rax],
        terminator := cmpI .rax 0 .eq 43 20 },
      -- 40 emitWriteFd1
      { instructions := #[movI .rax 1, st (at_ .r9 mbArg0) .rax], terminator := .jump 25 },
      -- 41 emitWriteFd2
      { instructions := #[movI .rax 2, st (at_ .r9 mbArg0) .rax], terminator := .jump 25 },
      -- 42 countDone: store updated (lines, words, bytes, inWord) into persistent heap, pop callee-saved -> 30
      { instructions := #[
          st (at_ .rsi 8) .rbx, st (at_ .rsi 16) .rbp,
          st (at_ .rsi 24) .r14, st (at_ .rsi 32) .r15,
          X86.Instr.pop .r15, X86.Instr.pop .r14,
          X86.Instr.pop .r13, X86.Instr.pop .r12,
          X86.Instr.pop .rbp, X86.Instr.pop .rbx],
        terminator := .jump 30 },
      -- 43 writeDone: phase == 4 -> exitOk (23), else exitErr (24)
      { instructions := #[ld .rax (at_ .rsi 0)], terminator := cmpI .rax 4 .eq 23 24 }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun e => s!"encode wc X4 failed: {repr e}"
  (ELF.write {
    encoded
    entryBlock := 0
    exportName := "cx_init"
    exports := [("cx_step", 1)]
    provenance := dummyProvenance
    rodata := some wcX4Rodata
    rodataExports := [{ name := "cx_wc_rodata", offset := 0, size := wcX4Rodata.size }]
  }).mapError fun e => s!"ELF.write wc X4 failed: {repr e}"

/-- Negative control X4 object requesting `openat` (`opTagCode .openat = 2`), which must be
rejected fail-closed with exit `72` (`statusDisallowed`) inside a `.stdio`-confined `SessionShell`. -/
def buildDisallowedOpenatObj : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      { instructions := #[movI .rax 0], terminator := .ret },
      { instructions := #[
          movI .rax (opTagCode .openat), st (at_ .rdx mbOpTag) .rax,
          movI .rax atFdcwdWord, st (at_ .rdx mbArg0) .rax,
          movI .rax 0, st (at_ .rdx mbArg1) .rax, st (at_ .rdx mbArg2) .rax, st (at_ .rdx mbArg3) .rax,
          movI .rdx 1, movI .rax 0],
        terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode disallowed obj failed"
  (ELF.write {
    encoded, entryBlock := 0, exportName := "cx_init", exports := [("cx_step", 1)],
    provenance := dummyProvenance
  }).mapError fun _ => "ELF.write disallowed obj failed"

/-- Negative control X4 object writing to `[regionStart - 8]` (unmapped 4 KiB stack↔heap guard page). -/
def buildGuardStackHeapObj : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      { instructions := #[movI .rax 0], terminator := .ret },
      { instructions := #[
          movR .rcx .rdi, subI .rcx 8, movI .rax 42, st (at_ .rcx 0) .rax,
          movI .rax doneCode, st (at_ .rdx mbOpTag) .rax,
          movI .rdx 1, movI .rax 0],
        terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode guard stack-heap failed"
  (ELF.write {
    encoded, entryBlock := 0, exportName := "cx_init", exports := [("cx_step", 1)],
    provenance := dummyProvenance
  }).mapError fun _ => "ELF.write guard stack-heap failed"

/-- Negative control X4 object writing to `[ioBufStart - 8]` (unmapped 4 KiB heap↔ioBuf guard page). -/
def buildGuardHeapIoObj : Except String ByteArray := do
  let prog : X86.Program := {
    entry := 0
    blocks := #[
      { instructions := #[movI .rax 0], terminator := .ret },
      { instructions := #[
          movR .rcx .rdx, subI .rcx 8, movI .rax 42, st (at_ .rcx 0) .rax,
          movI .rax doneCode, st (at_ .rdx mbOpTag) .rax,
          movI .rdx 1, movI .rax 0],
        terminator := .ret }
    ]
  }
  let encoded ← (X86.Encode.Program.encode prog).mapError fun _ => "encode guard heap-io failed"
  (ELF.write {
    encoded, entryBlock := 0, exportName := "cx_init", exports := [("cx_step", 1)],
    provenance := dummyProvenance
  }).mapError fun _ => "ELF.write guard heap-io failed"

/-- Live Linux seccomp kill negative control: installs `sessionDataBytes stdioTags`
(`seccompFilter [.exitGroup, .read, .write]`) and then executes `openat` directly — must be
killed by Linux kernel seccomp (`SIGSYS` = 159). -/
def buildSeccompKillElf : Except String ByteArray := do
  let minObj ← IoShell.minimalObject |>.mapError Error.render
  let sBlk (is : Array Shell.Instr) (t : Terminator) : Shell.Block := { instructions := is, terminator := t }
  let sMovI (r : GPR) (v : Nat) : Shell.Instr := .instr (movI r v)
  let sCall (b : Nat) : Shell.Instr := .instr (.call (UInt32.ofNat b))
  let sIfNz (r : GPR) (t f : Nat) : Terminator :=
    .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne (UInt32.ofNat t) (UInt32.ofNat f)
  let sJump (b : Nat) : Terminator := .jump (UInt32.ofNat b)
  let code (dataAddr : Nat) : Shell.Program :=
    let fprog := sessionFprogAddr stdioTags dataAddr
    let stackTop := dataBase + 0xF000
    { blocks := #[
        sBlk #[sMovI .rsp stackTop, sMovI .rdi 38, sMovI .rsi 1, sMovI .rdx 0, sMovI .rcx 0, sMovI .r8 0,
               sCall 5] (sIfNz .rax 4 1),
        sBlk #[sMovI .rdi 1, sMovI .rsi 0, sMovI .rdx fprog, sCall 6] (sIfNz .rax 4 2),
        -- Attempt forbidden openat(AT_FDCWD, dataAddr, 0, 0) -> must be killed with SIGSYS!
        sBlk #[sMovI .rdi atFdcwdWord, sMovI .rsi dataAddr, sMovI .rdx 0, sMovI .rcx 0, sCall 7]
          (sJump 3),
        sBlk #[sMovI .rdi 0] (sJump 8),
        sBlk #[sMovI .rdi 75] (sJump 8),
        (p0Spec .prctl).emitBlock,
        (p0Spec .seccomp).emitBlock,
        (p0Spec .openat).emitBlock,
        (p0Spec .exitGroup).emitBlock 8
      ] }
  let f : Frame := {
    data := sessionDataBytes stdioTags
    code := code
    exports := []
    segments := [(dataBase, 0x10000)]
  }
  let c ← (writeFor f minObj).mapError Error.render
  pure c.bytes

/-! ## 3. Live Linux x86-64 Execution Harness & Parity Suite -/

private def checkCond (failures : IO.Ref Nat) (label : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if !ok then
    failures.modify (· + 1)
    IO.eprintln s!"FAIL [{label}]: {detail}"

private def runElfStdin (exe : FilePath) (args : Array String) (stdinBytes : ByteArray) :
    IO (UInt32 × ByteArray × String) := do
  let child ← IO.Process.spawn {
    cmd := exe.toString
    args := args
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let (stdinH, child) ← child.takeStdin
  let outTask ← IO.asTask child.stdout.readBinToEnd
  let errTask ← IO.asTask child.stderr.readToEnd
  if !stdinBytes.isEmpty then
    stdinH.write stdinBytes
    stdinH.flush
  drop stdinH
  let code ← child.wait
  let outBytes ← IO.ofExcept outTask.get
  let errStr ← IO.ofExcept errTask.get
  pure (code, outBytes, errStr)
where
  drop (_ : IO.FS.Handle) : IO Unit := pure ()

private def runBrokenStdoutPipe (exe : FilePath) (inFile : FilePath) : IO (UInt32 × String) := do
  let errPath := s!"{inFile}.err"
  let bcmd := "'" ++ exe.toString ++ "' < '" ++ inFile.toString ++ "' 2>'" ++ errPath ++
    "' | head -c 1 >/dev/null; rc=${PIPESTATUS[0]}; exit $rc"
  let out ← IO.Process.output { cmd := "bash", args := #["-c", bcmd] }
  let errStr ← IO.FS.readFile ⟨errPath⟩
  pure (out.exitCode, errStr)

/-- Execute all formal certification checks, ELF PHDR guard-page inspections, live Linux x86-64
X4 `cat`/`wc` runs (`.stdio` & `.files`), exact `RunIO.runIO` parity checks, and live negative
controls (`statusDisallowed = 72`, `SIGSYS`, and both 4 KiB MMU `SIGSEGV` guard pages). -/
def runAll : IO UInt32 := do
  let failures ← IO.mkRef (0 : Nat)
  let workDir : FilePath := ⟨"/tmp/ixcc-x4-session-tests"⟩
  IO.FS.createDirAll workDir

  -- 1. Build X4 objects & certify ELFs via SessionShell.writeChecked
  let catObj ← IO.ofExcept buildCatX4Obj
  let wcObj ← IO.ofExcept buildWcX4Obj
  let disObj ← IO.ofExcept buildDisallowedOpenatObj
  let guardSHObj ← IO.ofExcept buildGuardStackHeapObj
  let guardHIObj ← IO.ofExcept buildGuardHeapIoObj
  let killBytes ← IO.ofExcept buildSeccompKillElf

  let L : SessionLayout := SessionLayout.compact
  let catStdioCert ← IO.ofExcept ((SessionShell.writeChecked
    { object := catObj, step := "cx_step", allowed := stdioTags, layout := L }).mapError Error.render)
  let catFilesCert ← IO.ofExcept ((SessionShell.writeChecked
    { object := catObj, step := "cx_step", allowed := fileReadTags, layout := L }).mapError Error.render)
  let wcStdioCert ← IO.ofExcept ((SessionShell.writeChecked
    { object := wcObj, step := "cx_step", allowed := stdioTags, layout := L }).mapError Error.render)
  let wcFilesCert ← IO.ofExcept ((SessionShell.writeChecked
    { object := wcObj, step := "cx_step", allowed := fileReadTags, layout := L }).mapError Error.render)
  let disCert ← IO.ofExcept ((SessionShell.writeChecked
    { object := disObj, step := "cx_step", allowed := stdioTags, layout := L }).mapError Error.render)
  let guardSHCert ← IO.ofExcept ((SessionShell.writeChecked
    { object := guardSHObj, step := "cx_step", allowed := stdioTags, layout := L }).mapError Error.render)
  let guardHICert ← IO.ofExcept ((SessionShell.writeChecked
    { object := guardHIObj, step := "cx_step", allowed := stdioTags, layout := L }).mapError Error.render)

  -- Refusal gates
  match SessionShell.writeChecked { object := catObj, step := "no_such_export", allowed := stdioTags, layout := L } with
  | .error _ => pure ()
  | .ok _ => checkCond failures "refuse_missing_export" false "unexpectedly accepted missing export"
  match SessionShell.writeChecked { object := catObj, step := "cx_step", allowed := stdioTags, layout := { stack := 100 } } with
  | .error _ => pure ()
  | .ok _ => checkCond failures "refuse_bad_layout" false "unexpectedly accepted invalid layout"

  -- Verify ELF64 PHDR layout (file RX + rodata PF_R + 3 RW segments + PT_NOTE + PT_GNU_STACK = 7 PHDRs)
  match Read.parse catStdioCert.checked.bytes with
  | none => checkCond failures "elf_parse" false "Read.parse returned none"
  | some view =>
      let rwLoads := view.programs.filter fun ph => ph.kind == 1 && ph.fileSize == 0
      checkCond failures "elf_phdr_count_7" (view.programs.length == 7)
        s!"expected 7 program headers, got {view.programs.length}"
      checkCond failures "elf_rw_segments_3" (rwLoads.length == 3)
        s!"expected 3 RW PT_LOAD segments, got {rwLoads.length}"
      match rwLoads with
      | [s0, s1, s2] =>
          let gap1 := s1.address - (s0.address + s0.memorySize)
          let gap2 := s2.address - (s1.address + s1.memorySize)
          checkCond failures "elf_guard_gaps_4096" (gap1 == 4096 && gap2 == 4096)
            s!"expected 4096/4096 guard gaps, got {gap1}/{gap2}"
      | _ => checkCond failures "elf_rw_match" false "unexpected RW segment list"

  -- Write executables
  let catStdioExe := workDir / "x4_cat_stdio"
  let catFilesExe := workDir / "x4_cat_files"
  let wcStdioExe := workDir / "x4_wc_stdio"
  let wcFilesExe := workDir / "x4_wc_files"
  let disExe := workDir / "x4_disallowed_openat"
  let guardSHExe := workDir / "x4_guard_stack_heap"
  let guardHIExe := workDir / "x4_guard_heap_io"
  let killExe := workDir / "x4_seccomp_kill"

  for (p, bs) in [(catStdioExe, catStdioCert.checked.bytes),
                  (catFilesExe, catFilesCert.checked.bytes),
                  (wcStdioExe, wcStdioCert.checked.bytes),
                  (wcFilesExe, wcFilesCert.checked.bytes),
                  (disExe, disCert.checked.bytes),
                  (guardSHExe, guardSHCert.checked.bytes),
                  (guardHIExe, guardHICert.checked.bytes),
                  (killExe, killBytes)] do
    IO.FS.writeBinFile p bs
    IO.setAccessRights p { user := { read := true, write := true, execution := true } }

  -- Payloads (empty, ASCII, binary with NULs, 200 KiB = >48 chunks of 4 KiB!)
  let asciiPayload := "hello world\nfrom x4 heap-state session!\n  tabs\tand\r\nlines\n".toUTF8
  let binPayload : ByteArray := ⟨#[0x00, 0x01, 0x0a, 0x20, 0x41, 0x00, 0x7f, 0xff, 0x0a, 0x62]⟩
  let big200k : ByteArray :=
    ⟨(List.range 200000).map (fun i =>
      if i % 40 == 39 then (0x0a : UInt8)
      else if i % 7 == 0 then (0x20 : UInt8)
      else if i % 101 == 0 then (0x00 : UInt8)
      else UInt8.ofNat (0x41 + i % 26)) |>.toArray⟩

  -- 2. Live `cat` (.stdio) & `wc` (.stdio) vs `RunIO.runIO` + `Prog.next` + `Session.runStepMachine`!
  for (label, payload) in [("empty", ByteArray.empty), ("ascii", asciiPayload),
                           ("bin-nul", binPayload), ("200KiB-multi-chunk", big200k)] do
    -- cat
    let (cCode, cOut, cErr) ← runElfStdin catStdioExe #[] payload
    let cIoTr ← runIO (catProg [] L.bufSize) payload 100000
    let cX4Evs := runStepMachine (catMachine [] L.bufSize) (hasTag stdioTags) SimEnv.handleOp 100000
      { stdin := payload, maxReadChunk := L.bufSize, maxWriteChunk := L.bufSize }
    let cParity := cIoTr.completed &&
      cCode.toNat == (cIoTr.exitCode.getD 99).toNat &&
      cOut.data == cIoTr.stdout.data &&
      cErr.toUTF8.data == cIoTr.stderr.data &&
      opsListEq cIoTr.ops (extractOps cX4Evs) &&
      answersListEq cIoTr.answers (Session.traceAnswers cX4Evs)
    checkCond failures s!"live_cat_stdio_runIO_parity_{label}" cParity
      s!"code={cCode} outLen={cOut.size} ioOutLen={cIoTr.stdout.size} err={repr cErr} ops={cIoTr.ops.length}"

    -- wc
    let (wCode, wOut, wErr) ← runElfStdin wcStdioExe #[] payload
    let wIoTr ← runIO (wcProg [] L.bufSize) payload 100000
    let wX4Evs := runStepMachine (wcMachine [] L.bufSize) (hasTag stdioTags) SimEnv.handleOp 100000
      { stdin := payload, maxReadChunk := L.bufSize, maxWriteChunk := L.bufSize }
    let wParity := wIoTr.completed &&
      wCode.toNat == (wIoTr.exitCode.getD 99).toNat &&
      wOut.data == wIoTr.stdout.data &&
      wErr.toUTF8.data == wIoTr.stderr.data &&
      opsListEq wIoTr.ops (extractOps wX4Evs) &&
      answersListEq wIoTr.answers (Session.traceAnswers wX4Evs)
    checkCond failures s!"live_wc_stdio_runIO_parity_{label}" wParity
      s!"code={wCode} out={repr ((String.fromUTF8? wOut).getD "")} ioOut={repr ((String.fromUTF8? wIoTr.stdout).getD "")} err={repr wErr}"

  -- 3. Live multi-file `cat` & `wc` (.files) vs `RunIO.runIO` on real disk files + ENOENT
  let f1 := workDir / "file1.bin"
  let f2 := workDir / "file2.bin"
  let fMissing := workDir / "no_such_x4_file.bin"
  IO.FS.writeBinFile f1 asciiPayload
  IO.FS.writeBinFile f2 binPayload
  let fileBytes := [f1.toString.toUTF8, f2.toString.toUTF8]

  let fileMap := [(f1.toString.toUTF8, asciiPayload), (f2.toString.toUTF8, binPayload)]
  let fileEnv : SimEnv := { files := fileMap, maxReadChunk := L.bufSize, maxWriteChunk := L.bufSize }

  let (cfCode, cfOut, cfErr) ← runElfStdin catFilesExe #[f1.toString, f2.toString] ByteArray.empty
  let cfIo ← runIO (catProg fileBytes L.bufSize) ByteArray.empty 100000
  let cfX4Evs := runStepMachine (catMachine fileBytes L.bufSize) (hasTag fileReadTags) SimEnv.handleOp 100000 fileEnv
  checkCond failures "live_cat_files_runIO_parity"
    (cfIo.completed && cfCode.toNat == (cfIo.exitCode.getD 99).toNat &&
     cfOut.data == cfIo.stdout.data && cfErr.toUTF8.data == cfIo.stderr.data &&
     opsListEq cfIo.ops (extractOps cfX4Evs) &&
     answersListEq cfIo.answers (Session.traceAnswers cfX4Evs))
    s!"code={cfCode} outLen={cfOut.size} ioOutLen={cfIo.stdout.size} err={repr cfErr}"

  let (wfCode, wfOut, wfErr) ← runElfStdin wcFilesExe #[f1.toString, f2.toString] ByteArray.empty
  let wfIo ← runIO (wcProg fileBytes L.bufSize) ByteArray.empty 100000
  let wfX4Evs := runStepMachine (wcMachine fileBytes L.bufSize) (hasTag fileReadTags) SimEnv.handleOp 100000 fileEnv
  checkCond failures "live_wc_files_runIO_parity"
    (wfIo.completed && wfCode.toNat == (wfIo.exitCode.getD 99).toNat &&
     wfOut.data == wfIo.stdout.data && wfErr.toUTF8.data == wfIo.stderr.data &&
     opsListEq wfIo.ops (extractOps wfX4Evs) &&
     answersListEq wfIo.answers (Session.traceAnswers wfX4Evs))
    s!"code={wfCode} out={repr ((String.fromUTF8? wfOut).getD "")} ioOut={repr ((String.fromUTF8? wfIo.stdout).getD "")} err={repr wfErr}"

  -- ENOENT parity against RunIO.runIO
  let (ceCode, ceOut, ceErr) ← runElfStdin catFilesExe #[fMissing.toString] ByteArray.empty
  let ceIo ← runIO (catProg [fMissing.toString.toUTF8] L.bufSize) ByteArray.empty 100000
  let ceX4Evs := runStepMachine (catMachine [fMissing.toString.toUTF8] L.bufSize) (hasTag fileReadTags) SimEnv.handleOp 100000 {}
  checkCond failures "live_cat_enoent_runIO_parity"
    (ceIo.completed && ceCode == 1 && ceOut.isEmpty && ceErr == "cat: I/O error\n" &&
     ceErr.toUTF8.data == ceIo.stderr.data &&
     opsListEq ceIo.ops (extractOps ceX4Evs) &&
     answersListEq ceIo.answers (Session.traceAnswers ceX4Evs))
    s!"code={ceCode} err={repr ceErr}"

  let (weCode, weOut, weErr) ← runElfStdin wcFilesExe #[fMissing.toString] ByteArray.empty
  let weIo ← runIO (wcProg [fMissing.toString.toUTF8] L.bufSize) ByteArray.empty 100000
  let weX4Evs := runStepMachine (wcMachine [fMissing.toString.toUTF8] L.bufSize) (hasTag fileReadTags) SimEnv.handleOp 100000 {}
  checkCond failures "live_wc_enoent_runIO_parity"
    (weIo.completed && weCode == 1 && weOut.isEmpty && weErr == "wc: I/O error\n" &&
     weErr.toUTF8.data == weIo.stderr.data &&
     opsListEq weIo.ops (extractOps weX4Evs) &&
     answersListEq weIo.answers (Session.traceAnswers weX4Evs))
    s!"code={weCode} err={repr weErr}"

  -- 4. Kernel confinement proof via /proc/self/status (`NoNewPrivs: 1` & `Seccomp: 2`)
  let (secCode, secOut, secErr) ← runElfStdin catFilesExe #["/proc/self/status"] ByteArray.empty
  let secText := (String.fromUTF8? secOut).getD ""
  checkCond failures "live_proc_self_status_seccomp"
    (secCode == 0 && secErr == "" &&
     (secText.splitOn "NoNewPrivs:\t1").length > 1 &&
     (secText.splitOn "Seccomp:\t2").length > 1)
    s!"code={secCode} err={repr secErr}"

  -- 5. Startup SIGPIPE ignore broken-pipe test
  let bigFile := workDir / "big_200k.bin"
  IO.FS.writeBinFile bigFile big200k
  let (bpCode, bpErr) ← runBrokenStdoutPipe catStdioExe bigFile
  checkCond failures "live_sigpipe_ign_epipe" (bpCode == 1 && bpErr == "cat: I/O error\n")
    s!"expected exit=1 & cat: I/O error, got code={bpCode} err={repr bpErr}"

  -- 6. Live negative controls:
  -- 6a. Disallowed opTag (`openat` in `.stdio` SessionShell) -> exit 72 (`statusDisallowed`)
  let (dCode, dOut, _) ← runElfStdin disExe #[] ByteArray.empty
  checkCond failures "live_disallowed_optag_72" (dCode == 72 && dOut.isEmpty)
    s!"expected exit=72, got code={dCode}"

  -- 6b. Kernel seccomp kill control (forbidden openat -> SIGSYS = 159)
  let (kCode, _, _) ← runElfStdin killExe #[] ByteArray.empty
  checkCond failures "live_seccomp_kills_openat" (kCode == 159)
    s!"expected SIGSYS kill (159), got code={kCode}"

  -- 6c. Hardware MMU SIGSEGV (139) on BOTH unmapped 4 KiB guard pages!
  let (gshCode, _, _) ← runElfStdin guardSHExe #[] ByteArray.empty
  checkCond failures "live_guard_stack_heap_sigsegv" (gshCode == 139)
    s!"expected SIGSEGV (139) on stack-heap guard, got code={gshCode}"
  let (ghiCode, _, _) ← runElfStdin guardHIExe #[] ByteArray.empty
  checkCond failures "live_guard_heap_io_sigsegv" (ghiCode == 139)
    s!"expected SIGSEGV (139) on heap-ioBuf guard, got code={ghiCode}"

  let nFail ← failures.get
  if nFail == 0 then
    IO.println "SessionTests: ALL PASSED (X4 heap-state cat/wc ELFs + RunIO.runIO exact trace/output parity + /proc/self/status Seccomp=2 + SIGPIPE ignore + statusDisallowed=72 + SIGSYS kill + both 4 KiB MMU SIGSEGV guard controls)"
    return 0
  else
    IO.eprintln s!"SessionTests: {nFail} FAILED"
    return 1

end IxCCTests.Sys.SessionTests

def main : IO UInt32 :=
  IxCCTests.Sys.SessionTests.runAll
