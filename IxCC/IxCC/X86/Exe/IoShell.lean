import IxCC.Sys.Programs
import IxCC.X86.Exe.CallSpec
import IxCC.X86.Exe.Startup
import IxCC.X86.Exe.Validate
import IxCC.X86.ELF

/-!
# Certified Standalone Streaming I/O Shell (`IxCC.X86.Exe.IoShell`)

Builds standalone, zero-libc Linux x86-64 ELF64 executables for streaming `cat` and `wc`
directly from the single-source-of-truth `CallSpec` table (`CallSpec.emitBlock` and
`CallSpec.seccompFilter`), with:

1. **Two confinement envelopes derived directly from `IxCC.Sys.Programs`:**
   - `IoMode.stdio`: `seccompFilter [.read, .write, .exitGroup]` (matching `Programs.stdioOps`;
     zero filesystem access — `openat` and `close` are neither emitted nor allowed).
   - `IoMode.files`: `seccompFilter [.read, .write, .openat, .close, .exitGroup]` (matching
     `Programs.fileReadOps`; opens and streams `argv[1..]` in order, or falls back to `stdin`
     when `argc ≤ 1`).
2. **High-throughput 64 KiB streaming I/O loop:**
   - Dedicated RW stack/scratch segment (`64 KiB`) and 64 KiB I/O buffer segment separated by
     an unmapped 4 KiB guard page (`guardGap`).
   - Handles arbitrary short reads, short writes, and `EINTR` (`-4`) retries; fails closed on
     kernel overrun (`rax > count`) and zero-byte writes (`EIO`).
   - `wc` uses a **zero-branch 256-byte read-only lookup table (`wcLut`)** proved equivalent
     to `Programs.WcCounts.stepByte` for all 256 byte values (`fastStepByte_eq_stepByte`),
     updating byte count once per 64 KiB chunk (zero data-dependent branch mispredictions).
3. **Formal proofs (zero `sorry`, zero custom axioms, zero `partial`):**
   - `IoLayout.segmentsOk_of_check`, `IoLayout.default_check`;
   - `fastStepByte_eq_stepByte` & `fastUpdate_eq_wcUpdate`;
   - `ioShell_valid_default`, `ioShell_syscalls_confined`;
   - `catProg_stdio_seccomp_allowed`, `catProg_files_seccomp_allowed`,
     `wcProg_stdio_seccomp_allowed`, `wcProg_files_seccomp_allowed`, and
     `ioShell_seccomp_kills_disallowed` connecting `IxCC.Sys.Prog.next` + `UsesOnly` to
     `CallSpec.seccompBpf_sound`;
   - `writeChecked` emitting `Certified` ELF64 executables verified by both `X86.Exe.writeFor`
     and independent byte decoding (`Shell.check_sound` → `Shell.Valid`).
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.IoShell

open IxCC.Sys
open IxCC.Sys.Programs
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec

/-! ## Modes, kinds, and confinement envelopes -/

/-- Which streaming P0 utility to emit. -/
inductive IoKind where
  | cat
  | wc
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Seccomp confinement envelope: stdio-only vs file-reading CLI. -/
inductive IoMode where
  | stdio
  | files
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Static `OpTag` envelope permitted for each `IoMode`. -/
def allowedTags : IoMode → List OpTag
  | .stdio => [.read, .write, .exitGroup]
  | .files => [.read, .write, .openat, .close, .exitGroup]

/-- Corresponding `P0Call` list for `CallSpec.seccompBpf` / `CallSpec.seccompFilter`. -/
def allowedCalls (mode : IoMode) : List P0Call :=
  (allowedTags mode).map P0Call.ofOpTag

theorem stdioOps_iff_mem (t : OpTag) : stdioOps t ↔ t ∈ allowedTags .stdio := by
  simp [stdioOps, allowedTags]

theorem fileReadOps_iff_mem (t : OpTag) : fileReadOps t ↔ t ∈ allowedTags .files := by
  simp [fileReadOps, allowedTags]

/-- Every syscall emitted by `catProg [] bufSize` is allowed by the `.stdio` seccomp filter. -/
theorem catProg_stdio_seccomp_allowed (bufSize : Nat) (answers : List Answer) {op : IxCC.Sys.Op}
    (hreq : Prog.next (catProg [] bufSize) answers = .request op) :
    (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 op.tag.linuxNr = some seccompRetAllow := by
  have hu : Prog.UsesOnly (fun t => t ∈ allowedTags .stdio) (catProg [] bufSize) :=
    Prog.UsesOnly.mono (fun t h => (stdioOps_iff_mem t).1 h) (catProg_stdin_usesOnly bufSize)
  exact prog_seccomp_allowed hu answers hreq

/-- Every syscall emitted by `catProg files bufSize` is allowed by the `.files` seccomp filter. -/
theorem catProg_files_seccomp_allowed (files : List ByteArray) (bufSize : Nat)
    (answers : List Answer) {op : IxCC.Sys.Op}
    (hreq : Prog.next (catProg files bufSize) answers = .request op) :
    (seccompBpf (allowedCalls .files)).eval auditArchX8664 op.tag.linuxNr = some seccompRetAllow := by
  have hu : Prog.UsesOnly (fun t => t ∈ allowedTags .files) (catProg files bufSize) :=
    Prog.UsesOnly.mono (fun t h => (fileReadOps_iff_mem t).1 h) (catProg_usesOnly files bufSize)
  exact prog_seccomp_allowed hu answers hreq

/-- Every syscall emitted by `wcProg [] bufSize` is allowed by the `.stdio` seccomp filter. -/
theorem wcProg_stdio_seccomp_allowed (bufSize : Nat) (answers : List Answer) {op : IxCC.Sys.Op}
    (hreq : Prog.next (wcProg [] bufSize) answers = .request op) :
    (seccompBpf (allowedCalls .stdio)).eval auditArchX8664 op.tag.linuxNr = some seccompRetAllow := by
  have hu : Prog.UsesOnly (fun t => t ∈ allowedTags .stdio) (wcProg [] bufSize) :=
    Prog.UsesOnly.mono (fun t h => (stdioOps_iff_mem t).1 h) (wcProg_stdin_usesOnly bufSize)
  exact prog_seccomp_allowed hu answers hreq

/-- Every syscall emitted by `wcProg files bufSize` is allowed by the `.files` seccomp filter. -/
theorem wcProg_files_seccomp_allowed (files : List ByteArray) (bufSize : Nat)
    (answers : List Answer) {op : IxCC.Sys.Op}
    (hreq : Prog.next (wcProg files bufSize) answers = .request op) :
    (seccompBpf (allowedCalls .files)).eval auditArchX8664 op.tag.linuxNr = some seccompRetAllow := by
  have hu : Prog.UsesOnly (fun t => t ∈ allowedTags .files) (wcProg files bufSize) :=
    Prog.UsesOnly.mono (fun t h => (fileReadOps_iff_mem t).1 h) (wcProg_usesOnly files bufSize)
  exact prog_seccomp_allowed hu answers hreq

/-- Disallowed syscalls (or non-x86-64 architectures) are killed by the generated seccomp filter. -/
theorem ioShell_seccomp_kills_disallowed (mode : IoMode) (arch nr : Nat)
    (hdis : arch ≠ auditArchX8664 ∨ ∀ c ∈ allowedCalls mode, (p0Spec c).nr ≠ nr) :
    (seccompBpf (allowedCalls mode)).eval arch nr = some seccompRetKillProcess := by
  rw [seccompBpf_sound]
  apply ite_eq_right_iff.mpr
  rintro ⟨harch, c, hmem, hnr⟩
  rcases hdis with hna | hno
  · exact False.elim (hna harch)
  · exact False.elim (hno c hmem hnr)

/-! ## Proved branchless 256-byte LUT step equivalence for `wc` -/

/-- Branchless classification byte stored in `wcLut[b]`:
- `2` (`0b10`) for newline `0x0a` (`isNewline = 1`, `isNonSpace = 0`);
- `0` (`0b00`) for all other POSIX ASCII whitespace (`' '`, `\t`, `\v`, `\f`, `\r`);
- `1` (`0b01`) for every non-whitespace byte (`isNewline = 0`, `isNonSpace = 1`). -/
def wcLutByte (b : UInt8) : UInt8 :=
  if b == 0x0a then 2 else if isAsciiSpace b then 0 else 1

/-- 256-byte static read-only lookup table embedded in `wc`'s `PF_R` data segment. -/
def wcLut : List UInt8 :=
  (List.range 256).map fun i => wcLutByte (UInt8.ofNat i)

theorem wcLut_length : wcLut.length = 256 := by
  simp [wcLut]

theorem wcLut_getElem (b : UInt8) : wcLut[b.toNat]'(by simp [wcLut]; exact b.toBitVec.isLt) = wcLutByte b := by
  simp [wcLut, UInt8.ofNat_toNat]

/-- Exact branchless arithmetic step executed by `wcShell`'s x86-64 inner loop:
given `v = wcLutByte b ∈ {0, 1, 2}` and `prev = if c.inWord then 1 else 0`:
- `lines' = c.lines + (v >>> 1)`
- `isNonSpace = v &&& 1`
- `startedWord = (prev ^^^ 1) &&& isNonSpace`
- `words' = c.words + startedWord`
- `inWord' = (isNonSpace == 1)`. -/
def fastStepByte (c : WcCounts) (b : UInt8) : WcCounts :=
  let v : Nat := (wcLutByte b).toNat
  let prev : Nat := if c.inWord then 1 else 0
  let isNonSpace : Nat := v % 2
  let isNewline : Nat := v / 2
  let startedWord : Nat := (1 - prev) * isNonSpace
  { lines := c.lines + isNewline
    words := c.words + startedWord
    bytes := c.bytes + 1
    inWord := isNonSpace == 1 }

/-- **Exact byte-step equivalence**: `wcShell`'s branchless LUT step agrees with
`Programs.WcCounts.stepByte` on EVERY `WcCounts` state and EVERY byte `b : UInt8`. -/
theorem fastStepByte_eq_stepByte (c : WcCounts) (b : UInt8) :
    fastStepByte c b = WcCounts.stepByte c b := by
  unfold fastStepByte wcLutByte WcCounts.stepByte
  cases hnl : (b == 0x0a) with
  | true =>
      have hsp : isAsciiSpace b = true := by
        simp [isAsciiSpace, hnl]
      cases c.inWord <;> simp [hsp]
  | false =>
      cases hsp : isAsciiSpace b with
      | true =>
          cases c.inWord <;> simp
      | false =>
          cases c.inWord <;> simp

/-- **Multi-byte fold equivalence**: iterating `fastStepByte` across any byte list produces
the exact same `WcCounts` as `WcCounts.updateList`. -/
theorem fastUpdate_eq_wcUpdate (c : WcCounts) (bs : List UInt8) :
    bs.foldl fastStepByte c = c.updateList bs := by
  induction bs generalizing c with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.foldl_cons, WcCounts.updateList, fastStepByte_eq_stepByte]
      exact ih (WcCounts.stepByte c b)

/-! ## Memory layout -/

/-- Memory layout for a certified standalone streaming I/O executable:
- Stack + scratch RW segment at `dataBase` (`stackSize`, default 64 KiB);
- Unmapped 4 KiB guard page (`guardGap`);
- Dedicated streaming I/O buffer RW segment (`bufSize`, default 64 KiB). -/
structure IoLayout where
  stackSize : Nat := 65536
  bufSize : Nat := 65536
  deriving BEq, DecidableEq, Repr, Inhabited

namespace IoLayout

def scratchReserve : Nat := 128

def stackArea (L : IoLayout) : Nat := pageAlign L.stackSize
def bufArea (L : IoLayout) : Nat := pageAlign L.bufSize

/-- Base of the 128-byte scratch + decimal render area at the top of the stack segment. -/
def scratchBase (L : IoLayout) : Nat := dataBase + L.stackArea - scratchReserve

/-- Initial stack pointer for the shell (16-aligned, strictly below scratch area). -/
def shellTop (L : IoLayout) : Nat := L.scratchBase

/-- Start address of the streaming I/O buffer segment (separated by a 4 KiB guard page). -/
def bufStart (L : IoLayout) : Nat := dataBase + L.stackArea + guardGap

/-- The two zero-filled RW `PT_LOAD` segments separated by an unmapped guard page. -/
def segments (L : IoLayout) : List (Nat × Nat) :=
  [(dataBase, L.stackArea), (L.bufStart, L.bufArea)]

/-- Accepted layouts: stack ≥ 8 KiB (16-aligned), buffer ≥ 4 KiB and ≤ 16 MiB,
total footprint ≤ `maxDataBytes`. -/
def check (L : IoLayout) : Bool :=
  L.stackSize % 16 == 0 && decide (8192 ≤ L.stackSize) &&
    decide (4096 ≤ L.bufSize) && decide (L.bufSize ≤ 16 * 2 ^ 20) &&
    decide (L.stackArea + guardGap + L.bufArea ≤ maxDataBytes)

theorem segmentsOk_of_check (L : IoLayout) (hL : L.check = true) :
    segmentsOk L.segments = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨_, hs⟩, hb⟩, _⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hsa_pos : 0 < L.stackArea := by simp only [stackArea, pageAlign]; omega
  have hba_pos : 0 < L.bufArea := by simp only [bufArea, pageAlign]; omega
  have hsa_mod : L.stackArea % 0x1000 = 0 := by simp only [stackArea, pageAlign]; omega
  simp only [segments, segmentsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bufStart]
  refine ⟨⟨⟨by omega, hsa_pos⟩, by omega⟩, ⟨by omega, hba_pos⟩, by omega⟩

theorem default_check : ({} : IoLayout).check = true := by decide

end IoLayout

/-! ## Read-only data (seccomp filter, `sock_fprog`, error messages) -/

def ioErrorText : IoKind → String
  | .cat => "cat: I/O error\n"
  | .wc => "wc: I/O error\n"

def confineErrorText : String :=
  "ixcc-io: seccomp confinement failed\n"

/-- Read-only shell data placed at absolute address `addr`:
1. Generated classic-BPF seccomp filter (`CallSpec.seccompFilter (allowedCalls mode)`);
2. `struct sock_fprog` (`len`, 6 zero padding bytes, pointer to `addr`);
3. 32-byte `Startup.sigIgnActionBytes` (`struct kernel_sigaction` with `sa_handler = SIG_IGN`);
4. `ioErrorText kind`;
5. `confineErrorText`;
6. (for `.wc` only) 256-byte branchless `wcLut`. -/
def ioDataBytes (kind : IoKind) (mode : IoMode) (addr : Nat) : ByteArray :=
  let filt := seccompFilter (allowedCalls mode)
  let filtLen := (seccompBpf (allowedCalls mode)).length
  let ioMsg := (ioErrorText kind).toUTF8.data.toList
  let confMsg := confineErrorText.toUTF8.data.toList
  let tail := match kind with | .cat => [] | .wc => wcLut
  ⟨(filt ++ le16 filtLen ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++
    Startup.sigIgnActionBytes ++ ioMsg ++ confMsg ++ tail).toArray⟩

def ioFprogAddr (mode : IoMode) (addr : Nat) : Nat :=
  addr + 8 * (seccompBpf (allowedCalls mode)).length

def ioSigIgnAddr (mode : IoMode) (addr : Nat) : Nat :=
  ioFprogAddr mode addr + 16

def ioErrorAt (kind : IoKind) (mode : IoMode) (addr : Nat) : Nat × Nat :=
  (ioSigIgnAddr mode addr + Startup.sigIgnActionBytes.length, (ioErrorText kind).utf8ByteSize)

def confineErrorAt (kind : IoKind) (mode : IoMode) (addr : Nat) : Nat × Nat :=
  let (ioAddr, ioLen) := ioErrorAt kind mode addr
  (ioAddr + ioLen, confineErrorText.utf8ByteSize)

def wcLutAddr (mode : IoMode) (addr : Nat) : Nat :=
  let (cAddr, cLen) := confineErrorAt .wc mode addr
  cAddr + cLen

/-! ## Typed x86-64 shell builders -/

section Builders

private def ins (i : X86.Instr) : Shell.Instr := .instr i
private def movI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def movR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.mov .w64 d (.reg s))
private def at_ (b : GPR) (disp : Nat := 0) (index : Option IndexReg := none) : MemAddr :=
  { base := some b, index, scale := .one, displacement := UInt32.ofNat disp }
private def ld (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w64 d a)
private def ld8 (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w8 d a)
private def st (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w64 a s)
private def st8 (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w8 a s)
private def addI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v)))
private def subI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .sub .w64 r (.imm (UInt32.ofNat v)))
private def andI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .and .w64 r (.imm (UInt32.ofNat v)))
private def xorI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .xor .w64 r (.imm (UInt32.ofNat v)))
private def addR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.alu .add .w64 d (.reg s))
private def subR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.alu .sub .w64 d (.reg s))
private def andR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.alu .and .w64 d (.reg s))
private def shrI (r : GPR) (n : Nat) : Shell.Instr :=
  ins (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def call (b : Nat) : Shell.Instr := ins (.call (UInt32.ofNat b))
private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def cmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def ifNonzero (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne (UInt32.ofNat t) (UInt32.ofNat f)
private def jump (b : Nat) : Terminator := .jump (UInt32.ofNat b)
private def blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block :=
  { instructions := is, terminator := t }

/-- Linux x86-64 `-EINTR` (`-4`) as a 64-bit unsigned word. -/
private def negEintr : Nat := 2 ^ 64 - 4
/-- Linux x86-64 `AT_FDCWD` (`-100`) as a 64-bit unsigned word. -/
private def atFdcwdWord : Nat := 2 ^ 64 - 100

end Builders

/-! ## Certified Streaming `cat` Shell -/

namespace CatB
def start := 0
def prctl := 1
def seccomp := 2
def dispatch := 3
def useStdin := 4
def nextFile := 5
def openFile := 6
def openOk := 7
def readLoop := 8
def readNeg := 9
def readZero := 10
def readCheck := 11
def writeInit := 12
def writeLoop := 13
def writeSys := 14
def writeNeg := 15
def writeZero := 16
def writeCheck := 17
def writeAdv := 18
def afterFd := 19
def closeAndNext := 20
def closeAndFail := 21
def doCloseFail := 22
def failIo := 23
def failConfine := 24
def reportLoop := 25
def reportSys := 26
def reportCheck := 27
def reportAdv := 28
def reportExit := 29
def doneOk := 30
def sysRtSigaction := 31
def sysPrctl := 32
def sysSeccomp := 33
def sysRead := 34
def sysWrite := 35
def sysExit := 36
def sysOpenat := 37
def sysClose := 38
end CatB

/-- Certified standalone streaming `cat` shell built from `CallSpec.emitBlock`,
`Startup.sigIgnActionBytes`, and `CallSpec.seccompFilter`.
Startup installs `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` (so broken pipes return `-EPIPE`
cleanly instead of killing the process), `prctl(PR_SET_NO_NEW_PRIVS, 1, …)`, and `seccomp`.
- In `.stdio` mode: post-confinement embeds ONLY `read`, `write`, `exit_group` syscall blocks
  (never emits `openat` or `close` syscalls) and streams `stdin` → `stdout` in `L.bufSize` chunks.
- In `.files` mode: additionally emits `openat` and `close` blocks, opening and streaming each
  `argv[1..]` file in order (or `stdin` if `argc ≤ 1`). -/
def catShell (mode : IoMode) (L : IoLayout) (dataAddr : Nat) : Shell.Program :=
  let fprog := ioFprogAddr mode dataAddr
  let sigIgn := ioSigIgnAddr mode dataAddr
  let (ioAddr, ioLen) := ioErrorAt .cat mode dataAddr
  let (confAddr, confLen) := confineErrorAt .cat mode dataAddr
  let coreBlocks : Array Shell.Block := #[
    -- 0 start: read argc -> r12, &argv[1] -> r13, switch to shell stack, ignore SIGPIPE
    blk #[ld .r12 (at_ .rsp 0), ins (X86.Instr.lea .r13 (at_ .rsp 16)),
          movI .rsp L.shellTop,
          movI .rdi 13, movI .rsi sigIgn, movI .rdx 0, movI .rcx 8,
          call CatB.sysRtSigaction]
      (ifNonzero .rax CatB.failConfine CatB.prctl),
    -- 1 prctl: prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
    blk #[movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .rcx 0, movI .r8 0,
          call CatB.sysPrctl]
      (ifNonzero .rax CatB.failConfine CatB.seccomp),
    -- 2 seccomp: install generated CallSpec seccomp BPF filter
    blk #[movI .rdi 1, movI .rsi 0, movI .rdx fprog, call CatB.sysSeccomp]
      (ifNonzero .rax CatB.failConfine CatB.dispatch),
    -- 3 dispatch: .stdio always uses stdin; .files uses argv[1..] if argc > 1 else stdin
    match mode with
    | .stdio => blk #[] (jump CatB.useStdin)
    | .files => blk #[] (cmpI .r12 1 .unsignedLe CatB.useStdin CatB.openFile),
    -- 4 useStdin: r14 := 0 (stdin), r15 := 0 (not opened), r12 := 1
    blk #[movI .r14 0, movI .r15 0, movI .r12 1] (jump CatB.readLoop),
    -- 5 nextFile: if r12 <= 1 then exit 0 else open next argv path
    match mode with
    | .stdio => blk #[] (jump CatB.doneOk)
    | .files => blk #[] (cmpI .r12 1 .unsignedLe CatB.doneOk CatB.openFile),
    -- 6 openFile: openat(AT_FDCWD, argv[i], O_RDONLY, 0)
    match mode with
    | .stdio => blk #[] (jump CatB.useStdin)
    | .files =>
        blk #[ld .rsi (at_ .r13 0), addI .r13 8, subI .r12 1,
              movI .rdi atFdcwdWord, movI .rdx 0, movI .rcx 0,
              call CatB.sysOpenat]
          (cmpI .rax 0 .signedLt CatB.failIo CatB.openOk),
    -- 7 openOk: r14 := fd, r15 := 1 (opened)
    blk #[movR .r14 .rax, movI .r15 1] (jump CatB.readLoop),
    -- 8 readLoop: read(r14, bufStart, bufSize)
    blk #[movR .rdi .r14, movI .rsi L.bufStart, movI .rdx L.bufSize, call CatB.sysRead]
      (cmpI .rax 0 .signedLt CatB.readNeg CatB.readZero),
    -- 9 readNeg: retry on EINTR (-4), else close & fail
    blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq CatB.readLoop CatB.closeAndFail),
    -- 10 readZero: 0 -> EOF
    blk #[] (cmpI .rax 0 .eq CatB.afterFd CatB.readCheck),
    -- 11 readCheck: guard kernel overrun rax > bufSize
    blk #[movI .rcx L.bufSize] (cmpR .rax .rcx .unsignedGt CatB.closeAndFail CatB.writeInit),
    -- 12 writeInit: rbp := bufStart, rbx := n
    blk #[movI .rbp L.bufStart, movR .rbx .rax] (jump CatB.writeLoop),
    -- 13 writeLoop: drain rbx bytes from rbp to stdout
    blk #[] (cmpI .rbx 0 .eq CatB.readLoop CatB.writeSys),
    -- 14 writeSys: write(1, rbp, rbx)
    blk #[movI .rdi 1, movR .rsi .rbp, movR .rdx .rbx, call CatB.sysWrite]
      (cmpI .rax 0 .signedLt CatB.writeNeg CatB.writeZero),
    -- 15 writeNeg: retry on EINTR (-4), else close & fail
    blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq CatB.writeLoop CatB.closeAndFail),
    -- 16 writeZero: zero-byte write -> EIO
    blk #[] (cmpI .rax 0 .eq CatB.closeAndFail CatB.writeCheck),
    -- 17 writeCheck: guard kernel overrun rax > rbx
    blk #[] (cmpR .rax .rbx .unsignedGt CatB.closeAndFail CatB.writeAdv),
    -- 18 writeAdv: advance write cursor
    blk #[addR .rbp .rax, subR .rbx .rax] (jump CatB.writeLoop),
    -- 19 afterFd: close if opened, else finish
    blk #[] (cmpI .r15 0 .eq CatB.doneOk CatB.closeAndNext),
    -- 20 closeAndNext: close(r14) and advance to next file
    match mode with
    | .stdio => blk #[] (jump CatB.doneOk)
    | .files => blk #[movR .rdi .r14, call CatB.sysClose] (jump CatB.nextFile),
    -- 21 closeAndFail: close if opened before reporting I/O error
    blk #[] (cmpI .r15 0 .eq CatB.failIo CatB.doCloseFail),
    -- 22 doCloseFail
    match mode with
    | .stdio => blk #[] (jump CatB.failIo)
    | .files => blk #[movR .rdi .r14, call CatB.sysClose] (jump CatB.failIo),
    -- 23 failIo: write "cat: I/O error\n" to stderr, exit 1
    blk #[movI .rbp ioAddr, movI .rbx ioLen, movI .r15 1] (jump CatB.reportLoop),
    -- 24 failConfine: write confinement error to stderr, exit 75
    blk #[movI .rbp confAddr, movI .rbx confLen, movI .r15 75] (jump CatB.reportLoop),
    -- 25 reportLoop: best-effort stderr write loop
    blk #[] (cmpI .rbx 0 .eq CatB.reportExit CatB.reportSys),
    -- 26 reportSys
    blk #[movI .rdi 2, movR .rsi .rbp, movR .rdx .rbx, call CatB.sysWrite]
      (cmpI .rax 0 .signedLe CatB.reportExit CatB.reportCheck),
    -- 27 reportCheck
    blk #[] (cmpR .rax .rbx .unsignedGt CatB.reportExit CatB.reportAdv),
    -- 28 reportAdv
    blk #[addR .rbp .rax, subR .rbx .rax] (jump CatB.reportLoop),
    -- 29 reportExit: exit_group(r15)
    blk #[movR .rdi .r15] (jump CatB.sysExit),
    -- 30 doneOk: exit_group(0)
    blk #[movI .rdi 0] (jump CatB.sysExit),
    -- 31..36: CallSpec generated syscall procedure blocks
    (p0Spec .rtSigaction).emitBlock,
    (p0Spec .prctl).emitBlock,
    (p0Spec .seccomp).emitBlock,
    (p0Spec .read).emitBlock,
    (p0Spec .write).emitBlock,
    (p0Spec .exitGroup).emitBlock CatB.sysExit
  ]
  let blocks :=
    match mode with
    | .stdio => coreBlocks
    | .files => coreBlocks ++ #[(p0Spec .openat).emitBlock, (p0Spec .close).emitBlock]
  { blocks }

/-! ## Certified Streaming `wc` Shell -/

namespace WcB
def start := 0
def prctl := 1
def seccomp := 2
def dispatch := 3
def useStdin := 4
def nextFile := 5
def openFile := 6
def openOk := 7
def readLoop := 8
def readNeg := 9
def readZero := 10
def readCheck := 11
def chunkInit := 12
def wcByteLoop := 13
def afterFd := 14
def closeAndNext := 15
def renderOut := 16
def renderDec := 17
def renderRet := 18
def writeLoop := 19
def writeSys := 20
def writeNeg := 21
def writeZero := 22
def writeCheck := 23
def writeAdv := 24
def closeAndFail := 25
def doCloseFail := 26
def failIo := 27
def failIoQuiet := 28
def failConfine := 29
def reportLoop := 30
def reportSys := 31
def reportCheck := 32
def reportAdv := 33
def reportExit := 34
def doneOk := 35
def sysRtSigaction := 36
def sysPrctl := 37
def sysSeccomp := 38
def sysRead := 39
def sysWrite := 40
def sysExit := 41
def sysOpenat := 42
def sysClose := 43
end WcB

/-- Certified standalone streaming `wc` shell built from `CallSpec.emitBlock`,
`Startup.sigIgnActionBytes`, and `CallSpec.seccompFilter`.
Startup installs `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)`, `prctl(PR_SET_NO_NEW_PRIVS)`,
and `seccomp`. Counts `(lines, words, bytes)` across `stdin` (or `argv[1..]` in `.files` mode)
using the branchless 256-byte LUT step proved equivalent to `WcCounts.stepByte`
(`fastStepByte_eq_stepByte`), renders `"<lines> <words> <bytes>\n"` to `stdout`, and exits
with status 0 (or 1 on error). -/
def wcShell (mode : IoMode) (L : IoLayout) (dataAddr : Nat) : Shell.Program :=
  let fprog := ioFprogAddr mode dataAddr
  let sigIgn := ioSigIgnAddr mode dataAddr
  let (ioAddr, ioLen) := ioErrorAt .wc mode dataAddr
  let (confAddr, confLen) := confineErrorAt .wc mode dataAddr
  let lutAddr := wcLutAddr mode dataAddr
  let S := L.scratchBase
  let coreBlocks : Array Shell.Block := #[
    -- 0 start: save argc and &argv[1] into scratch, zero (lines=rbx, words=rbp, bytes=r14, inWord=r15), ignore SIGPIPE
    blk #[ld .rax (at_ .rsp 0), ins (X86.Instr.lea .rcx (at_ .rsp 16)),
          movI .rsp L.shellTop, movI .r10 S,
          st (at_ .r10 0) .rax, st (at_ .r10 8) .rcx,
          movI .rbx 0, movI .rbp 0, movI .r14 0, movI .r15 0,
          movI .rdi 13, movI .rsi sigIgn, movI .rdx 0, movI .rcx 8,
          call WcB.sysRtSigaction]
      (ifNonzero .rax WcB.failConfine WcB.prctl),
    -- 1 prctl: prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
    blk #[movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .rcx 0, movI .r8 0,
          call WcB.sysPrctl]
      (ifNonzero .rax WcB.failConfine WcB.seccomp),
    -- 2 seccomp: install generated CallSpec seccomp BPF filter
    blk #[movI .rdi 1, movI .rsi 0, movI .rdx fprog, call WcB.sysSeccomp]
      (ifNonzero .rax WcB.failConfine WcB.dispatch),
    -- 3 dispatch
    match mode with
    | .stdio => blk #[] (jump WcB.useStdin)
    | .files => blk #[movI .r10 S, ld .rax (at_ .r10 0)]
        (cmpI .rax 1 .unsignedLe WcB.useStdin WcB.openFile),
    -- 4 useStdin: cur_fd := 0, is_opened := 0
    blk #[movI .r10 S, movI .rax 0, st (at_ .r10 16) .rax, st (at_ .r10 24) .rax]
      (jump WcB.readLoop),
    -- 5 nextFile
    match mode with
    | .stdio => blk #[] (jump WcB.renderOut)
    | .files => blk #[movI .r10 S, ld .rax (at_ .r10 0)]
        (cmpI .rax 1 .unsignedLe WcB.renderOut WcB.openFile),
    -- 6 openFile
    match mode with
    | .stdio => blk #[] (jump WcB.useStdin)
    | .files =>
        blk #[movI .r10 S, ld .rax (at_ .r10 0), subI .rax 1, st (at_ .r10 0) .rax,
              ld .r12 (at_ .r10 8), ld .rsi (at_ .r12 0), addI .r12 8, st (at_ .r10 8) .r12,
              movI .rdi atFdcwdWord, movI .rdx 0, movI .rcx 0,
              call WcB.sysOpenat]
          (cmpI .rax 0 .signedLt WcB.failIo WcB.openOk),
    -- 7 openOk: cur_fd := rax, is_opened := 1
    blk #[movI .r10 S, st (at_ .r10 16) .rax, movI .rax 1, st (at_ .r10 24) .rax]
      (jump WcB.readLoop),
    -- 8 readLoop: read(cur_fd, bufStart, bufSize)
    blk #[movI .r10 S, ld .rdi (at_ .r10 16), movI .rsi L.bufStart, movI .rdx L.bufSize,
          call WcB.sysRead]
      (cmpI .rax 0 .signedLt WcB.readNeg WcB.readZero),
    -- 9 readNeg: retry on EINTR (-4), else close & fail
    blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq WcB.readLoop WcB.closeAndFail),
    -- 10 readZero: 0 -> EOF
    blk #[] (cmpI .rax 0 .eq WcB.afterFd WcB.readCheck),
    -- 11 readCheck: guard kernel overrun rax > bufSize
    blk #[movI .rcx L.bufSize] (cmpR .rax .rcx .unsignedGt WcB.closeAndFail WcB.chunkInit),
    -- 12 chunkInit: bytes += rax, r8 := wcLutAddr, ptr := bufStart, endPtr := bufStart + rax
    blk #[addR .r14 .rax, movI .r8 lutAddr, movI .r12 L.bufStart, movI .r13 L.bufStart, addR .r13 .rax]
      (jump WcB.wcByteLoop),
    -- 13 wcByteLoop: zero-branch LUT step (`fastStepByte_eq_stepByte`)
    blk #[ld8 .rax (at_ .r12 0),
          ld8 .rcx (at_ .r8 0 (some .rax)),
          movR .rdx .rcx, shrI .rdx 1, addR .rbx .rdx,
          andI .rcx 1, xorI .r15 1, andR .r15 .rcx, addR .rbp .r15, movR .r15 .rcx,
          addI .r12 1]
      (cmpR .r12 .r13 .unsignedLt WcB.wcByteLoop WcB.readLoop),
    -- 14 afterFd
    blk #[movI .r10 S, ld .rax (at_ .r10 24)] (cmpI .rax 0 .eq WcB.renderOut WcB.closeAndNext),
    -- 15 closeAndNext
    match mode with
    | .stdio => blk #[] (jump WcB.renderOut)
    | .files => blk #[movI .r10 S, ld .rdi (at_ .r10 16), call WcB.sysClose] (jump WcB.nextFile),
    -- 16 renderOut: format "<lines> <words> <bytes>\n" right-to-left into [S+32..S+96)
    blk #[movI .rsi (S + 95), movI .r8 10, st8 (at_ .rsi 0) .r8,
          movR .rax .r14, call WcB.renderDec,
          subI .rsi 1, movI .r8 32, st8 (at_ .rsi 0) .r8,
          movR .rax .rbp, call WcB.renderDec,
          subI .rsi 1, movI .r8 32, st8 (at_ .rsi 0) .r8,
          movR .rax .rbx, call WcB.renderDec,
          movR .rbp .rsi, movI .rbx (S + 96), subR .rbx .rsi]
      (jump WcB.writeLoop),
    -- 17 renderDec: unsigned decimal digits of rax, right-to-left before rsi
    blk #[movI .rdx 0, movI .rcx 10, ins (.op (Op.divM .w64) [.reg .rcx]),
          addI .rdx 48, subI .rsi 1, st8 (at_ .rsi 0) .rdx]
      (ifNonzero .rax WcB.renderDec WcB.renderRet),
    -- 18 renderRet
    blk #[] .ret,
    -- 19 writeLoop: write rendered counts to stdout
    blk #[] (cmpI .rbx 0 .eq WcB.doneOk WcB.writeSys),
    -- 20 writeSys
    blk #[movI .rdi 1, movR .rsi .rbp, movR .rdx .rbx, call WcB.sysWrite]
      (cmpI .rax 0 .signedLt WcB.writeNeg WcB.writeZero),
    -- 21 writeNeg
    blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq WcB.writeLoop WcB.failIoQuiet),
    -- 22 writeZero
    blk #[] (cmpI .rax 0 .eq WcB.failIoQuiet WcB.writeCheck),
    -- 23 writeCheck
    blk #[] (cmpR .rax .rbx .unsignedGt WcB.failIoQuiet WcB.writeAdv),
    -- 24 writeAdv
    blk #[addR .rbp .rax, subR .rbx .rax] (jump WcB.writeLoop),
    -- 25 closeAndFail
    blk #[movI .r10 S, ld .rax (at_ .r10 24)] (cmpI .rax 0 .eq WcB.failIo WcB.doCloseFail),
    -- 26 doCloseFail
    match mode with
    | .stdio => blk #[] (jump WcB.failIo)
    | .files => blk #[movI .r10 S, ld .rdi (at_ .r10 16), call WcB.sysClose] (jump WcB.failIo),
    -- 27 failIo
    blk #[movI .rbp ioAddr, movI .rbx ioLen, movI .r15 1] (jump WcB.reportLoop),
    -- 28 failIoQuiet
    blk #[movI .rdi 1] (jump WcB.sysExit),
    -- 29 failConfine
    blk #[movI .rbp confAddr, movI .rbx confLen, movI .r15 75] (jump WcB.reportLoop),
    -- 30 reportLoop
    blk #[] (cmpI .rbx 0 .eq WcB.reportExit WcB.reportSys),
    -- 31 reportSys
    blk #[movI .rdi 2, movR .rsi .rbp, movR .rdx .rbx, call WcB.sysWrite]
      (cmpI .rax 0 .signedLe WcB.reportExit WcB.reportCheck),
    -- 32 reportCheck
    blk #[] (cmpR .rax .rbx .unsignedGt WcB.reportExit WcB.reportAdv),
    -- 33 reportAdv
    blk #[addR .rbp .rax, subR .rbx .rax] (jump WcB.reportLoop),
    -- 34 reportExit
    blk #[movR .rdi .r15] (jump WcB.sysExit),
    -- 35 doneOk
    blk #[movI .rdi 0] (jump WcB.sysExit),
    -- 36..41: CallSpec generated syscall procedure blocks
    (p0Spec .rtSigaction).emitBlock,
    (p0Spec .prctl).emitBlock,
    (p0Spec .seccomp).emitBlock,
    (p0Spec .read).emitBlock,
    (p0Spec .write).emitBlock,
    (p0Spec .exitGroup).emitBlock WcB.sysExit
  ]
  let blocks :=
    match mode with
    | .stdio => coreBlocks
    | .files => coreBlocks ++ #[(p0Spec .openat).emitBlock, (p0Spec .close).emitBlock]
  { blocks }

/-- Unified dispatcher for certified streaming I/O shells (`cat` and `wc`). -/
def ioShell (kind : IoKind) (mode : IoMode) (L : IoLayout) (dataAddr : Nat) : Shell.Program :=
  match kind with
  | .cat => catShell mode L dataAddr
  | .wc => wcShell mode L dataAddr

theorem catShell_stdio_valid_default : (catShell .stdio {} fileBase).valid = true := by
  decide +kernel

theorem catShell_files_valid_default : (catShell .files {} fileBase).valid = true := by
  decide +kernel

theorem wcShell_stdio_valid_default : (wcShell .stdio {} fileBase).valid = true := by
  decide +kernel

theorem wcShell_files_valid_default : (wcShell .files {} fileBase).valid = true := by
  decide +kernel

/-- Every default-layout `ioShell` (`cat`/`wc` × `stdio`/`files`) is valid (`Shell.Program.valid`). -/
theorem ioShell_valid_default (kind : IoKind) (mode : IoMode) :
    (ioShell kind mode {} fileBase).valid = true := by
  cases kind with
  | cat => cases mode with | stdio => exact catShell_stdio_valid_default | files => exact catShell_files_valid_default
  | wc => cases mode with | stdio => exact wcShell_stdio_valid_default | files => exact wcShell_files_valid_default

/-- The startup `P0Call` procedures embedded in `ioShell` prior to seccomp confinement. -/
def embeddedStartupCalls : List P0Call :=
  [.rtSigaction, .prctl, .seccomp]

/-- The post-confinement `P0Call` procedure blocks embedded in `ioShell kind mode`.
Notice that `.stdio` mode embeds ONLY `[.read, .write, .exitGroup]`, matching `allowedCalls .stdio`,
and `.files` mode embeds `[.read, .write, .exitGroup, .openat, .close]`, matching `allowedCalls .files`. -/
def embeddedPostConfineCalls : IoMode → List P0Call
  | .stdio => [.read, .write, .exitGroup]
  | .files => [.read, .write, .exitGroup, .openat, .close]

/-- All `P0Call` procedures embedded in `ioShell kind mode` (startup + post-confinement). -/
def embeddedAllCalls (mode : IoMode) : List P0Call :=
  embeddedStartupCalls ++ embeddedPostConfineCalls mode

/-- Whether a `Shell.Block` contains any `.syscall` (`0F 05`) instruction. -/
def blockHasSyscall (b : Shell.Block) : Bool :=
  b.instructions.any fun
    | .syscall => true
    | _ => false

/-- Block `b` is the exact `CallSpec.emitBlock` procedure for `c` (with `exitBlk` self-loop for `exit_group`). -/
def isEmitOf (exitBlk : Nat) (c : P0Call) (b : Shell.Block) : Prop :=
  b = (p0Spec c).emitBlock (if c == .exitGroup then exitBlk else 0)

private theorem toArray_toList {α : Type} (xs : List α) : xs.toArray.toList = xs := rfl

/-- **Static AST confinement for `catShell`**: every block in `(catShell mode L dataAddr).blocks`
containing a `.syscall` instruction is literally `(p0Spec c).emitBlock` for some
`c ∈ embeddedAllCalls mode` (zero stray syscalls; zero `openat`/`close` in `.stdio` mode). -/
theorem catShell_syscall_blocks_confined (mode : IoMode) (L : IoLayout) (dataAddr : Nat)
    {b : Shell.Block} (hb : b ∈ (catShell mode L dataAddr).blocks.toList)
    (hsys : blockHasSyscall b = true) :
    ∃ c ∈ embeddedAllCalls mode, isEmitOf CatB.sysExit c b := by
  cases mode with
  | stdio =>
      simp only [catShell, toArray_toList, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [blockHasSyscall, blk, ins, movI, movR, ld, addR, subR, call] at hsys)
      · exact ⟨.rtSigaction, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.prctl, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.seccomp, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.read, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.write, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.exitGroup, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
  | files =>
      simp only [catShell, Array.toList_append, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl)
      all_goals try (simp [blockHasSyscall, blk, ins, movI, movR, ld, addI, subI, addR, subR, call] at hsys)
      · exact ⟨.rtSigaction, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.prctl, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.seccomp, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.read, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.write, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.exitGroup, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.openat, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.close, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩

/-- **Static AST confinement for `wcShell`**: every block in `(wcShell mode L dataAddr).blocks`
containing a `.syscall` instruction is literally `(p0Spec c).emitBlock` for some
`c ∈ embeddedAllCalls mode` (zero stray syscalls; zero `openat`/`close` in `.stdio` mode). -/
theorem wcShell_syscall_blocks_confined (mode : IoMode) (L : IoLayout) (dataAddr : Nat)
    {b : Shell.Block} (hb : b ∈ (wcShell mode L dataAddr).blocks.toList)
    (hsys : blockHasSyscall b = true) :
    ∃ c ∈ embeddedAllCalls mode, isEmitOf WcB.sysExit c b := by
  cases mode with
  | stdio =>
      simp only [wcShell, toArray_toList, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
      all_goals try (simp [blockHasSyscall, blk, ins, movI, movR, ld, ld8, st, st8,
        addI, subI, andI, xorI, addR, subR, andR, shrI, call] at hsys)
      · exact ⟨.rtSigaction, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.prctl, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.seccomp, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.read, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.write, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.exitGroup, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
  | files =>
      simp only [wcShell, Array.toList_append, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl) | (rfl | rfl)
      all_goals try (simp [blockHasSyscall, blk, ins, movI, movR, ld, ld8, st, st8,
        addI, subI, andI, xorI, addR, subR, andR, shrI, call] at hsys)
      · exact ⟨.rtSigaction, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.prctl, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.seccomp, by simp [embeddedAllCalls, embeddedStartupCalls], rfl⟩
      · exact ⟨.read, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.write, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.exitGroup, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.openat, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩
      · exact ⟨.close, by simp [embeddedAllCalls, embeddedPostConfineCalls], rfl⟩

/-- Every post-confinement syscall block embedded in `ioShell kind mode` is allowed by the
generated seccomp filter `CallSpec.seccompBpf (allowedCalls mode)`. -/
theorem ioShell_syscalls_confined (mode : IoMode) {c : P0Call}
    (hc : c ∈ embeddedPostConfineCalls mode) :
    (seccompBpf (allowedCalls mode)).eval auditArchX8664 (p0Spec c).nr = some seccompRetAllow := by
  rw [seccompBpf_sound]
  apply ite_eq_left_iff.mpr
  intro hneg
  apply False.elim
  apply hneg
  refine ⟨rfl, c, ?_, rfl⟩
  cases mode <;> simp only [embeddedPostConfineCalls, allowedCalls, allowedTags, P0Call.ofOpTag,
    List.map, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢ <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp

/-! ## Standalone ELF64 Frame & Certified Emitter -/

/-- Minimal dummy ELF64 object (zero relocations, zero exports required) carrying a fixed
provenance note for self-contained `IoShell` standalone executables. -/
private def ioShellProvenance : ELF.Provenance :=
  .ixir2 ⟨⟨Array.replicate 32 0x5a⟩, by decide⟩

def minimalObject : Except Error ByteArray :=
  let prog : X86.Program := {
    entry := 0
    blocks := #[{ instructions := #[X86.Instr.mov .w64 .rax (.imm 0)], terminator := .ret }]
  }
  match X86.Encode.Program.encode prog with
  | .error _ => .error .invalidExecutable
  | .ok encoded =>
      match ELF.write {
        encoded
        entryBlock := 0
        exportName := "cx_init"
        exports := []
        provenance := ioShellProvenance
      } with
      | .error _ => .error .invalidExecutable
      | .ok obj => .ok obj

/-- The `Write.Frame` for a certified streaming `cat` or `wc` executable. -/
def frame (kind : IoKind) (mode : IoMode) (L : IoLayout) : Frame where
  data := ioDataBytes kind mode
  code := ioShell kind mode L
  exports := []
  segments := L.segments

/-- A certified standalone streaming I/O executable:
- ELF64 structure and program headers verified by `X86.Exe.writeFor`;
- Layout verified by `IoLayout.check` (giving `segmentsOk` via `IoLayout.segmentsOk_of_check`);
- Every x86-64 instruction, branch target, and `syscall` (`0F 05`) byte-decoded and verified
  by `Shell.check_sound` (`Shell.Valid`). -/
structure Certified (kind : IoKind) (mode : IoMode) (L : IoLayout) (object : ByteArray) where
  checked : Checked (frame kind mode L) object
  layoutOk : L.check = true
  shell : Shell.Valid (ioShell kind mode L (fileBase + checked.plan.placement.dataOffset))
    checked.bytes checked.plan.placement.shellOffset (exportAt object checked.plan.placement)

/-- Build and formally certify a standalone streaming `cat` or `wc` Linux x86-64 executable. -/
def writeCheckedWith (kind : IoKind) (mode : IoMode) (L : IoLayout) (object : ByteArray) :
    Except Error (Certified kind mode L object) :=
  if hL : L.check = true then
    match writeFor (frame kind mode L) object with
    | .error e => .error e
    | .ok c =>
        if hs : shellOk (frame kind mode L) object c.plan c.bytes = true then
          .ok (Certified.mk c hL (Shell.check_sound hs))
        else
          .error .invalidExecutable
  else
    .error .layout

/-- Convenience emitter using `minimalObject` to produce certified standalone `cat`/`wc` ELF bytes. -/
def emitStandalone (kind : IoKind) (mode : IoMode := .files) (L : IoLayout := {}) :
    Except Error ByteArray := do
  let obj ← minimalObject
  let cert ← writeCheckedWith kind mode L obj
  pure cert.checked.bytes

end IxCC.X86.Exe.IoShell
