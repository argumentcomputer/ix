import IxCC.Sys.Session.Bridge
import IxCC.X86.Exe.CallSpec
import IxCC.X86.Exe.Startup
import IxCC.X86.Exe.Validate

/-!
# Certified X4 Heap-State Session Executable Shell (`IxCC.X86.Exe.SessionShell`)

Builds standalone, zero-libc, seccomp-confined Linux x86-64 ELF64 executables for
**X4 heap-state sessions** (`IxCC.Sys.Prog` / `StepMachine` compiled objects exporting
`cx_init` and a session step root `step`):

1. **Three strictly disjoint RW `PT_LOAD` segments separated by two unmapped 4 KiB MMU
   guard pages (`SessionLayout`)**:
   - `[dataBase, dataBase + stackArea)`: program call stack + 256-byte dedicated shell scratch
     and shell stack (`C = stackTop`, `shellTop = C + 256`);
   - Unmapped 4 KiB MMU guard page (`guardGap`);
   - `[regionStart, regionStart + regionArea)`: **persistent X4 heap region**, initialized
     **ONCE** via `cx_init(regionStart, region, budget)` after confinement and preserved
     byte-for-byte across every kernel syscall;
   - Unmapped 4 KiB MMU guard page (`guardGap`);
   - `[ioBufStart, ioBufStart + ioBufArea)`: 64-byte `X4Mailbox` header followed by the
     dedicated kernel I/O data buffer `[ioDataStart, ioDataStart + bufSize)`.
2. **Single-source-of-truth `CallSpec` confinement (`allowed : List OpTag`)**:
   - Startup installs in strict order: `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` →
     `prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)` → `seccomp(SECCOMP_SET_MODE_FILTER, 0, &fprog)`
     using `CallSpec.seccompFilter (sessionAllowedCalls allowed)` (fail-closed exit `75`).
   - Post-confinement emits `CallSpec.emitBlock` **ONLY** for `t ∈ allowed` (plus `exit_group`);
     every disallowed operation slot jumps directly to `failDisallowed` (`exit_group 72`)
     with ZERO `0F 05` syscall bytes emitted for disallowed operations.
   - Every memory-writing syscall (`read`, `pread64`, `getdents64`, `getrandom`,
     `clock_gettime`, `statx`) writes strictly into the hardcoded `L.ioDataStart` buffer with
     explicit `count ≤ L.bufSize` validation and kernel-overrun refusal (`exit_group 73`),
     guaranteeing zero kernel writes into the persistent X4 heap region, mailbox, stack, or ELF.
3. **Independent certification (`SessionShell.writeChecked`, `SessionShell.Certified`)**:
   - Verifies `SessionLayout.check`, `Validate.writeFor` (ELF header, all `PT_LOAD` segments,
     optional `.rodata`, seccomp filter data, export call targets), `Driver.CanonicalOk` at
     every call site for arbitrary persistent heap memory bytes `init`, and independent byte
     decoding (`Shell.check_sound` → `Shell.Valid`).
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.SessionShell

open IxCC.Sys
open IxCC.Sys.Session
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec

/-! ## Mailbox Constants and X4 Session Memory Layout -/

/-- Size in bytes of the 8-word `X4Mailbox` header at `L.ioBufStart`. -/
def mailboxBytes : Nat := 64

/-- Byte offsets inside the 64-byte `X4Mailbox` header at `M = L.ioBufStart`:
- `+0`  (`mbBufSize`): buffer capacity `L.bufSize` (written once by shell at startup);
- `+8`  (`mbOpTag`)  : requested `opTagCode` (`0..11`) or `doneCode` (`12`);
- `+16` (`mbArg0`)   : arg 0 (`fd` / `dirfd` / `clk` / `len` / `status`);
- `+24` (`mbArg1`)   : arg 1 (`bufPtr` / `pathPtr` / `offset` / `flags`);
- `+32` (`mbArg2`)   : arg 2 (`count` / `flags` / `whence` / `mask`);
- `+40` (`mbArg3`)   : arg 3 (`mode` / `offset`);
- `+48` (`mbAnsTag`) : answer tag (`0 = init`, `1 = ok`, `2 = errno`);
- `+56` (`mbAnsVal`) : answer value (`argc`, non-negative return word, or positive `errno`). -/
def mbBufSize : Nat := 0
def mbOpTag : Nat := 8
def mbArg0 : Nat := 16
def mbArg1 : Nat := 24
def mbArg2 : Nat := 32
def mbArg3 : Nat := 40
def mbAnsTag : Nat := 48
def mbAnsVal : Nat := 56

/-- Memory layout for a certified X4 heap-state session executable:
three RW `PT_LOAD` segments separated by two unmapped 4 KiB MMU guard pages. -/
structure SessionLayout where
  stack : Nat := 65536
  region : Nat := 1048576
  bufSize : Nat := 65536
  deriving BEq, DecidableEq, Repr, Inhabited

namespace SessionLayout

/-- Page-aligned size of the stack + 256B scratch segment. -/
def stackArea (L : SessionLayout) : Nat := pageAlign (L.stack + scratch)

/-- Page-aligned size of the persistent X4 heap region segment. -/
def regionArea (L : SessionLayout) : Nat := pageAlign L.region

/-- Page-aligned size of the `X4Mailbox` + kernel I/O data buffer segment. -/
def ioBufArea (L : SessionLayout) : Nat := pageAlign (mailboxBytes + L.bufSize)

/-- Top of the compiled object's call stack (16-aligned; base of 256B shell scratch `C`). -/
def stackTop (L : SessionLayout) : Nat := dataBase + L.stackArea - scratch

/-- Top of the shell's own call stack (end of the stack `PT_LOAD` segment). -/
def shellTop (L : SessionLayout) : Nat := dataBase + L.stackArea

/-- Base address of the persistent X4 heap region (separated from stack by a 4 KiB guard page). -/
def regionStart (L : SessionLayout) : Nat := dataBase + L.stackArea + guardGap

/-- Base address of the `X4Mailbox` + I/O buffer segment (separated from heap by a 4 KiB guard page). -/
def ioBufStart (L : SessionLayout) : Nat := L.regionStart + L.regionArea + guardGap

/-- Base address of the kernel I/O data buffer (`ioBufStart + 64`, 64-byte aligned). -/
def ioDataStart (L : SessionLayout) : Nat := L.ioBufStart + mailboxBytes

/-- Stack budget passed to `cx_init` and stored at `regionStart + 16`. -/
def budget (L : SessionLayout) : Nat := L.stack - stackReserve

/-- Persistent heap window `[regionStart, regionStart + regionArea)` for `IxCC.Sys.Session.HeapRel`. -/
def heapWindow (L : SessionLayout) : HeapWindow :=
  { base := L.regionStart, size := L.regionArea }

/-- The three zero-filled RW `PT_LOAD` segments, separated by two unmapped 4 KiB guard pages. -/
def segments (L : SessionLayout) : List (Nat × Nat) :=
  [(dataBase, L.stackArea), (L.regionStart, L.regionArea), (L.ioBufStart, L.ioBufArea)]

/-- Admissibility check for `SessionLayout`:
- `stack` is a multiple of 16 and at least 8 KiB;
- `region` is at least 4 KiB (`cx_init` minimum);
- `bufSize` is at least 4 KiB (ample for `statx` 256B and `clock_gettime` 16B) and at most 16 MiB;
- total RW virtual footprint + two guard pages `≤ maxDataBytes` (`1 TiB`, all addresses `< 2^47`). -/
def check (L : SessionLayout) : Bool :=
  L.stack % 16 == 0 && decide (8192 ≤ L.stack) &&
    decide (4096 ≤ L.region) &&
    decide (4096 ≤ L.bufSize) && decide (L.bufSize ≤ 16 * 2 ^ 20) &&
    decide (L.stackArea + guardGap + L.regionArea + guardGap + L.ioBufArea ≤ maxDataBytes)

theorem default_check : ({} : SessionLayout).check = true := by decide

/-- Compact 64 KiB layout for fast unit and live tests. -/
def compact : SessionLayout :=
  { stack := 65536, region := 65536, bufSize := 4096 }

theorem compact_check : compact.check = true := by decide

/-- The `X86.Driver` contract realized at any call into the X4 object (`cx_init` or `step`)
for arbitrary persistent heap memory bytes `init`. -/
def driverAt (L : SessionLayout) (textOffset ret : Nat) (init : Word → UInt8)
    (flags : ByteEval.Flags) (other : GPR → Word) : Driver :=
  { base := UInt64.ofNat (fileBase + textOffset)
    region := UInt64.ofNat L.regionStart
    size := UInt64.ofNat L.region
    budget := UInt64.ofNat L.budget
    sp := UInt64.ofNat (L.stackTop - 8)
    ret := UInt64.ofNat ret
    init
    flags
    other }

private theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n :=
  UInt64.toNat_ofNat_of_lt' (by show n < 18446744073709551616; omega)

/-- Every checked `SessionLayout` satisfies `X86.Exe.segmentsOk`. -/
theorem segmentsOk_of_check (L : SessionLayout) (hL : L.check = true) :
    segmentsOk L.segments = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨_, hs⟩, hr⟩, hb⟩, _⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hsa_pos : 0 < L.stackArea := by simp only [stackArea, pageAlign, scratch]; omega
  have hra_pos : 0 < L.regionArea := by simp only [regionArea, pageAlign]; omega
  have hia_pos : 0 < L.ioBufArea := by simp only [ioBufArea, pageAlign, mailboxBytes]; omega
  have hsa_mod : L.stackArea % 0x1000 = 0 := by simp only [stackArea, pageAlign]; omega
  have hra_mod : L.regionArea % 0x1000 = 0 := by simp only [regionArea, pageAlign]; omega
  simp only [segments, segmentsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    regionStart, ioBufStart]
  refine ⟨⟨⟨by omega, hsa_pos⟩, by omega⟩, ⟨⟨by omega, hra_pos⟩, by omega⟩,
    ⟨by omega, hia_pos⟩, by omega⟩

/-- Every checked `SessionLayout` establishes ALL clauses of `X86.Driver.CanonicalOk`
at any call return address `ret` between `.text` and `dataBase`, for ANY persistent heap
memory `init` left by previous X4 session iterations. -/
theorem driverAt_canonicalOk (L : SessionLayout) (hL : L.check = true) {textOffset textSize ret : Nat}
    (hText : fileBase + textOffset + textSize ≤ ret) (hRet : ret < dataBase)
    (init : Word → UInt8) (flags : ByteEval.Flags) (other : GPR → Word) :
    (L.driverAt textOffset ret init flags other).CanonicalOk textSize := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨⟨h16, hs⟩, hr⟩, _⟩, _⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hf : fileBase = 4194304 := rfl
  have hg : guardGap = 4096 := rfl
  have hsc : scratch = 256 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hsa_lo : L.stack + scratch ≤ L.stackArea := by simp only [stackArea, pageAlign]; omega
  have hsa_hi : L.stackArea < L.stack + scratch + 4096 := by simp only [stackArea, pageAlign]; omega
  have hsa_16 : L.stackArea % 16 = 0 := by simp only [stackArea, pageAlign]; omega
  have hra_lo : L.region ≤ L.regionArea := by simp only [regionArea, pageAlign]; omega
  have hbase : (UInt64.ofNat (fileBase + textOffset)).toNat = fileBase + textOffset :=
    toNat_small (by omega)
  have hreg : (UInt64.ofNat L.regionStart).toNat = L.regionStart :=
    toNat_small (by simp only [regionStart]; omega)
  have hsize : (UInt64.ofNat L.region).toNat = L.region := toNat_small (by omega)
  have hbud : (UInt64.ofNat L.budget).toNat = L.budget :=
    toNat_small (by simp only [budget, stackReserve]; omega)
  have hsp : (UInt64.ofNat (L.stackTop - 8)).toNat = L.stackTop - 8 :=
    toNat_small (by simp only [stackTop]; omega)
  have hret : (UInt64.ofNat ret).toNat = ret := toNat_small (by omega)
  have hsub : (UInt64.ofNat ret - UInt64.ofNat (fileBase + textOffset)).toNat =
      ret - (fileBase + textOffset) := by
    rw [UInt64.toNat_sub_of_le]
    · rw [hret, hbase]
    · rw [UInt64.le_iff_toNat_le, hret, hbase]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [driverAt, hbase, hreg, hsize, hbud, hsp, hret, hsub] <;>
    (try simp only [regionStart, stackTop, budget, stackReserve]) <;>
    omega

end SessionLayout

/-! ## Confinement Envelopes and Read-Only Shell Data -/

/-- Decidable membership check in an `OpTag` allowlist. -/
def hasTag (allowed : List OpTag) (t : OpTag) : Bool :=
  allowed.any (· == t)

private theorem opTag_beq_iff (x t : OpTag) : (x == t) = true ↔ x = t := by
  cases x <;> cases t <;> decide

theorem hasTag_iff (allowed : List OpTag) (t : OpTag) :
    hasTag allowed t = true ↔ t ∈ allowed := by
  induction allowed with
  | nil => simp [hasTag]
  | cons x xs ih =>
      simp only [hasTag, List.any_cons, Bool.or_eq_true, opTag_beq_iff, List.mem_cons] at ih ⊢
      exact ⟨fun h => h.elim (fun heq => .inl heq.symm) (fun hxs => .inr (ih.1 hxs)),
             fun h => h.elim (fun heq => .inl heq.symm) (fun hxs => .inr (ih.2 hxs))⟩

/-- Standard stdio-only `OpTag` envelope (`{read, write, exitGroup}`). -/
def stdioTags : List OpTag := [.read, .write, .exitGroup]

/-- Standard file-reading `OpTag` envelope (`{read, write, openat, close, exitGroup}`). -/
def fileReadTags : List OpTag := [.read, .write, .openat, .close, .exitGroup]

/-- Full P0 `OpTag` envelope (all 12 P0 operations). -/
def allP0Tags : List OpTag := OpTag.all

/-- The startup `P0Call` procedures embedded prior to seccomp confinement. -/
def startupCalls : List P0Call :=
  [.rtSigaction, .prctl, .seccomp]

/-- Post-confinement `P0Call` allowlist installed in the seccomp BPF filter (always includes
`exit_group` so fail-closed termination works cleanly even if omitted from `allowed`). -/
def sessionAllowedCalls (allowed : List OpTag) : List P0Call :=
  .exitGroup :: allowed.map P0Call.ofOpTag

/-- All `P0Call` procedures that may be embedded in `sessionShell allowed`. -/
def sessionAllCalls (allowed : List OpTag) : List P0Call :=
  startupCalls ++ sessionAllowedCalls allowed

/-- Read-only shell data placed at absolute address `addr`:
1. Generated classic-BPF seccomp filter (`CallSpec.seccompFilter (sessionAllowedCalls allowed)`);
2. `struct sock_fprog` (`len`, 6 zero bytes, pointer to `addr`);
3. 32-byte `Startup.sigIgnActionBytes` (`struct kernel_sigaction` with `sa_handler = SIG_IGN`). -/
def sessionDataBytes (allowed : List OpTag) (addr : Nat) : ByteArray :=
  let calls := sessionAllowedCalls allowed
  let filt := seccompFilter calls
  let filtLen := (seccompBpf calls).length
  ⟨(filt ++ le16 filtLen ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++
    Startup.sigIgnActionBytes).toArray⟩

def sessionFprogAddr (allowed : List OpTag) (addr : Nat) : Nat :=
  addr + 8 * (seccompBpf (sessionAllowedCalls allowed)).length

def sessionSigIgnAddr (allowed : List OpTag) (addr : Nat) : Nat :=
  sessionFprogAddr allowed addr + 16

/-! ## Typed x86-64 X4 Session Shell Builders -/

section Builders

private def ins (i : X86.Instr) : Shell.Instr := .instr i
private def movI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def movR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.mov .w64 d (.reg s))
private def at_ (b : GPR) (disp : Nat := 0) : MemAddr :=
  { base := some b, index := none, scale := .one, displacement := UInt32.ofNat disp }
private def ld (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w64 d a)
private def st (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w64 a s)
private def andI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .and .w64 r (.imm (UInt32.ofNat v)))
private def subR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.alu .sub .w64 d (.reg s))
private def callBlk (b : Nat) : Shell.Instr := ins (.call (UInt32.ofNat b))
private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def cmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def ifNonzero (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne (UInt32.ofNat t) (UInt32.ofNat f)
private def jumpBlk (b : Nat) : Terminator := .jump (UInt32.ofNat b)
private def blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block :=
  { instructions := is, terminator := t }

/-- Linux x86-64 minimum negative `-errno` word (`-4095 = 2^64 - 4095`). -/
def errnoMinWord : Nat := 2 ^ 64 - 4095

end Builders

/-! Fixed block indices (`0..71`) for `sessionShell`. -/
namespace SB
def start := 0
def prctl := 1
def seccomp := 2
def initCall := 3
def initBack := 4
def sessionInit := 5
def loop := 6
def stepBack := 7
def saveState := 8
def chkWrite := 9
def chkOpenat := 10
def chkClose := 11
def chkLseek := 12
def chkPread64 := 13
def chkPwrite64 := 14
def chkStatx := 15
def chkGetdents64 := 16
def chkClock := 17
def chkGetrandom := 18
def chkExit := 19
def chkDone := 20
def dispRead := 21
def dispWrite := 22
def dispOpenat := 23
def dispClose := 24
def dispLseek := 25
def dispPread64 := 26
def dispPwrite64 := 27
def dispStatx := 28
def dispGetdents64 := 29
def dispClock := 30
def dispGetrandom := 31
def dispExit := 32
def doRead := 33
def doPread64 := 34
def doGetdents64 := 35
def doGetrandom := 36
def decodeBounded := 37
def decodeBoundedNonErr := 38
def decodeBoundedCheck := 39
def decodeUnbounded := 40
def decodeUnboundedNonErr := 41
def decodeRetOk := 42
def decodeRetErr := 43
def failStatus := 44
def failSt2 := 45
def failSt3 := 46
def failSt4 := 47
def failHeap := 48
def failStack := 49
def failNat := 50
def failTrap := 51
def failAbi := 52
def failDisallowed := 53
def failOverrun := 54
def failConfine := 55
def doneOk := 56
def sysRtSigaction := 57
def sysPrctl := 58
def sysSeccomp := 59
def sysRead := 60
def sysWrite := 61
def sysOpenat := 62
def sysClose := 63
def sysLseek := 64
def sysPread64 := 65
def sysPwrite64 := 66
def sysStatx := 67
def sysGetdents64 := 68
def sysClock := 69
def sysGetrandom := 70
def sysExit := 71
end SB

private def gatedEmit (allowed : List OpTag) (t : OpTag) : Shell.Block :=
  if hasTag allowed t then (p0Spec (P0Call.ofOpTag t)).emitBlock
  else blk #[] (jumpBlk SB.failDisallowed)

/-- **Certified X4 Heap-State Session Shell** parameterized by the reached `allowed : List OpTag`,
`L : SessionLayout`, compiled object step export `step`, and read-only shell data address
`dataAddr`.
- Calls `cx_init` **ONCE** after startup `rt_sigaction(SIGPIPE, SIG_IGN)` + `prctl` + `seccomp`.
- Re-passes persistent X4 heap state `state` (`[C + 0]`, passed in `rsi`, returned in `rdx`)
  on every iteration of `loop`.
- Emits `CallSpec.emitBlock` ONLY for `t ∈ allowed` (plus startup & `exit_group`). -/
def sessionShell (allowed : List OpTag) (L : SessionLayout) (step : String) (dataAddr : Nat) :
    Shell.Program :=
  let C := L.stackTop
  let M := L.ioBufStart
  let D := L.ioDataStart
  let fprog := sessionFprogAddr allowed dataAddr
  let sigIgn := sessionSigIgnAddr allowed dataAddr
  { blocks := #[
      -- 0 start: save argc -> [C+8], &argv[1] -> [C+16], bufSize -> [M+0], switch to shell stack, ignore SIGPIPE
      blk #[ld .r12 (at_ .rsp 0), ins (X86.Instr.lea .r13 (at_ .rsp 16)),
            movI .rsp L.shellTop,
            movI .r10 C, st (at_ .r10 8) .r12, st (at_ .r10 16) .r13,
            movI .r10 M, movI .rax L.bufSize, st (at_ .r10 mbBufSize) .rax,
            movI .rdi 13, movI .rsi sigIgn, movI .rdx 0, movI .rcx 8,
            callBlk SB.sysRtSigaction]
        (ifNonzero .rax SB.failConfine SB.prctl),
      -- 1 prctl: prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
      blk #[movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .rcx 0, movI .r8 0,
            callBlk SB.sysPrctl]
        (ifNonzero .rax SB.failConfine SB.seccomp),
      -- 2 seccomp: install generated CallSpec seccomp BPF filter
      blk #[movI .rdi 1, movI .rsi 0, movI .rdx fprog, callBlk SB.sysSeccomp]
        (ifNonzero .rax SB.failConfine SB.initCall),
      -- 3 initCall: store stack budget at region + 16, call cx_init ONCE for the entire session!
      blk #[movI .r14 L.regionStart, movI .rax L.budget, st (at_ .r14 16) .rax,
            movR .rdi .r14, movI .rsi L.region, movI .rdx L.budget,
            movI .rcx 0, movI .r8 0, movI .r9 0,
            movI .r11 C, movR .rsp .r11,
            .callExport initSymbol,
            movI .r11 C]
        (cmpR .rsp .r11 .ne SB.failAbi SB.initBack),
      -- 4 initBack: restore shell stack, check cx_init status == 0
      blk #[movI .r11 L.shellTop, movR .rsp .r11]
        (ifNonzero .rax SB.failStatus SB.sessionInit),
      -- 5 sessionInit: state := 0, mbAnsTag := 0 (init), mbAnsVal := argc
      blk #[movI .r10 C, movI .rax 0, st (at_ .r10 0) .rax,
            ld .rcx (at_ .r10 8),
            movI .r11 M, st (at_ .r11 mbAnsTag) .rax, st (at_ .r11 mbAnsVal) .rcx]
        (jumpBlk SB.loop),
      -- 6 loop: call step(region, state, mailbox, argc, &argv[1], 0)
      blk #[movI .r10 C,
            movI .rdi L.regionStart, ld .rsi (at_ .r10 0), movI .rdx M,
            ld .rcx (at_ .r10 8), ld .r8 (at_ .r10 16), movI .r9 0,
            movI .r11 C, movR .rsp .r11,
            .callExport step,
            movI .r11 C]
        (cmpR .rsp .r11 .ne SB.failAbi SB.stepBack),
      -- 7 stepBack: restore shell stack, check step status == 0
      blk #[movI .r11 L.shellTop, movR .rsp .r11]
        (ifNonzero .rax SB.failStatus SB.saveState),
      -- 8 saveState: persist returned nextState (rdx -> [C+0]), load opTag ([M+8]) & dispatch
      blk #[movI .r10 C, st (at_ .r10 0) .rdx,
            movI .r11 M, ld .rax (at_ .r11 mbOpTag)]
        (cmpI .rax 0 .eq SB.dispRead SB.chkWrite),
      -- 9..20 dispatch chain for opTag 1..12
      blk #[] (cmpI .rax 1 .eq SB.dispWrite SB.chkOpenat),
      blk #[] (cmpI .rax 2 .eq SB.dispOpenat SB.chkClose),
      blk #[] (cmpI .rax 3 .eq SB.dispClose SB.chkLseek),
      blk #[] (cmpI .rax 4 .eq SB.dispLseek SB.chkPread64),
      blk #[] (cmpI .rax 5 .eq SB.dispPread64 SB.chkPwrite64),
      blk #[] (cmpI .rax 6 .eq SB.dispPwrite64 SB.chkStatx),
      blk #[] (cmpI .rax 7 .eq SB.dispStatx SB.chkGetdents64),
      blk #[] (cmpI .rax 8 .eq SB.dispGetdents64 SB.chkClock),
      blk #[] (cmpI .rax 9 .eq SB.dispClock SB.chkGetrandom),
      blk #[] (cmpI .rax 10 .eq SB.dispGetrandom SB.chkExit),
      blk #[] (cmpI .rax 11 .eq SB.dispExit SB.chkDone),
      blk #[] (cmpI .rax 12 .eq SB.doneOk SB.failDisallowed),
      -- 21 dispRead (bounds check count <= L.bufSize)
      if hasTag allowed .read then
        blk #[movI .r10 M, ld .r12 (at_ .r10 mbArg2), movI .rcx L.bufSize]
          (cmpR .r12 .rcx .unsignedGt SB.failDisallowed SB.doRead)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 22 dispWrite
      if hasTag allowed .write then
        blk #[movI .r10 M, ld .rdi (at_ .r10 mbArg0), ld .rsi (at_ .r10 mbArg1),
              ld .rdx (at_ .r10 mbArg2), movR .r12 .rdx, callBlk SB.sysWrite]
          (jumpBlk SB.decodeBounded)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 23 dispOpenat
      if hasTag allowed .openat then
        blk #[movI .r10 M, ld .rdi (at_ .r10 mbArg0), ld .rsi (at_ .r10 mbArg1),
              ld .rdx (at_ .r10 mbArg2), ld .rcx (at_ .r10 mbArg3), callBlk SB.sysOpenat]
          (jumpBlk SB.decodeUnbounded)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 24 dispClose
      if hasTag allowed .close then
        blk #[movI .r10 M, ld .rdi (at_ .r10 mbArg0), callBlk SB.sysClose]
          (jumpBlk SB.decodeUnbounded)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 25 dispLseek
      if hasTag allowed .lseek then
        blk #[movI .r10 M, ld .rdi (at_ .r10 mbArg0), ld .rsi (at_ .r10 mbArg1),
              ld .rdx (at_ .r10 mbArg2), callBlk SB.sysLseek]
          (jumpBlk SB.decodeUnbounded)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 26 dispPread64 (bounds check count <= L.bufSize)
      if hasTag allowed .pread64 then
        blk #[movI .r10 M, ld .r12 (at_ .r10 mbArg2), movI .rcx L.bufSize]
          (cmpR .r12 .rcx .unsignedGt SB.failDisallowed SB.doPread64)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 27 dispPwrite64
      if hasTag allowed .pwrite64 then
        blk #[movI .r10 M, ld .rdi (at_ .r10 mbArg0), ld .rsi (at_ .r10 mbArg1),
              ld .rdx (at_ .r10 mbArg2), ld .rcx (at_ .r10 mbArg3), movR .r12 .rdx,
              callBlk SB.sysPwrite64]
          (jumpBlk SB.decodeBounded)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 28 dispStatx (hardcoded output buffer D = L.ioDataStart, 256 bytes <= L.bufSize)
      if hasTag allowed .statx then
        blk #[movI .r10 M, ld .rdi (at_ .r10 mbArg0), ld .rsi (at_ .r10 mbArg1),
              ld .rdx (at_ .r10 mbArg2), ld .rcx (at_ .r10 mbArg3), movI .r8 D,
              callBlk SB.sysStatx]
          (jumpBlk SB.decodeUnbounded)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 29 dispGetdents64 (bounds check count <= L.bufSize)
      if hasTag allowed .getdents64 then
        blk #[movI .r10 M, ld .r12 (at_ .r10 mbArg2), movI .rcx L.bufSize]
          (cmpR .r12 .rcx .unsignedGt SB.failDisallowed SB.doGetdents64)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 30 dispClock (hardcoded output buffer D = L.ioDataStart, 16 bytes <= L.bufSize)
      if hasTag allowed .clockGettime then
        blk #[movI .r10 M, ld .rdi (at_ .r10 mbArg0), movI .rsi D, callBlk SB.sysClock]
          (jumpBlk SB.decodeUnbounded)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 31 dispGetrandom (bounds check len <= L.bufSize)
      if hasTag allowed .getrandom then
        blk #[movI .r10 M, ld .r12 (at_ .r10 mbArg0), movI .rcx L.bufSize]
          (cmpR .r12 .rcx .unsignedGt SB.failDisallowed SB.doGetrandom)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 32 dispExit
      if hasTag allowed .exitGroup then
        blk #[movI .r10 M, ld .rdi (at_ .r10 mbArg0), andI .rdi 255]
          (jumpBlk SB.sysExit)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 33..36 buffer-checked kernel-output syscall invocations (ALWAYS target D = L.ioDataStart)
      if hasTag allowed .read then
        blk #[movI .r10 M, ld .rdi (at_ .r10 mbArg0), movI .rsi D, movR .rdx .r12,
              callBlk SB.sysRead]
          (jumpBlk SB.decodeBounded)
      else blk #[] (jumpBlk SB.failDisallowed),
      if hasTag allowed .pread64 then
        blk #[movI .r10 M, ld .rdi (at_ .r10 mbArg0), movI .rsi D, movR .rdx .r12,
              ld .rcx (at_ .r10 mbArg3), callBlk SB.sysPread64]
          (jumpBlk SB.decodeBounded)
      else blk #[] (jumpBlk SB.failDisallowed),
      if hasTag allowed .getdents64 then
        blk #[movI .r10 M, ld .rdi (at_ .r10 mbArg0), movI .rsi D, movR .rdx .r12,
              callBlk SB.sysGetdents64]
          (jumpBlk SB.decodeBounded)
      else blk #[] (jumpBlk SB.failDisallowed),
      if hasTag allowed .getrandom then
        blk #[movI .r10 M, movI .rdi D, movR .rsi .r12, ld .rdx (at_ .r10 mbArg1),
              callBlk SB.sysGetrandom]
          (jumpBlk SB.decodeBounded)
      else blk #[] (jumpBlk SB.failDisallowed),
      -- 37 decodeBounded: check rax in [-4095, -1] (errno) vs non-negative <= r12
      blk #[movI .rcx errnoMinWord]
        (cmpR .rax .rcx .unsignedGe SB.decodeRetErr SB.decodeBoundedNonErr),
      -- 38 decodeBoundedNonErr: reject negative words outside [-4095, -1]
      blk #[] (cmpI .rax 0 .signedLt SB.failOverrun SB.decodeBoundedCheck),
      -- 39 decodeBoundedCheck: reject kernel overrun rax > r12
      blk #[] (cmpR .rax .r12 .unsignedGt SB.failOverrun SB.decodeRetOk),
      -- 40 decodeUnbounded: check rax in [-4095, -1] (errno) vs non-negative
      blk #[movI .rcx errnoMinWord]
        (cmpR .rax .rcx .unsignedGe SB.decodeRetErr SB.decodeUnboundedNonErr),
      -- 41 decodeUnboundedNonErr: reject negative words outside [-4095, -1]
      blk #[] (cmpI .rax 0 .signedLt SB.failOverrun SB.decodeRetOk),
      -- 42 decodeRetOk: mbAnsTag := 1 (ok), mbAnsVal := rax -> loop
      blk #[movI .r10 M, movI .rcx ansTagOk, st (at_ .r10 mbAnsTag) .rcx,
            st (at_ .r10 mbAnsVal) .rax]
        (jumpBlk SB.loop),
      -- 43 decodeRetErr: rcx := 0 - rax (positive errno), mbAnsTag := 2 (err), mbAnsVal := rcx -> loop
      blk #[movI .rcx 0, subR .rcx .rax,
            movI .r10 M, movI .rdx ansTagErr, st (at_ .r10 mbAnsTag) .rdx,
            st (at_ .r10 mbAnsVal) .rcx]
        (jumpBlk SB.loop),
      -- 44..56 fail-closed status mapping and clean exit
      blk #[] (cmpI .rax 1 .eq SB.failHeap SB.failSt2),
      blk #[] (cmpI .rax 2 .eq SB.failStack SB.failSt3),
      blk #[] (cmpI .rax 3 .eq SB.failNat SB.failSt4),
      blk #[] (cmpI .rax 4 .eq SB.failTrap SB.failAbi),
      blk #[movI .rdi 65] (jumpBlk SB.sysExit),
      blk #[movI .rdi 66] (jumpBlk SB.sysExit),
      blk #[movI .rdi 67] (jumpBlk SB.sysExit),
      blk #[movI .rdi 68] (jumpBlk SB.sysExit),
      blk #[movI .rdi statusAbi] (jumpBlk SB.sysExit),
      blk #[movI .rdi statusDisallowed] (jumpBlk SB.sysExit),
      blk #[movI .rdi statusKernelOverrun] (jumpBlk SB.sysExit),
      blk #[movI .rdi statusConfine] (jumpBlk SB.sysExit),
      blk #[movI .rdi 0] (jumpBlk SB.sysExit),
      -- 57..59 startup confinement syscall procedure blocks (CallSpec)
      (p0Spec .rtSigaction).emitBlock,
      (p0Spec .prctl).emitBlock,
      (p0Spec .seccomp).emitBlock,
      -- 60..70 gated P0 syscall procedure blocks (CallSpec; ZERO .syscall bytes if disallowed!)
      gatedEmit allowed .read,
      gatedEmit allowed .write,
      gatedEmit allowed .openat,
      gatedEmit allowed .close,
      gatedEmit allowed .lseek,
      gatedEmit allowed .pread64,
      gatedEmit allowed .pwrite64,
      gatedEmit allowed .statx,
      gatedEmit allowed .getdents64,
      gatedEmit allowed .clockGettime,
      gatedEmit allowed .getrandom,
      -- 71 sysExit: always emitted for fail-closed termination
      (p0Spec .exitGroup).emitBlock SB.sysExit
    ] }

theorem sessionShell_stdio_valid :
    (sessionShell stdioTags {} "cx_step" fileBase).valid = true := by
  decide +kernel

theorem sessionShell_files_valid :
    (sessionShell fileReadTags {} "cx_step" fileBase).valid = true := by
  decide +kernel

theorem sessionShell_allP0_valid :
    (sessionShell allP0Tags {} "cx_step" fileBase).valid = true := by
  decide +kernel

/-! ## Static AST Syscall-Block Confinement -/

/-- Whether a `Shell.Block` contains any `.syscall` (`0F 05`) instruction. -/
def blockHasSyscall (b : Shell.Block) : Bool :=
  b.instructions.any fun
    | .syscall => true
    | _ => false

/-- Block `b` is literally `(p0Spec c).emitBlock` (with `SB.sysExit` self-loop for `exit_group`). -/
def isEmitOf (c : P0Call) (b : Shell.Block) : Prop :=
  b = (p0Spec c).emitBlock (if c == .exitGroup then SB.sysExit else 0)

private theorem toArray_toList {α : Type} (xs : List α) : xs.toArray.toList = xs := rfl

private theorem gatedEmit_syscall_confined (allowed : List OpTag) (t : OpTag)
    (hne : t ≠ .exitGroup)
    (hsys : blockHasSyscall (gatedEmit allowed t) = true) :
    ∃ c ∈ sessionAllCalls allowed, isEmitOf c (gatedEmit allowed t) := by
  unfold gatedEmit at hsys ⊢
  cases ht : hasTag allowed t with
  | false =>
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hsys
      simp [blockHasSyscall, blk] at hsys
  | true =>
      have hmem : t ∈ allowed := (hasTag_iff allowed t).1 ht
      have hcall : P0Call.ofOpTag t ∈ sessionAllCalls allowed := by
        simp only [sessionAllCalls, sessionAllowedCalls, List.mem_append, List.mem_cons, List.mem_map]
        exact .inr (.inr ⟨t, hmem, rfl⟩)
      refine ⟨P0Call.ofOpTag t, hcall, ?_⟩
      simp only [↓reduceIte, isEmitOf]
      cases t with
      | exitGroup => exact absurd rfl hne
      | read | write | openat | close | lseek | pread64 | pwrite64 | statx
      | getdents64 | clockGettime | getrandom => rfl

private theorem ite_blockHasSyscall_false (c : Bool) (b₁ b₂ : Shell.Block)
    (h₁ : blockHasSyscall b₁ = false) (h₂ : blockHasSyscall b₂ = false) :
    blockHasSyscall (if c then b₁ else b₂) = false := by
  cases c <;> assumption

/-- **Universal static AST syscall-block confinement for `sessionShell`**:
for ANY `allowed : List OpTag`, ANY `L : SessionLayout`, ANY `step : String`, and ANY
`dataAddr : Nat`, EVERY block in `(sessionShell allowed L step dataAddr).blocks` containing
a `.syscall` instruction (`0F 05`) is literally `(p0Spec c).emitBlock` for some
`c ∈ sessionAllCalls allowed` (zero stray syscalls; zero disallowed syscall opcodes). -/
theorem sessionShell_syscall_blocks_confined (allowed : List OpTag) (L : SessionLayout)
    (step : String) (dataAddr : Nat) {b : Shell.Block}
    (hb : b ∈ (sessionShell allowed L step dataAddr).blocks.toList)
    (hsys : blockHasSyscall b = true) :
    ∃ c ∈ sessionAllCalls allowed, isEmitOf c b := by
  simp only [sessionShell, toArray_toList, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  all_goals try (
    rw [ite_blockHasSyscall_false _ _ _
      (by simp [blockHasSyscall, blk, ins, movI, movR, ld, andI, callBlk])
      (by simp [blockHasSyscall, blk])] at hsys
    cases hsys)
  all_goals try (simp [blockHasSyscall, blk, ins, movI, movR, ld, st, subR, callBlk] at hsys; done)
  · exact ⟨.rtSigaction, by simp [sessionAllCalls, startupCalls], rfl⟩
  · exact ⟨.prctl, by simp [sessionAllCalls, startupCalls], rfl⟩
  · exact ⟨.seccomp, by simp [sessionAllCalls, startupCalls], rfl⟩
  · exact gatedEmit_syscall_confined allowed .read (by decide) hsys
  · exact gatedEmit_syscall_confined allowed .write (by decide) hsys
  · exact gatedEmit_syscall_confined allowed .openat (by decide) hsys
  · exact gatedEmit_syscall_confined allowed .close (by decide) hsys
  · exact gatedEmit_syscall_confined allowed .lseek (by decide) hsys
  · exact gatedEmit_syscall_confined allowed .pread64 (by decide) hsys
  · exact gatedEmit_syscall_confined allowed .pwrite64 (by decide) hsys
  · exact gatedEmit_syscall_confined allowed .statx (by decide) hsys
  · exact gatedEmit_syscall_confined allowed .getdents64 (by decide) hsys
  · exact gatedEmit_syscall_confined allowed .clockGettime (by decide) hsys
  · exact gatedEmit_syscall_confined allowed .getrandom (by decide) hsys
  · exact ⟨.exitGroup, by simp [sessionAllCalls, sessionAllowedCalls], rfl⟩

/-! ## Standalone ELF64 Frame & Certified Emitter -/

/-- `Write.Frame` for a certified X4 heap-state session executable. -/
def frame (allowed : List OpTag) (L : SessionLayout) (step : String) : Frame where
  data := sessionDataBytes allowed
  code := sessionShell allowed L step
  exports := [initSymbol, step]
  segments := L.segments

/-- Input specification for building a certified X4 heap-state session executable. -/
structure SessionInput where
  object : ByteArray
  step : String := "cx_step"
  allowed : List OpTag
  layout : SessionLayout := {}
  deriving Inhabited

/-- A certified standalone X4 heap-state session ELF64 executable:
- ELF64 structure, 3 RW `PT_LOAD` segments (+ optional `.rodata`), seccomp filter bytes,
  and export call targets verified by `X86.Exe.writeFor`;
- Layout verified by `SessionLayout.check` (giving `segmentsOk` & unmapped 4 KiB guard pages);
- `X86.Driver.CanonicalOk` proved at EVERY export call site (`cx_init` and `step`) for
  arbitrary persistent heap memory bytes `init`;
- Independent byte-decoder verification of every x86-64 shell instruction, branch target,
  export call, and `0F 05` syscall site (`Shell.check_sound` → `Shell.Valid`). -/
structure Certified (inp : SessionInput) where
  checked : Checked (frame inp.allowed inp.layout inp.step) inp.object
  layoutOk : inp.layout.check = true
  contract : ∀ c ∈ checked.plan.calls,
    ∀ (init : Word → UInt8) (flags : ByteEval.Flags) (other : GPR → Word),
      (inp.layout.driverAt checked.plan.placement.textOffset c.ret init flags other).CanonicalOk
        checked.plan.placement.textSize
  shell : Shell.Valid
    (sessionShell inp.allowed inp.layout inp.step (fileBase + checked.plan.placement.dataOffset))
    checked.bytes checked.plan.placement.shellOffset
    (exportAt inp.object checked.plan.placement)

/-- Build and formally certify a standalone X4 heap-state session Linux x86-64 ELF64 binary. -/
def writeChecked (inp : SessionInput) : Except Error (Certified inp) :=
  if hL : inp.layout.check = true then
    if !inp.step.isEmpty then
      match writeFor (frame inp.allowed inp.layout inp.step) inp.object with
      | .error e => .error e
      | .ok c =>
          if hc : ∀ x ∈ c.plan.calls,
              fileBase + c.plan.placement.textOffset + c.plan.placement.textSize ≤ x.ret ∧
              x.ret < dataBase then
            if hs : shellOk (frame inp.allowed inp.layout inp.step) inp.object c.plan c.bytes = true then
              .ok {
                checked := c
                layoutOk := hL
                contract := fun x hm init flags other =>
                  inp.layout.driverAt_canonicalOk hL (hc x hm).1 (hc x hm).2 init flags other
                shell := Shell.check_sound hs
              }
            else .error .invalidExecutable
          else .error .contract
    else .error (.missingExport inp.step)
  else .error .layout

end IxCC.X86.Exe.SessionShell
