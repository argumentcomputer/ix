import IxCC.Sys.Thread.Syscall
import IxCC.X86.Exe.Validate

/-!
# Certified Zero-Libc Multi-Core x86-64 `ThreadShell` ELF64 Builder (`IxCC.X86.Exe.ThreadShell`)

Emits standalone, zero-libc, zero-pthreads, seccomp-confined Linux x86-64 ELF64 executables
that execute ANY compiled IxCC worker `.o` (`cx_init` + `cx_<root>` with signature
`worker (nThreads tid : Nat) (arg1 ... argk : Nat) : Nat`, `2 ≤ arity ≤ 5`) in parallel
across `N` OS threads (`1 ≤ N ≤ maxThreads`) under the C1/C2 shared-nothing fork-join model:

1. **Strictly disjoint memory layout (`ThreadLayout`)**:
   - `ctrlBase = dataBase` (`0x1000_0000`): 4 KiB RW control page holding the read-only-after-init
     launch header (`[0..64)`: `nThreads`, `arg1..arg3`) plus 64-byte cache-line-aligned
     per-thread slots `slot(i) = ctrlBase + 64 + 64 * i` (`tidSlot`, `statusSlot`, `resultSlot` —
     zero false sharing across cores).
   - Followed by a 4 KiB unmapped guard page, then `maxThreads` uniform-stride worker slices:
     each thread `i` gets its own page-aligned `(stack_i, 4 KiB guard, heap_i, 4 KiB guard)`.
   - Shared `.text` (`PF_R|PF_X`) and optional `.rodata` (`PF_R` at `rodataBase = 0x0800_0000`)
     are strictly read-only.
   - Anonymous zero-filled `PT_LOAD` segments are lazily demand-paged by Linux, so unused slices
     and untouched heap pages consume 0 bytes of physical RSS.
2. **Minimal 5-syscall post-confinement runtime (`IxCC.Sys.Thread.Syscall`)**:
   - Startup confines the process via `prctl(PR_SET_NO_NEW_PRIVS, 1)` +
     `seccomp(SECCOMP_SET_MODE_FILTER, 0, &fprog)` with `threadSeccompFilter` BEFORE parsing
     arguments or spawning threads; every worker inherits `NoNewPrivs` and the exact same filter.
   - Parent parses `<nThreads> [arg1 ... argk]` from `argv[1..]`, spawns `N - 1` workers via
     raw `clone(0x00210F00, shellTop(i), 0, &tidSlot[i], 0)` (zero `clone`/`futex` when `N = 1`!),
     executes slice `0` directly on the parent thread, joins workers `1..N-1` via
     `futex(&tidSlot[i], FUTEX_WAIT, val, NULL, NULL, 0)` synchronized with kernel
     `CLONE_CHILD_CLEARTID` zero-and-wake on worker `exit(0)`, reduces `results[0..N-1]`
     (`ReduceOp.sum` or `ReduceOp.xor`), prints the decimal result to `stdout`, and terminates
     via `exit_group(0)`.
3. **Zero changes to IxCC compiler passes**:
   - Every worker initializes its own isolated `cx_init` heap and runs standard non-atomic RC
     at 100% single-thread IxCC speed with zero locks and zero atomic refcounts.
   - Connects directly to `IxCC.X86.Exe.Thread.Proof` (`layout_disjoint`,
     `threadDriver_canonicalOk`, `threadShell_syscall_blocks_confined`, `ByteEval` simulation,
     and `IxCC.Sys.Thread.ParSystem.forkJoin_eq_seq`).
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.ThreadShell

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.Sys.Thread.Syscall

/-! ## Reduction Operator & Multi-Thread Memory Layout -/

/-- Wrapping 64-bit reduction applied across per-thread `Nat` outputs `results[0..nThreads-1]`. -/
inductive ReduceOp where
  | sum
  | xor
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Maximum supported thread slots in one `ThreadLayout` (fits in 1–2 control pages and
well under Linux's `PT_LOAD` program-header limit). -/
def maxSupportedThreads : Nat := 64

/-- Cache-line-aligned (64-byte) stride of each per-thread control slot (`tidSlot`,
`statusSlot`, `resultSlot`), eliminating cross-core false sharing. -/
def slotStride : Nat := 64

/-- Base address of the RW control segment (`dataBase = 0x1000_0000`). -/
def ctrlBase : Nat := dataBase

/-- Base address of the per-thread slot array (`ctrlBase + 64`, after the 64-byte immutable
launch-argument header). -/
def slotBase : Nat := ctrlBase + 64

/-- Multi-thread disjoint memory layout parameters.
Default: 24 threads × (8 MiB stack + 512 MiB heap) = ~12.2 GiB virtual, 0 RSS for untouched pages. -/
structure ThreadLayout where
  maxThreads : Nat := 24
  stack : Nat := 8 * 2 ^ 20
  region : Nat := 512 * 2 ^ 20
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ThreadLayout

/-- Page-aligned size of the control segment (`[ctrlBase, ctrlBase + ctrlArea)`). -/
def ctrlArea (L : ThreadLayout) : Nat :=
  pageAlign (64 + L.maxThreads * slotStride)

/-- Base address of per-thread slot `i` (`tidSlot` at `+0`, `statusSlot` at `+8`, `resultSlot` at `+16`). -/
def slotAddr (i : Nat) : Nat :=
  slotBase + i * slotStride

/-- Base address of worker slice `0` (separated from the control segment by a 4 KiB guard page). -/
def slicesBase (L : ThreadLayout) : Nat :=
  ctrlBase + L.ctrlArea + guardGap

/-- Page-aligned size of each worker's stack segment (program stack + 256-byte shell scratch). -/
def stackArea (L : ThreadLayout) : Nat :=
  pageAlign (L.stack + scratch)

/-- Page-aligned size of each worker's heap region segment. -/
def regionArea (L : ThreadLayout) : Nat :=
  pageAlign L.region

/-- Uniform virtual-address stride between adjacent worker slices (includes two 4 KiB guard pages:
one between stack and heap, and one between heap and the next slice's stack). -/
def sliceStride (L : ThreadLayout) : Nat :=
  L.stackArea + guardGap + L.regionArea + guardGap

/-- Start address of worker `i`'s stack segment (`4 KiB`-aligned). -/
def stackStart (L : ThreadLayout) (i : Nat) : Nat :=
  L.slicesBase + i * L.sliceStride

/-- Top of worker `i`'s program call stack (`16`-aligned; base of worker `i`'s 256-byte scratch). -/
def stackTop (L : ThreadLayout) (i : Nat) : Nat :=
  L.stackStart i + L.stackArea - scratch

/-- Top of worker `i`'s shell stack (`16`-aligned; passed as `child_stack` to `clone(2)`). -/
def shellTop (L : ThreadLayout) (i : Nat) : Nat :=
  L.stackStart i + L.stackArea

/-- Start address of worker `i`'s heap region (`4 KiB`-aligned, separated from stack by `guardGap`). -/
def regionStart (L : ThreadLayout) (i : Nat) : Nat :=
  L.stackStart i + L.stackArea + guardGap

/-- Stack budget passed to `cx_init` and stored at `regionStart i + 16`. -/
def budget (L : ThreadLayout) : Nat :=
  L.stack - stackReserve

/-- Zero-filled RW `PT_LOAD` segments:
1. `(ctrlBase, L.ctrlArea)` — control header + cache-line-aligned per-thread slots;
2. *(4 KiB unmapped guard page)*;
3. `(L.slicesBase, L.maxThreads * L.sliceStride)` — demand-paged backing for all `maxThreads`
   strictly disjoint `(stack_i, region_i)` worker slices (5 program headers total, well within
   `Exe.Read.parse`'s 16-header cap and 0 bytes RSS for untouched pages/slices). -/
def segments (L : ThreadLayout) : List (Nat × Nat) :=
  [(ctrlBase, L.ctrlArea), (L.slicesBase, L.maxThreads * L.sliceStride)]

/-- Admissibility check for `ThreadLayout`:
- `1 ≤ maxThreads ≤ 64`
- `stack` is a multiple of 16 and at least 8 KiB
- `region` is at least 4 KiB (`cx_init` minimum)
- total RW virtual footprint `≤ maxDataBytes` (`1 TiB`, keeping all addresses `< 2^47`). -/
def check (L : ThreadLayout) : Bool :=
  decide (1 ≤ L.maxThreads) && decide (L.maxThreads ≤ maxSupportedThreads) &&
  L.stack % 16 == 0 && decide (8192 ≤ L.stack) &&
  decide (4096 ≤ L.region) &&
  decide (L.ctrlArea + guardGap + L.maxThreads * L.sliceStride ≤ maxDataBytes)

theorem default_check : ({} : ThreadLayout).check = true := by decide

/-- Compact test layout (16 threads × (64 KiB stack + 64 KiB heap)) for fast unit tests. -/
def compact : ThreadLayout :=
  { maxThreads := 16, stack := 65536, region := 65536 }

theorem compact_check : compact.check = true := by decide

/-- The `X86.Driver` contract realized for worker thread `i` at return address `ret`. -/
def driverAt (L : ThreadLayout) (i textOffset ret : Nat) (init : Word → UInt8)
    (flags : ByteEval.Flags) (other : GPR → Word) : Driver where
  base := UInt64.ofNat (fileBase + textOffset)
  region := UInt64.ofNat (L.regionStart i)
  size := UInt64.ofNat L.region
  budget := UInt64.ofNat L.budget
  sp := UInt64.ofNat (L.stackTop i - 8)
  ret := UInt64.ofNat ret
  init
  flags
  other

def driver (L : ThreadLayout) (i textOffset ret : Nat) : Driver :=
  L.driverAt i textOffset ret (fun _ => 0) {} (fun _ => 0)

end ThreadLayout

/-! ## Read-Only Data (Seccomp Filter, `sock_fprog`, Error Messages) -/

/-- Diagnostics written to `stderr` on fail-closed exit. -/
inductive ThreadMessage where
  | count | numeral | threads | heap | stack | natOverflow | trap | abi | notValue
  | confine | cloneErr | futexErr
  deriving BEq, DecidableEq, Repr, Inhabited

def ThreadMessage.all : List ThreadMessage :=
  [.count, .numeral, .threads, .heap, .stack, .natOverflow, .trap, .abi, .notValue,
   .confine, .cloneErr, .futexErr]

def ThreadMessage.text (arity : Nat) : ThreadMessage → String
  | .count =>
      let nArgs := arity - 1
      s!"ixcc-mt: expected {nArgs} arguments (<nThreads> plus {nArgs - 1} worker args)\n"
  | .numeral => "ixcc-mt: an argument is not a decimal natural number\n"
  | .threads => "ixcc-mt: thread count out of range (must be 1..maxThreads)\n"
  | .heap => "ixcc-mt: worker heap exhausted\n"
  | .stack => "ixcc-mt: worker stack exhausted\n"
  | .natOverflow => "ixcc-mt: natOverflow (a natural number reached 2^63)\n"
  | .trap => "ixcc-mt: worker trap\n"
  | .abi => "ixcc-mt: worker returned in breach of the calling convention\n"
  | .notValue => "ixcc-mt: worker result is not a Nat value\n"
  | .confine => "ixcc-mt: cannot confine process with seccomp\n"
  | .cloneErr => "ixcc-mt: clone(2) failed\n"
  | .futexErr => "ixcc-mt: futex(2) failed\n"

def ThreadMessage.status : ThreadMessage → Nat
  | .count => 2
  | .numeral => 3
  | .threads => 4
  | .heap => 65
  | .stack => 66
  | .natOverflow => 67
  | .trap => 68
  | .abi => 70
  | .notValue => 71
  | .confine => 75
  | .cloneErr => 76
  | .futexErr => 77

/-- Read-only shell data placed at absolute address `addr`:
1. 24-instruction argument-checking classic-BPF filter (`threadSeccompFilter`, 192 bytes);
2. `struct sock_fprog` (`len = 24`, 6 zero bytes, `le64 addr`, 16 bytes);
3. Error diagnostic strings (`ThreadMessage.all`). -/
def threadDataBytes (arity addr : Nat) : ByteArray :=
  ⟨(threadSeccompFilter ++ le16 threadSeccompBpf.length ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++
    (ThreadMessage.all.flatMap fun (m : ThreadMessage) => (m.text arity).toUTF8.toList)).toArray⟩

def threadFprogAddr (addr : Nat) : Nat :=
  addr + 8 * threadSeccompBpf.length

def threadMessageAt (arity addr : Nat) (m : ThreadMessage) : Nat × Nat :=
  let before := ThreadMessage.all.takeWhile (· != m)
  (threadFprogAddr addr + 16 +
    (before.map fun (m' : ThreadMessage) => (m'.text arity).utf8ByteSize).sum,
   (m.text arity).utf8ByteSize)

/-! ## Shell Specification & Typed x86-64 Code Builders -/

/-- Specification for one certified multi-core `ThreadShell` executable. -/
structure ThreadSpec where
  /-- Worker arity (`2 ≤ arity ≤ 5`): `(nThreads, tid, arg1, ..., arg_{arity-2})`. -/
  arity : Nat
  /-- Exported worker symbol (`cx_<root>`). -/
  root : String
  /-- Reduction across `results[0..nThreads-1]`. -/
  reduce : ReduceOp := .sum
  /-- Multi-thread disjoint memory layout. -/
  layout : ThreadLayout := {}
  /-- Absolute virtual address of `threadDataBytes`. -/
  data : Nat
  deriving Inhabited

section Builders

private def ins (i : X86.Instr) : Shell.Instr := .instr i
private def movI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def movR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.mov .w64 d (.reg s))
private def addr (b : GPR) (disp : Nat := 0) (index : Option IndexReg := none)
    (scale : Scale := .one) : MemAddr :=
  { base := some b, index, scale, displacement := UInt32.ofNat disp }
private def ld (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w64 d a)
private def ld32 (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w32 d a)
private def ld8 (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w8 d a)
private def st (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w64 a s)
private def st8 (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w8 a s)
private def addI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .add .w64 r (.imm (UInt32.ofNat v)))
private def subI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .sub .w64 r (.imm (UInt32.ofNat v)))
private def addR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .add .w64 d (.reg s))
private def subR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .sub .w64 d (.reg s))
private def xorR (d s : GPR) : Shell.Instr := ins (X86.Instr.alu .xor .w64 d (.reg s))
private def imulR (d s : GPR) : Shell.Instr := ins (X86.Instr.imul .w64 d s)
private def shlI (r : GPR) (n : Nat) : Shell.Instr :=
  ins (.op { mn := .shl, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def shrI (r : GPR) (n : Nat) : Shell.Instr :=
  ins (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat n)])
private def callBlk (b : Nat) : Shell.Instr := ins (.call (UInt32.ofNat b))
private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def cmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def ifNonzero (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne
    (UInt32.ofNat t) (UInt32.ofNat f)
private def jump (b : Nat) : Terminator := .jump (UInt32.ofNat b)
private def blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block :=
  { instructions := is, terminator := t }

end Builders

/-! ## Block Numbers for `threadShell` -/

namespace TB
def start := 0
def seccomp := 1
def args := 2
def loopInit := 3
def loopHead := 4
def parseArg := 5
def parseErr := 6
def storeArg := 7
def checkThreads := 8
def checkThreadsHi := 9
def spawnInit := 10
def spawnHead := 11
def spawnOne := 12
def spawnCheck := 13
def spawnNext := 14
def parentEntry := 15
def workerRun := 16
def workerInitBack := 17
def workerCallRoot := 18
def workerRootBack := 19
def workerResult := 20
def workerStore := 21
def workerAbiErr := 22
def workerStatusErr := 23
def workerNotVal := 24
def workerDone := 25
def threadExit := 26
def joinInit := 27
def joinHead := 28
def joinSlot := 29
def joinWait := 30
def joinFutex := 31
def joinFutexEagain := 32
def joinFutexEintr := 33
def joinNext := 34
def reduceInit := 35
def reduceHead := 36
def reduceStep := 37
def reduceCombine := 38
def render := 39
def digit := 40
def output := 41
def exitGroup := 42
def write := 43
def writeSys := 44
def writeAdv := 45
def writeStep := 46
def writeRet := 47
def writeErr := 48
def parse := 49
def parseLoop := 50
def parseDigit := 51
def parseMul := 52
def parseOvf1 := 53
def parseAdd := 54
def parseOvf2 := 55
def parseNext := 56
def parseDone := 57
def parseBad := 58
def fail := 59
def fail2 := 60
def fail3 := 61
def fail4 := 62
def fail70 := 63
def fail71 := 64
def report := 65
def message (m : ThreadMessage) : Nat := 66 + (ThreadMessage.all.takeWhile (· != m)).length
end TB

private def messageBlock (s : ThreadSpec) (m : ThreadMessage) : Shell.Block :=
  let (a, n) := threadMessageAt s.arity s.data m
  blk #[movI .rsi a, movI .rdx n, movI .r15 m.status] (jump TB.report)

/-- Public instruction array of `TB.joinSlot` (`blocks[29]`): computes cache-line-aligned
`rbp := (r12 <<< 6) + slotBase` (`= slotAddr r12`). -/
def joinSlotInstrs : Array Shell.Instr :=
  #[movR .rbp .r12, shlI .rbp 6, movI .rcx slotBase, addR .rbp .rcx]

/-- Public instruction array of `TB.reduceCombine` (`blocks[38]`): loads `rdx := [rbp + 16]`,
combines into `r15` via `op`, and increments `r12`. -/
def reduceCombineInstrs (op : ReduceOp) : Array Shell.Instr :=
  let reduceInstr : Shell.Instr :=
    match op with
    | .sum => addR .r15 .rdx
    | .xor => xorR .r15 .rdx
  #[ld .rdx (addr .rbp 16), reduceInstr, addI .r12 1]

/-- **Certified multi-core C1/C2 `ThreadShell` program**:
- Startup: `prctl(PR_SET_NO_NEW_PRIVS, 1)` + `seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog)`
  (inherited by all worker threads).
- Parses `<nThreads>` (`1..L.maxThreads`) and `arg1..arg_{arity-2}` into `[ctrlBase + 0..24]`.
- Spawns `nThreads - 1` OS threads via raw `clone(0x00210F00, shellTop(i), 0, &tidSlot[i], 0)`.
- Runs slice `0` directly on the parent thread (shared `workerRun` code: one `cx_init` call site,
  one `s.root` call site, zero `clone`/`futex` at `nThreads = 1`).
- Workers finish with `exit(0)` (syscall `60`), triggering kernel `CLONE_CHILD_CLEARTID`
  atomic zero-and-wake on `tidSlot[i]`.
- Parent joins workers `1..nThreads-1` via `futex(&tidSlot[i], FUTEX_WAIT, val, 0, 0, 0)`,
  verifies every worker's `statusSlot[i] == 0`, reduces `resultSlot[0..nThreads-1]` via
  `s.reduce`, prints the decimal result to `stdout`, and terminates via `exit_group(0)`. -/
def threadShell (s : ThreadSpec) : Shell.Program :=
  let L := s.layout
  { blocks := #[
      -- 0 start: prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
      blk #[movI .rax nrPrctl, movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .r10 0, movI .r8 0, .syscall]
        (ifNonzero .rax (TB.message .confine) TB.seccomp),
      -- 1 seccomp: seccomp(SECCOMP_SET_MODE_FILTER, 0, &fprog)
      blk #[movI .rax nrSeccomp, movI .rdi 1, movI .rsi 0, movI .rdx (threadFprogAddr s.data), .syscall]
        (ifNonzero .rax (TB.message .confine) TB.args),
      -- 2 args: read argc/argv read-only from initial rsp, switch to parent shell stack, zero ctrl header
      blk #[ld .rbx (addr .rsp), ins (X86.Instr.lea .r12 (addr .rsp 8)),
            movI .rsp (L.shellTop 0), movI .r14 ctrlBase,
            movI .rax 0, st (addr .r14 0) .rax, st (addr .r14 8) .rax,
            st (addr .r14 16) .rax, st (addr .r14 24) .rax]
        (cmpI .rbx s.arity .ne (TB.message .count) TB.loopInit),
      -- 3 loopInit: parse CLI args argv[1 .. arity-1] into [ctrlBase + 8*i]
      blk #[movI .r15 0] (jump TB.loopHead),
      -- 4 loopHead
      blk #[] (cmpI .r15 (s.arity - 1) .unsignedGe TB.checkThreads TB.parseArg),
      -- 5 parseArg: rsi := argv[i + 1]
      blk #[ld .rsi (addr .r12 8 (some .r15) .eight), callBlk TB.parse]
        (cmpI .rdx 0 .ne TB.parseErr TB.storeArg),
      -- 6 parseErr
      blk #[] (cmpI .rdx 1 .eq (TB.message .natOverflow) (TB.message .numeral)),
      -- 7 storeArg: [ctrlBase + 8*i] := rax
      blk #[st (addr .r14 0 (some .r15) .eight) .rax, addI .r15 1] (jump TB.loopHead),
      -- 8 checkThreads: r13 := nThreads = [ctrlBase + 0]; require 1 ≤ nThreads ≤ L.maxThreads
      blk #[ld .r13 (addr .r14 0)] (cmpI .r13 0 .eq (TB.message .threads) TB.checkThreadsHi),
      -- 9 checkThreadsHi
      blk #[] (cmpI .r13 L.maxThreads .unsignedGt (TB.message .threads) TB.spawnInit),
      -- 10 spawnInit: r12 := 1 (worker thread index 1..nThreads-1)
      blk #[movI .r12 1] (jump TB.spawnHead),
      -- 11 spawnHead: if r12 >= nThreads then run slice 0 on parent
      blk #[] (cmpR .r12 .r13 .unsignedGe TB.parentEntry TB.spawnOne),
      -- 12 spawnOne: init slot(r12), compute child_stack = shellTop(r12), raw clone(2)
      blk #[movR .r10 .r12, shlI .r10 6, movI .rcx slotBase, addR .r10 .rcx,
            movI .rax 1, st (addr .r10 0) .rax,
            movI .rax 0, st (addr .r10 8) .rax, st (addr .r10 16) .rax,
            movR .rsi .r12, movI .rcx L.sliceStride, imulR .rsi .rcx,
            movI .rcx (L.slicesBase + L.stackArea), addR .rsi .rcx,
            movI .rdi safeCloneFlags, movI .rdx 0, movI .r8 0,
            movI .rax nrClone, .syscall]
        (cmpI .rax 0 .eq TB.workerRun TB.spawnCheck),
      -- 13 spawnCheck (parent): fail closed if clone returned < 0
      blk #[] (cmpI .rax 0 .signedLt (TB.message .cloneErr) TB.spawnNext),
      -- 14 spawnNext (parent): r12 += 1
      blk #[addI .r12 1] (jump TB.spawnHead),
      -- 15 parentEntry: parent executes slice 0 directly
      blk #[movI .r12 0, movI .rcx slotBase, movI .rax 0,
            st (addr .rcx 0) .rax, st (addr .rcx 8) .rax, st (addr .rcx 16) .rax]
        (jump TB.workerRun),
      -- 16 workerRun: compute disjoint (slot, stackTop, regionStart) from tid = r12, call cx_init
      blk #[movR .rbp .r12, shlI .rbp 6, movI .rcx slotBase, addR .rbp .rcx,
            movR .rax .r12, movI .rcx L.sliceStride, imulR .rax .rcx,
            movI .rcx L.slicesBase, addR .rax .rcx,
            movR .r15 .rax, movI .rcx (L.stackArea - scratch), addR .r15 .rcx,
            movR .rbx .rax, movI .rcx (L.stackArea + guardGap), addR .rbx .rcx,
            movI .rax L.budget, st (addr .rbx 16) .rax,
            movR .rdi .rbx, movI .rsi L.region, movI .rdx L.budget,
            movI .rcx 0, movI .r8 0, movI .r9 0,
            movR .rsp .r15, .callExport initSymbol]
        (cmpR .rsp .r15 .ne TB.workerAbiErr TB.workerInitBack),
      -- 17 workerInitBack
      blk #[movR .rsp .r15, addI .rsp scratch] (ifNonzero .rax TB.workerStatusErr TB.workerCallRoot),
      -- 18 workerCallRoot: root(regionStart_i, nThreads, tid, arg1, arg2, arg3)
      blk #[movR .rdi .rbx, movR .rsi .r13, movR .rdx .r12,
            ld .rcx (addr .r14 8), ld .r8 (addr .r14 16), ld .r9 (addr .r14 24),
            movI .r10 0, movI .r11 0, movR .rsp .r15, .callExport s.root]
        (cmpR .rsp .r15 .ne TB.workerAbiErr TB.workerRootBack),
      -- 19 workerRootBack
      blk #[movR .rsp .r15, addI .rsp scratch] (ifNonzero .rax TB.workerStatusErr TB.workerResult),
      -- 20 workerResult: check odd Nat tag bit (2n + 1)
      blk #[movR .rax .rdx, movR .rcx .rdx, ins (X86.Instr.alu .and .w32 .rcx (.imm 1))]
        (cmpI .rcx 0 .eq TB.workerNotVal TB.workerStore),
      -- 21 workerStore: untag Nat and store (status = 0, result = rax) into own slot(tid)
      blk #[shrI .rax 1, movI .rcx 0, st (addr .rbp 8) .rcx, st (addr .rbp 16) .rax]
        (jump TB.workerDone),
      -- 22 workerAbiErr
      blk #[movR .rsp .r15, addI .rsp scratch, movI .rcx 70, st (addr .rbp 8) .rcx]
        (jump TB.workerDone),
      -- 23 workerStatusErr
      blk #[st (addr .rbp 8) .rax] (jump TB.workerDone),
      -- 24 workerNotVal
      blk #[movI .rcx 71, st (addr .rbp 8) .rcx] (jump TB.workerDone),
      -- 25 workerDone: parent (tid == 0) joins workers; worker (tid != 0) calls exit(0)
      blk #[] (cmpI .r12 0 .eq TB.joinInit TB.threadExit),
      -- 26 threadExit: syscall 60 exit(0) — terminates calling thread only & clears tidSlot[tid]
      blk #[movI .rdi 0, movI .rax nrExit, .syscall, .ud2] (jump TB.threadExit),
      -- 27 joinInit (parent): join workers 1..nThreads-1
      blk #[movI .r12 1] (jump TB.joinHead),
      -- 28 joinHead
      blk #[] (cmpR .r12 .r13 .unsignedGe TB.reduceInit TB.joinSlot),
      -- 29 joinSlot: rbp := slotAddr(r12)
      blk joinSlotInstrs (jump TB.joinWait),
      -- 30 joinWait: load 32-bit tidSlot[r12]; if 0 then worker exited
      blk #[ld32 .rdx (addr .rbp 0)] (cmpI .rdx 0 .eq TB.joinNext TB.joinFutex),
      -- 31 joinFutex: futex(rbp, FUTEX_WAIT=0, rdx, 0, 0, 0)
      blk #[movR .rdi .rbp, movI .rsi futexWait, movI .r10 0, movI .r8 0, movI .r9 0,
            movI .rax nrFutex, .syscall]
        (cmpI .rax 0 .eq TB.joinWait TB.joinFutexEagain),
      -- 32 joinFutexEagain: retry on -EAGAIN (-11)
      blk #[movI .rcx (2 ^ 64 - 11)] (cmpR .rax .rcx .eq TB.joinWait TB.joinFutexEintr),
      -- 33 joinFutexEintr: retry on -EINTR (-4), else fail closed
      blk #[movI .rcx (2 ^ 64 - 4)] (cmpR .rax .rcx .eq TB.joinWait (TB.message .futexErr)),
      -- 34 joinNext: r12 += 1
      blk #[addI .r12 1] (jump TB.joinHead),
      -- 35 reduceInit: r12 := 0, r15 := 0
      blk #[movI .r12 0, movI .r15 0] (jump TB.reduceHead),
      -- 36 reduceHead
      blk #[] (cmpR .r12 .r13 .unsignedGe TB.render TB.reduceStep),
      -- 37 reduceStep: check statusSlot[r12] == 0
      blk #[movR .rbp .r12, shlI .rbp 6, movI .rcx slotBase, addR .rbp .rcx,
            ld .rax (addr .rbp 8)]
        (ifNonzero .rax TB.fail TB.reduceCombine),
      -- 38 reduceCombine: fold resultSlot[r12] into r15 and advance r12
      blk (reduceCombineInstrs s.reduce) (jump TB.reduceHead),
      -- 39 render: format r15 in decimal into parent scratch [stackTop(0)+40 .. stackTop(0)+104)
      blk #[movI .rbp (L.stackTop 0), movR .rax .r15,
            ins (X86.Instr.lea .rsi (addr .rbp 103)), movI .r8 10, st8 (addr .rsi) .r8]
        (jump TB.digit),
      -- 40 digit
      blk #[movI .rdx 0, movI .rcx 10, ins (.op (Op.divM .w64) [.reg .rcx]),
            addI .rdx 48, subI .rsi 1, st8 (addr .rsi) .rdx]
        (ifNonzero .rax TB.digit TB.output),
      -- 41 output: write(1, line) and exit_group(0)
      blk #[ins (X86.Instr.lea .rdx (addr .rbp 104)), subR .rdx .rsi,
            movI .rdi 1, callBlk TB.write, movI .rdi 0]
        (jump TB.exitGroup),
      -- 42 exitGroup: syscall 231 exit_group(rdi) + ud2 fallback
      blk #[movI .rax nrExitGroup, .syscall, .ud2] (jump TB.exitGroup),
      -- 43 write(edi, rsi, rdx) until done
      blk #[] (cmpI .rdx 0 .eq TB.writeRet TB.writeSys),
      -- 44 writeSys
      blk #[movI .rax nrWrite, .syscall] (cmpI .rax 0 .signedLe TB.writeErr TB.writeAdv),
      -- 45 writeAdv: refuse short-write overrun (rax > rdx)
      blk #[] (cmpR .rax .rdx .unsignedGt TB.writeErr TB.writeStep),
      -- 46 writeStep
      blk #[addR .rsi .rax, subR .rdx .rax] (jump TB.write),
      -- 47 writeRet
      blk #[] .ret,
      -- 48 writeErr
      blk #[movI .rdi writeFailed] (jump TB.exitGroup),
      -- 49..58 parse(rsi): exact overflow-detecting decimal Nat parser
      blk #[movI .rax 0, movI .r9 0, ld8 .rcx (addr .rsi)] (cmpI .rcx 0 .eq TB.parseBad TB.parseLoop),
      blk #[ld8 .rcx (addr .rsi)] (cmpI .rcx 0 .eq TB.parseDone TB.parseDigit),
      blk #[subI .rcx 48] (cmpI .rcx 9 .unsignedGt TB.parseBad TB.parseMul),
      blk #[movI .r8 10, ins (.op (Op.mulM .w64) [.reg .r8])] (cmpI .rdx 0 .ne TB.parseOvf1 TB.parseAdd),
      blk #[movI .r9 1] (jump TB.parseAdd),
      blk #[] (.branch { mn := .add, w := .w64, form := .MR } [.reg .rax, .reg .rcx] .unsignedLt
        (UInt32.ofNat TB.parseOvf2) (UInt32.ofNat TB.parseNext)),
      blk #[movI .r9 1] (jump TB.parseNext),
      blk #[addI .rsi 1] (jump TB.parseLoop),
      blk #[movR .rdx .r9] .ret,
      blk #[movI .rdx 2] .ret,
      -- 59..64 fail: map worker statusSlot code to stderr diagnostic
      blk #[] (cmpI .rax 1 .eq (TB.message .heap) TB.fail2),
      blk #[] (cmpI .rax 2 .eq (TB.message .stack) TB.fail3),
      blk #[] (cmpI .rax 3 .eq (TB.message .natOverflow) TB.fail4),
      blk #[] (cmpI .rax 4 .eq (TB.message .trap) TB.fail70),
      blk #[] (cmpI .rax 70 .eq (TB.message .abi) TB.fail71),
      blk #[] (cmpI .rax 71 .eq (TB.message .notValue) (TB.message .abi)),
      -- 65 report: write stderr message and exit_group(r15)
      blk #[movI .rsp (L.shellTop 0), movI .rdi 2, callBlk TB.write, movR .rdi .r15]
        (jump TB.exitGroup),
      -- 66..77 message blocks (in ThreadMessage.all order)
      messageBlock s .count,
      messageBlock s .numeral,
      messageBlock s .threads,
      messageBlock s .heap,
      messageBlock s .stack,
      messageBlock s .natOverflow,
      messageBlock s .trap,
      messageBlock s .abi,
      messageBlock s .notValue,
      messageBlock s .confine,
      messageBlock s .cloneErr,
      messageBlock s .futexErr
    ] }

theorem threadShell_valid_default :
    (threadShell { arity := 3, root := "cx_worker", reduce := .sum, layout := {}, data := fileBase }).valid = true := by
  decide +kernel

theorem threadShell_valid_xor :
    (threadShell { arity := 3, root := "cx_worker", reduce := .xor, layout := {}, data := fileBase }).valid = true := by
  decide +kernel

theorem threadShell_blocks_size (s : ThreadSpec) : (threadShell s).blocks.size = 78 := rfl

theorem threadShell_joinSlot_instrs (s : ThreadSpec) :
    ((threadShell s).blocks[TB.joinSlot]'(by rw [threadShell_blocks_size]; decide)).instructions =
      joinSlotInstrs := rfl

theorem threadShell_reduceCombine_instrs (s : ThreadSpec) :
    ((threadShell s).blocks[TB.reduceCombine]'(by rw [threadShell_blocks_size]; decide)).instructions =
      reduceCombineInstrs s.reduce := rfl

/-- Whether a `Shell.Instr` is `.syscall`. -/
def isSyscallInstr : Shell.Instr → Bool
  | .syscall => true
  | _ => false

/-- Whether a `Shell.Block` contains at least one `.syscall` instruction. -/
def blockHasSyscall (b : Shell.Block) : Bool :=
  b.instructions.toList.any isSyscallInstr

/-- The exact 7 block indices in `threadShell` permitted to contain a `.syscall` instruction:
startup confinement (`TB.start` = `prctl`, `TB.seccomp` = `seccomp`) and post-confinement
(`TB.spawnOne` = `clone`, `TB.threadExit` = `exit`, `TB.joinFutex` = `futex`,
`TB.exitGroup` = `exit_group`, `TB.writeSys` = `write`). -/
def allowedSyscallBlocks : List Nat :=
  [TB.start, TB.seccomp, TB.spawnOne, TB.threadExit, TB.joinFutex, TB.exitGroup, TB.writeSys]

/-- **Static AST Syscall-Block Confinement (`threadShell_syscall_blocks_confined`)**:
for ANY `ThreadSpec`, EVERY block at index `idx` in `(threadShell s).blocks` containing a
`.syscall` instruction is one of the exact 7 documented syscall blocks in `allowedSyscallBlocks`
(zero stray syscalls anywhere in the emitted shell). -/
theorem threadShell_syscall_blocks_confined (s : ThreadSpec) (idx : Nat)
    (hi : idx < (threadShell s).blocks.size)
    (hsys : blockHasSyscall ((threadShell s).blocks[idx]'hi) = true) :
    idx ∈ allowedSyscallBlocks := by
  have hlt : idx < 78 := hi
  have hnot : ∀ (v : Nat) (hv : v < 78),
      v ∉ allowedSyscallBlocks →
      blockHasSyscall ((threadShell s).blocks[v]'hv) = false := by
    intro v hv hni
    rcases s with ⟨arity, root, red, L, data⟩
    have hreduce_false : ∀ op : ReduceOp, blockHasSyscall (blk (reduceCombineInstrs op) (jump TB.reduceHead)) = false := by
      intro op; cases op <;> rfl
    have hmsg_false : ∀ m : ThreadMessage,
        blockHasSyscall (messageBlock { arity, root, reduce := red, layout := L, data } m) = false := by
      intro m; rfl
    match v, hv with
    | 0, _ | 1, _ | 12, _ | 26, _ | 31, _ | 42, _ | 44, _ =>
        exact False.elim (hni (by decide))
    | 38, _ => exact hreduce_false red
    | 66, _ => exact hmsg_false .count
    | 67, _ => exact hmsg_false .numeral
    | 68, _ => exact hmsg_false .threads
    | 69, _ => exact hmsg_false .heap
    | 70, _ => exact hmsg_false .stack
    | 71, _ => exact hmsg_false .natOverflow
    | 72, _ => exact hmsg_false .trap
    | 73, _ => exact hmsg_false .abi
    | 74, _ => exact hmsg_false .notValue
    | 75, _ => exact hmsg_false .confine
    | 76, _ => exact hmsg_false .cloneErr
    | 77, _ => exact hmsg_false .futexErr
    | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
    | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _
    | 22, _ | 23, _ | 24, _ | 25, _ | 27, _ | 28, _ | 29, _ | 30, _ | 32, _
    | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ | 39, _ | 40, _ | 41, _
    | 43, _ | 45, _ | 46, _ | 47, _ | 48, _ | 49, _ | 50, _ | 51, _ | 52, _
    | 53, _ | 54, _ | 55, _ | 56, _ | 57, _ | 58, _ | 59, _ | 60, _ | 61, _
    | 62, _ | 63, _ | 64, _ | 65, _ => rfl
    | _ + 78, hv => exact absurd hv (by omega)
  by_cases hmem : idx ∈ allowedSyscallBlocks
  · exact hmem
  · have hf := hnot idx hlt hmem
    exact False.elim (Bool.noConfusion (hsys.symm.trans hf))

/-! ## Standalone ELF64 Frame & Certified Emitter -/

/-- Input specification for building a certified standalone multi-core ELF64 executable. -/
structure ThreadInput where
  /-- Compiled IxCC ELF64 relocatable object (`.o`) exporting `cx_init` and `root`. -/
  object : ByteArray
  /-- Worker root export symbol (e.g. `"cx_worker"`). -/
  root : String
  /-- Worker arity (`2 ≤ arity ≤ 5`): `(nThreads, tid, arg1, ..., arg_{arity-2})`. -/
  arity : Nat
  /-- Reduction across worker results (`sum` or `xor`). -/
  reduce : ReduceOp := .sum
  /-- Disjoint multi-thread memory layout. -/
  layout : ThreadLayout := {}
  deriving Inhabited

/-- The `Write.Frame` for a certified multi-core `ThreadShell` executable. -/
def ThreadInput.frame (input : ThreadInput) : Frame where
  data := threadDataBytes input.arity
  code := fun data =>
    threadShell { arity := input.arity, root := input.root, reduce := input.reduce,
                  layout := input.layout, data }
  exports := [initSymbol, input.root]
  segments := input.layout.segments

/-- A certified standalone multi-core ELF64 executable:
- ELF64 headers, `PT_LOAD` segments, `.text`, `.rodata`, and patched `call rel32` displacements
  verified by `X86.Exe.writeFor`;
- `2 ≤ input.arity ≤ 5` and `input.layout.check = true`;
- Every call return address lies between `.text` and `dataBase`;
- Every x86-64 instruction, branch target, `syscall`, and export call byte-decoded and verified
  by `Shell.check_sound` (`Shell.Valid`). -/
structure Certified (input : ThreadInput) where
  checked : Checked input.frame input.object
  arityOk : 2 ≤ input.arity ∧ input.arity ≤ 5
  layoutOk : input.layout.check = true
  callsInText : ∀ c ∈ checked.plan.calls,
    fileBase + checked.plan.placement.textOffset + checked.plan.placement.textSize ≤ c.ret ∧
    c.ret < dataBase
  shell : Shell.Valid (input.frame.code (fileBase + checked.plan.placement.dataOffset))
    checked.bytes checked.plan.placement.shellOffset (exportAt input.object checked.plan.placement)

/-- Build and formally certify a standalone multi-core Linux x86-64 ELF64 executable from
any compiled IxCC worker `.o`. Refuses invalid arity, invalid layout, missing exports,
relocations, or any structural/byte-decoding check failure. -/
def writeChecked (input : ThreadInput) : Except Error (Certified input) :=
  if ha : 2 ≤ input.arity ∧ input.arity ≤ 5 then
    if hL : input.layout.check = true then
      match writeFor input.frame input.object with
      | .error e => .error e
      | .ok c =>
          if hc : ∀ call ∈ c.plan.calls,
              fileBase + c.plan.placement.textOffset + c.plan.placement.textSize ≤ call.ret ∧
              call.ret < dataBase then
            if hs : shellOk input.frame input.object c.plan c.bytes = true then
              .ok { checked := c, arityOk := ha, layoutOk := hL,
                    callsInText := hc, shell := Shell.check_sound hs }
            else
              .error .invalidExecutable
          else
            .error .contract
    else
      .error .layout
  else
    .error (.arity input.arity)

end IxCC.X86.Exe.ThreadShell
