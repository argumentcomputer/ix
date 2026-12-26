import IxCC.Sys.Thread.Syscall
import IxCC.X86.Exe.Validate

/-!
# Certified Zero-Libc Multi-Core x86-64 `ThreadShell` ELF64 Builder (`IxCC.X86.Exe.ThreadShell`)

Emits standalone, zero-libc, zero-pthreads, seccomp-confined Linux x86-64 ELF64 executables
that execute ANY compiled IxCC worker `.o` (`cx_init` + `cx_<root>` with signature
`worker (nThreads tid : Nat) (arg1 ... argk : Nat) : Nat`, `2 ≤ arity ≤ 5`) in parallel
across `N` OS threads (`1 ≤ N ≤ maxThreads`) under the C1/C2 shared-nothing fork-join model:

1. **Strictly disjoint memory layout with unmapped 4 KiB MMU guard pages (`ThreadLayout`)**:
   - `ctrlBase = dataBase` (`0x1000_0000`): 4 KiB RW control `PT_LOAD` segment holding the
     read-only-after-init launch header (`[0..64)`: `nThreads`, `arg1..arg3`) plus 64-byte
     cache-line-aligned per-thread slots `slot(i) = ctrlBase + 64 + 64 * i` (`tidSlot`,
     `statusSlot`, `resultSlot` — zero false sharing across cores).
   - Followed by a genuinely unmapped 4 KiB guard page (`guardGap`), then `maxThreads`
     uniform-stride worker slices where EVERY worker `i`'s stack `(stackStart i, stackArea)`
     and heap `(regionStart i, regionArea)` are emitted as **separate RW `PT_LOAD` segments**,
     leaving every stack-heap and inter-slice 4 KiB `guardGap` unmapped by the ELF loader so
     any overflow immediately triggers a hardware `SIGSEGV` with zero extra syscalls.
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
3. **Explicit Verification & TCB Boundary**:
   - **Machine-checked (0 `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):**
     - Abstract C1/C2 fork-join commutation, determinism, and soundness lift (`IxCC.Sys.Thread.Model`);
     - 24-instruction cBPF seccomp encoding round-trip and exact universal allowlist soundness
       (`IxCC.Sys.Thread.Syscall`);
     - ELF `segmentsOk` (`segmentsOk_of_check`), pairwise writable-region disjointness
       (`layout_disjoint`), read-only disjointness (`layout_roDisjoint`), unmapped 4 KiB MMU
       guard-page absence from all `PT_LOAD` program headers (`guardGaps_unmapped`), per-thread
       `X86.Driver.CanonicalOk` (`threadDriver_canonicalOk`, `certified_threadDriver_canonicalOk`),
       static AST syscall-block confinement (`threadShell_syscall_blocks_confined`), independent
       multi-phdr ELF & byte-decoder verification (`checkThreadFor_sound`, `Shell.Valid`), and
       real x86-64 `ByteEval` machine-code simulation for **all 92/92** shell blocks
       (`all_92_blocks_byteEval_verified` in `IxCC/IxCC/X86/Exe/Thread/Proof.lean`).
   - **Unproved TCB boundary (current):**
     - Concrete instantiation of `LocalThread.writeLocal`/`readLocal` from `X86.LinkedAt` plus
       the Linux kernel ELF loader (`fs/binfmt_elf.c`), `CLONE_CHILD_CLEARTID`/`futex`
       synchronization, and x86-TSO hardware memory model.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.ThreadShell

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.Sys.Thread.Syscall

/-! ## Reduction Operator & Multi-Thread Memory Layout -/

/-- Wrapping 64-bit reduction applied across per-thread `Nat` outputs `results[0..nThreads-1]`.
Kept at 2 constructors for full compatibility with `IxCC.Cli.Thread` and `ThreadWrap`;
see `ReduceMode` for generalized canonical `leftSplit` tree & exact integer quire reducers. -/
inductive ReduceOp where
  | sum
  | xor
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Generalized deterministic reduction mode for `ThreadShell`:
- `.sum` / `.xor`: flat wrapping 64-bit fold over `resultSlot[0..nThreads-1]`.
- `.quireI32` / `.quireI64`: exact signed integer superaccumulator (`QuireI32` for `INT8`,
  `QuireI64` for `FP8 E4M3FN`, associative in `ℤ`, identical wrapping `add` on x86-64).
- `.leftSplitSum` / `.leftSplitMix`: executable in-place bottom-up `leftSplit` binary tree
  reduction over `resultSlot[0..nThreads-1]` (`TB.lsInit..TB.lsDone`, proved equal to
  `IxCC.Sys.Thread.leftSplitFold`; `.leftSplitMix` uses non-associative, non-commutative
  `3 * left + right` to distinguish tree shape empirically across `1T` / `2T` / `8T`). -/
inductive ReduceMode where
  | sum
  | xor
  | quireI32
  | quireI64
  | leftSplitSum
  | leftSplitMix
  deriving BEq, DecidableEq, Repr, Inhabited

def ReduceOp.toMode : ReduceOp → ReduceMode
  | .sum => .sum
  | .xor => .xor

def ReduceMode.isLeftSplit : ReduceMode → Bool
  | .leftSplitSum | .leftSplitMix => true
  | _ => false

def ReduceMode.isExactQuire : ReduceMode → Bool
  | .quireI32 | .quireI64 => true
  | _ => false

/-- Deterministic IEEE-754 MXCSR control word (`0x00001F80`):
round-to-nearest-even (`RC = 00`), all 6 SIMD FP exceptions masked (`0x1F80`),
`FTZ = 0` (bit 15), `DAZ = 0` (bit 6). -/
def defaultMxcsr : Nat := 0x1F80

theorem defaultMxcsr_fields :
    defaultMxcsr = 0x1F80 ∧
    (defaultMxcsr &&& 0x6000) = 0 ∧
    (defaultMxcsr &&& 0x1F80) = 0x1F80 ∧
    (defaultMxcsr &&& 0x8000) = 0 ∧
    (defaultMxcsr &&& 0x0040) = 0 := by
  decide

/-- Synthetic internal call symbol resolved to `ldmxcsrStubBytes` inside the RX `PT_LOAD` segment.
Cleanly factored so hooking `ByteEval.State.mxcsr` after merge is a single-line substitution. -/
def mxcsrInitSymbol : String := "__ixcc_ldmxcsr"

/-- Raw 3-byte `ldmxcsr dword ptr [rax]` encoding (`0F AE /2`, ModRM `0x10`). -/
def ldmxcsrAtRaxBytes : ByteArray := ⟨#[0x0F, 0xAE, 0x10]⟩

/-- Self-contained, position-independent, zero-GPR-clobbering 20-byte `ldmxcsr 0x1F80` stub:
- `48 83 EC 08`: `sub rsp, 8`
- `C7 04 24 80 1F 00 00`: `mov dword ptr [rsp], 0x00001F80`
- `0F AE 14 24`: `ldmxcsr dword ptr [rsp]` (`0F AE /2`, SIB `[rsp]`)
- `48 83 C4 08`: `add rsp, 8`
- `C3`: `ret` -/
def ldmxcsrStubBytes : ByteArray :=
  ⟨#[0x48, 0x83, 0xEC, 0x08,
     0xC7, 0x04, 0x24, 0x80, 0x1F, 0x00, 0x00,
     0x0F, 0xAE, 0x14, 0x24,
     0x48, 0x83, 0xC4, 0x08,
     0xC3]⟩

theorem ldmxcsrStubBytes_size : ldmxcsrStubBytes.size = 20 := rfl

theorem ldmxcsrStubBytes_spec :
    ELFRead.slice ldmxcsrStubBytes 7 4 = some ⟨(le32 defaultMxcsr).toArray⟩ ∧
    ELFRead.slice ldmxcsrStubBytes 11 4 = some ⟨#[0x0F, 0xAE, 0x14, 0x24]⟩ ∧
    ldmxcsrStubBytes[19]? = some 0xC3 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- File offset of `ldmxcsrStubBytes`, placed immediately after `pl.shell` inside RX `PT_LOAD`. -/
def mxcsrStubOffset (p : Placement) : Nat :=
  p.fileSize

/-- Total mapped byte size of the RX `PT_LOAD` segment (`[0, p.fileSize + ldmxcsrStubBytes.size)`). -/
def rxFileSize (p : Placement) : Nat :=
  p.fileSize + ldmxcsrStubBytes.size

/-- Resolve `mxcsrInitSymbol` to `ldmxcsrStubBytes` and all other symbols via `exportAt`. -/
def threadExportAt (object : ByteArray) (p : Placement) (symbol : String) : Option Nat :=
  if symbol == mxcsrInitSymbol then some (mxcsrStubOffset p)
  else exportAt object p symbol

/-- Exact expected `pl.calls.map (·.symbol)` order matching `threadShell` block indices:
`TB.start` (`mxcsrInitSymbol`), `TB.workerRun` (`mxcsrInitSymbol`), `TB.workerCallRoot` (`root`),
`TB.workerCallInit` (`cx_init`). -/
def expectedThreadCalls (exports : List String) : List String :=
  [mxcsrInitSymbol, mxcsrInitSymbol] ++ exports.reverse

/-- Maximum supported thread slots in one `ThreadLayout` (fits in 1–2 control pages and
well under Linux's `PT_LOAD` program-header limit). -/
def maxSupportedThreads : Nat := 64

/-- Cache-line-aligned (64-byte) stride of each per-thread control slot (`tidSlot`,
`statusSlot`, `resultSlot`), eliminating cross-core false sharing. -/
def slotStride : Nat := 64

/-- Base address of the RW control segment (`dataBase = 0x1000_0000`). -/
def ctrlBase : Nat := dataBase

/-- Fixed page-aligned virtual address (`0x0200_0000_0000`, 2 TiB) where an optional C2 frozen
read-only shared input `ByteArray` is mapped strictly read-only (`PF_R = 4`, non-writable and
non-executable) for zero-copy concurrent access by all worker threads. Strictly between
strictly above `dataBase + maxDataBytes` (`1 TiB + 256 MiB`) and strictly below `2^47`.
Provides a `1 TiB` virtual window (`>= 3 GiB`) so `2.24 GiB` Mathlib `.ixe` snapshots map zero-copy
with `PF_R` permissions and zero overlap with `.text`, `.rodata`, or any worker slice. -/
def sharedInputBase : Nat := 0x020000000000

/-- Maximum byte length of an optional C2 read-only shared input segment (`1 TiB`, `>= 3 GiB`). -/
def maxSharedInputBytes : Nat := 0x010000000000

/-- Exclusive upper bound of the frozen read-only shared input virtual address window (`3 TiB < 2^47`). -/
def sharedInputEnd : Nat := sharedInputBase + maxSharedInputBytes

/-- Byte offset inside the 64-byte immutable launch header `[ctrlBase, ctrlBase + 64)` storing
the shared input base pointer (`sharedInputBase` when present, `0` when absent). -/
def sharedInputPtrOff : Nat := 32

/-- Byte offset inside the 64-byte immutable launch header `[ctrlBase, ctrlBase + 64)` storing
the shared input byte length (`0` when absent). -/
def sharedInputLenOff : Nat := 40

theorem sharedInputBase_aligned_page : sharedInputBase % 0x1000 = 0 := by decide
theorem rodataBase_lt_sharedInputBase : rodataBase < sharedInputBase := by decide
theorem dataEnd_le_sharedInputBase : dataBase + maxDataBytes ≤ sharedInputBase := by decide
theorem sharedInputEnd_lt_userTop : sharedInputEnd < 2 ^ 47 := by decide
theorem maxSharedInputBytes_ge_3GiB : 3 * 2 ^ 30 ≤ maxSharedInputBytes := by decide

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

/-- Separate RW `PT_LOAD` segments `(stackStart i, stackArea)` and `(regionStart i, regionArea)`
for worker slices `0 .. n - 1`, leaving EVERY 4 KiB `guardGap` (stack-heap and inter-slice)
genuinely unmapped by the ELF loader so overflows trigger an immediate hardware `SIGSEGV`. -/
def sliceSegments (L : ThreadLayout) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => sliceSegments L n ++ [(L.stackStart n, L.stackArea), (L.regionStart n, L.regionArea)]

/-- All zero-filled RW `PT_LOAD` segments: the control segment `(ctrlBase, L.ctrlArea)`
followed by `2 * L.maxThreads` separate stack and heap segments with an unmapped 4 KiB
`guardGap` between every adjacent pair. -/
def segments (L : ThreadLayout) : List (Nat × Nat) :=
  (ctrlBase, L.ctrlArea) :: L.sliceSegments L.maxThreads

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
  | count | numeral | threads | heap | stack | overflow | trap | abi | notValue
  | confine | cloneErr | futexErr
  deriving BEq, DecidableEq, Repr, Inhabited

def ThreadMessage.all : List ThreadMessage :=
  [.count, .numeral, .threads, .heap, .stack, .overflow, .trap, .abi, .notValue,
   .confine, .cloneErr, .futexErr]

def ThreadMessage.text (arity : Nat) : ThreadMessage → String
  | .count =>
      let nArgs := arity - 1
      s!"ixcc-mt: expected {nArgs} arguments (<nThreads> plus {nArgs - 1} worker args)\n"
  | .numeral => "ixcc-mt: an argument is not a decimal natural number\n"
  | .threads => "ixcc-mt: thread count out of range (must be 1..maxThreads)\n"
  | .heap => "ixcc-mt: worker heap exhausted\n"
  | .stack => "ixcc-mt: worker stack exhausted\n"
  | .overflow => "ixcc-mt: numeric overflow (exceeds 64-bit unsigned range)\n"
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
  | .overflow => 67
  | .trap => 68
  | .abi => 70
  | .notValue => 71
  | .confine => 75
  | .cloneErr => 76
  | .futexErr => 77

/-- Read-only shell data placed at absolute address `addr`:
1. 29-instruction argument-checking classic-BPF filter (`threadSeccompFilter`, 232 bytes);
2. `struct sock_fprog` (`len = 29`, 6 zero bytes, `le64 addr`, 16 bytes);
3. 4-byte LE `defaultMxcsr` constant (`0x00001F80`);
4. Error diagnostic strings (`ThreadMessage.all`).
Marked `@[irreducible]` so `isDefEq` over `ThreadInput.frame` / `Certified` does not unfold
the 232-byte filter list during elaboration; use `threadDataBytes_def` if unfolding in proofs. -/
@[irreducible]
def threadDataBytes (arity addr : Nat) : ByteArray :=
  ⟨(threadSeccompFilter ++ le16 threadSeccompBpf.length ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++
    le32 defaultMxcsr ++
    (ThreadMessage.all.flatMap fun (m : ThreadMessage) => (m.text arity).toUTF8.toList)).toArray⟩

theorem threadDataBytes_def (arity addr : Nat) :
    threadDataBytes arity addr =
      ⟨(threadSeccompFilter ++ le16 threadSeccompBpf.length ++ List.replicate 6 (0 : UInt8) ++
        le64 addr ++ le32 defaultMxcsr ++
        (ThreadMessage.all.flatMap fun (m : ThreadMessage) => (m.text arity).toUTF8.toList)).toArray⟩ := by
  unfold threadDataBytes; rfl

def threadFprogAddr (addr : Nat) : Nat :=
  addr + 8 * threadSeccompBpf.length

def threadMxcsrAddr (addr : Nat) : Nat :=
  threadFprogAddr addr + 16

def threadMessageAt (arity addr : Nat) (m : ThreadMessage) : Nat × Nat :=
  let before := ThreadMessage.all.takeWhile (· != m)
  (threadMxcsrAddr addr + 4 +
    (before.map fun (m' : ThreadMessage) => (m'.text arity).utf8ByteSize).sum,
   (m.text arity).utf8ByteSize)

/-! ## Shell Specification & Typed x86-64 Code Builders -/

/-- Specification for one certified multi-core `ThreadShell` executable. -/
structure ThreadSpec where
  /-- Worker arity (`2 ≤ arity ≤ 5`): `(nThreads, tid, arg1, ..., arg_{arity-2})`. -/
  arity : Nat
  /-- Exported worker symbol (`cx_<root>`). -/
  root : String
  /-- Reduction across worker results (`sum` or `xor`). -/
  reduce : ReduceOp := .sum
  /-- Optional generalized reduction mode (`leftSplit` tree or exact integer quire);
  defaults to `reduce.toMode`. -/
  reduceMode : Option ReduceMode := none
  /-- Multi-thread disjoint memory layout. -/
  layout : ThreadLayout := {}
  /-- Absolute virtual address of `threadDataBytes`. -/
  data : Nat
  /-- Byte length of optional C2 read-only shared input mapped at `sharedInputBase` (`0` = absent). -/
  sharedInputSize : Nat := 0
  deriving Inhabited

def ThreadSpec.effectiveReduceMode (s : ThreadSpec) : ReduceMode :=
  s.reduceMode.getD s.reduce.toMode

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
def madviseSharedCheck := 78
def madviseSharedSys := 79
def workerMadviseHeapCheck := 80
def workerMadviseHeapSys := 81
def workerMadviseStackCheck := 82
def workerMadviseStackSys := 83
def workerCallInit := 84
def lsInit := 85
def lsOuter := 86
def lsInnerInit := 87
def lsInner := 88
def lsCombine := 89
def lsStepStride := 90
def lsDone := 91
end TB

private def messageBlock (s : ThreadSpec) (m : ThreadMessage) : Shell.Block :=
  let (a, n) := threadMessageAt s.arity s.data m
  blk #[movI .rsi a, movI .rdx n, movI .r15 m.status] (jump TB.report)

/-- Public instruction array of `TB.joinSlot` (`blocks[29]`): computes cache-line-aligned
`rbp := (r12 <<< 6) + slotBase` (`= slotAddr r12`). -/
def joinSlotInstrs : Array Shell.Instr :=
  #[movR .rbp .r12, shlI .rbp 6, movI .rcx slotBase, addR .rbp .rcx]

/-- Public instruction array of `TB.reduceCombine` (`blocks[38]`) for legacy `ReduceOp`. -/
def reduceCombineInstrs (op : ReduceOp) : Array Shell.Instr :=
  let reduceInstr : Shell.Instr :=
    match op with
    | .sum => addR .r15 .rdx
    | .xor => xorR .r15 .rdx
  #[ld .rdx (addr .rbp 16), reduceInstr, addI .r12 1]

/-- Generalized instruction array of `TB.reduceCombine` (`blocks[38]`) for any `ReduceMode`:
for `.sum`, `.quireI32`, `.quireI64` uses wrapping 64-bit `add`; for `.xor` uses `xor`;
for `.leftSplitSum`/`.leftSplitMix` advances `r12` (reduction executes in `TB.lsInit..TB.lsDone`
after verifying every worker's `statusSlot[i] == 0`). -/
def reduceCombineModeInstrs : ReduceMode → Array Shell.Instr
  | .sum | .quireI32 | .quireI64 => reduceCombineInstrs .sum
  | .xor => reduceCombineInstrs .xor
  | .leftSplitSum | .leftSplitMix => #[addI .r12 1]

/-- Combine instructions inside `TB.lsCombine` (`blocks[89]`) for bottom-up `leftSplit` reduction:
`.leftSplitMix` computes `rdx := 3 * left + right` (non-associative, non-commutative). -/
def lsCombineInstrs : ReduceMode → Array Shell.Instr
  | .leftSplitMix =>
      #[movR .rbp .r15, shlI .rbp 6, movI .rcx slotBase, addR .rbp .rcx,
        movR .rbx .rax, shlI .rbx 6, movI .rcx slotBase, addR .rbx .rcx,
        ld .rdx (addr .rbp 16), ld .rcx (addr .rbx 16),
        movR .r8 .rdx, shlI .r8 1, addR .r8 .rdx, addR .r8 .rcx, movR .rdx .r8,
        st (addr .rbp 16) .rdx, addR .r15 .r12, addR .r15 .r12]
  | _ =>
      #[movR .rbp .r15, shlI .rbp 6, movI .rcx slotBase, addR .rbp .rcx,
        movR .rbx .rax, shlI .rbx 6, movI .rcx slotBase, addR .rbx .rcx,
        ld .rdx (addr .rbp 16), ld .rcx (addr .rbx 16),
        addR .rdx .rcx,
        st (addr .rbp 16) .rdx, addR .r15 .r12, addR .r15 .r12]

/-- **Certified multi-core C1/C2 `ThreadShell` program (92 blocks)**:
- Startup: `ldmxcsr 0x1F80` (via `mxcsrInitSymbol`), then `prctl(PR_SET_NO_NEW_PRIVS, 1)` +
  `seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog)` (inherited by all worker threads).
- Parses `<nThreads>` (`1..L.maxThreads`) and `arg1..arg_{arity-2}` into `[ctrlBase + 0..24]`,
  and emits advisory `madvise(addr, len, MADV_HUGEPAGE)` on C2 shared input `≥ 2 MiB`.
- Spawns `nThreads - 1` OS threads via raw `clone(0x00210F00, shellTop(i), 0, &tidSlot[i], 0)`.
- Runs slice `0` directly on the parent thread (shared `workerRun` code: `ldmxcsr 0x1F80`,
  `madvise(MADV_HUGEPAGE)` on heap/stack arenas `≥ 2 MiB`, one `cx_init` call site,
  one `s.root` call site, zero `clone`/`futex` at `nThreads = 1`).
- Workers finish with `exit(0)` (syscall `60`), triggering kernel `CLONE_CHILD_CLEARTID`
  atomic zero-and-wake on `tidSlot[i]`.
- Parent joins workers `1..nThreads-1` via `futex(&tidSlot[i], FUTEX_WAIT, val, 0, 0, 0)`,
  verifies every worker's `statusSlot[i] == 0`, reduces `resultSlot[0..nThreads-1]` via
  `s.effectiveReduceMode` (flat `sum`/`xor`/`quireI32`/`quireI64` or exact in-place
  bottom-up `leftSplit` tree `TB.lsInit..TB.lsDone`), prints the decimal result to `stdout`,
  and terminates via `exit_group(0)`. -/
def threadShell (s : ThreadSpec) : Shell.Program :=
  let L := s.layout
  let sharedPtr := if 0 < s.sharedInputSize then sharedInputBase else 0
  let mode := s.effectiveReduceMode
  let afterStatus := if mode.isLeftSplit then TB.lsInit else TB.render
  { blocks := #[
      -- 0 start: ldmxcsr 0x1F80, then prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
      blk #[.callExport mxcsrInitSymbol,
            movI .rax nrPrctl, movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .r10 0, movI .r8 0, .syscall]
        (ifNonzero .rax (TB.message .confine) TB.seccomp),
      -- 1 seccomp: seccomp(SECCOMP_SET_MODE_FILTER, 0, &fprog)
      blk #[movI .rax nrSeccomp, movI .rdi 1, movI .rsi 0, movI .rdx (threadFprogAddr s.data), .syscall]
        (ifNonzero .rax (TB.message .confine) TB.args),
      -- 2 args: read argc/argv read-only from initial rsp, switch to parent shell stack,
      -- zero ctrl header [0..32) and publish C2 shared-input (ptr, len) at [32..48)
      blk #[ld .rbx (addr .rsp), ins (X86.Instr.lea .r12 (addr .rsp 8)),
            movI .rsp (L.shellTop 0), movI .r14 ctrlBase,
            movI .rax 0, st (addr .r14 0) .rax, st (addr .r14 8) .rax,
            st (addr .r14 16) .rax, st (addr .r14 24) .rax,
            movI .rax sharedPtr, st (addr .r14 sharedInputPtrOff) .rax,
            movI .rax s.sharedInputSize, st (addr .r14 sharedInputLenOff) .rax]
        (cmpI .rbx s.arity .ne (TB.message .count) TB.madviseSharedCheck),
      -- 3 loopInit: parse CLI args argv[1 .. arity-1] into [ctrlBase + 8*i]
      blk #[movI .r15 0] (jump TB.loopHead),
      -- 4 loopHead
      blk #[] (cmpI .r15 (s.arity - 1) .unsignedGe TB.checkThreads TB.parseArg),
      -- 5 parseArg: rsi := argv[i + 1]
      blk #[ld .rsi (addr .r12 8 (some .r15) .eight), callBlk TB.parse]
        (cmpI .rdx 0 .ne TB.parseErr TB.storeArg),
      -- 6 parseErr
      blk #[] (cmpI .rdx 1 .eq (TB.message .overflow) (TB.message .numeral)),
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
      -- 16 workerRun: ldmxcsr 0x1F80, compute disjoint (slot, stackTop, regionStart) from tid = r12,
      -- store budget, then madvise large arenas before cx_init
      blk #[.callExport mxcsrInitSymbol,
            movR .rbp .r12, shlI .rbp 6, movI .rcx slotBase, addR .rbp .rcx,
            movR .rax .r12, movI .rcx L.sliceStride, imulR .rax .rcx,
            movI .rcx L.slicesBase, addR .rax .rcx,
            movR .r15 .rax, movI .rcx (L.stackArea - scratch), addR .r15 .rcx,
            movR .rbx .rax, movI .rcx (L.stackArea + guardGap), addR .rbx .rcx,
            movI .rax L.budget, st (addr .rbx 16) .rax]
        (jump TB.workerMadviseHeapCheck),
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
      -- 36 reduceHead: check all worker statuses, then render (flat) or run leftSplit tree
      blk #[] (cmpR .r12 .r13 .unsignedGe afterStatus TB.reduceStep),
      -- 37 reduceStep: check statusSlot[r12] == 0
      blk #[movR .rbp .r12, shlI .rbp 6, movI .rcx slotBase, addR .rbp .rcx,
            ld .rax (addr .rbp 8)]
        (ifNonzero .rax TB.fail TB.reduceCombine),
      -- 38 reduceCombine: fold resultSlot[r12] into r15 and advance r12 (or skip for leftSplit)
      blk (reduceCombineModeInstrs mode) (jump TB.reduceHead),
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
      blk #[] (cmpI .rax 3 .eq (TB.message .overflow) TB.fail4),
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
      messageBlock s .overflow,
      messageBlock s .trap,
      messageBlock s .abi,
      messageBlock s .notValue,
      messageBlock s .confine,
      messageBlock s .cloneErr,
      messageBlock s .futexErr,
      -- 78 madviseSharedCheck: advise C2 shared input iff sharedInputSize ≥ 2 MiB
      blk #[movI .rsi s.sharedInputSize, movI .rcx hugepageThreshold]
        (cmpR .rsi .rcx .unsignedLt TB.loopInit TB.madviseSharedSys),
      -- 79 madviseSharedSys: advisory madvise(sharedInputBase, sharedInputSize, MADV_HUGEPAGE)
      blk #[movI .rdi sharedInputBase, movI .rsi s.sharedInputSize,
            movI .rdx madvHugepage, movI .rax nrMadvise, .syscall]
        (jump TB.loopInit),
      -- 80 workerMadviseHeapCheck: advise worker heap arena iff regionArea ≥ 2 MiB
      blk #[movI .rsi L.regionArea, movI .rcx hugepageThreshold]
        (cmpR .rsi .rcx .unsignedLt TB.workerMadviseStackCheck TB.workerMadviseHeapSys),
      -- 81 workerMadviseHeapSys: advisory madvise(regionStart, regionArea, MADV_HUGEPAGE)
      blk #[movR .rdi .rbx, movI .rsi L.regionArea,
            movI .rdx madvHugepage, movI .rax nrMadvise, .syscall]
        (jump TB.workerMadviseStackCheck),
      -- 82 workerMadviseStackCheck: advise worker stack arena iff stackArea ≥ 2 MiB
      blk #[movI .rsi L.stackArea, movI .rcx hugepageThreshold]
        (cmpR .rsi .rcx .unsignedLt TB.workerCallInit TB.workerMadviseStackSys),
      -- 83 workerMadviseStackSys: advisory madvise(stackStart, stackArea, MADV_HUGEPAGE)
      blk #[movR .rdi .r15, movI .rcx (L.stackArea - scratch), subR .rdi .rcx,
            movI .rsi L.stackArea, movI .rdx madvHugepage, movI .rax nrMadvise, .syscall]
        (jump TB.workerCallInit),
      -- 84 workerCallInit: cx_init(regionStart_i, L.region, L.budget, 0, 0, 0)
      blk #[movR .rdi .rbx, movI .rsi L.region, movI .rdx L.budget,
            movI .rcx 0, movI .r8 0, movI .r9 0,
            movR .rsp .r15, .callExport initSymbol]
        (cmpR .rsp .r15 .ne TB.workerAbiErr TB.workerInitBack),
      -- 85..91 iterative bottom-up leftSplit tree reduction over resultSlot[0..r13-1]
      -- 85 lsInit: stride r12 := 1
      blk #[movI .r12 1] (jump TB.lsOuter),
      -- 86 lsOuter: while stride < nThreads
      blk #[] (cmpR .r12 .r13 .unsignedGe TB.lsDone TB.lsInnerInit),
      -- 87 lsInnerInit: pair left index r15 := 0
      blk #[movI .r15 0] (jump TB.lsInner),
      -- 88 lsInner: rax := i + stride; while i + stride < nThreads
      blk #[movR .rax .r15, addR .rax .r12]
        (cmpR .rax .r13 .unsignedGe TB.lsStepStride TB.lsCombine),
      -- 89 lsCombine: resultSlot[i] := op(resultSlot[i], resultSlot[i + stride]); i += 2 * stride
      blk (lsCombineInstrs mode) (jump TB.lsInner),
      -- 90 lsStepStride: stride <<= 1
      blk #[shlI .r12 1] (jump TB.lsOuter),
      -- 91 lsDone: r15 := resultSlot[0]; render
      blk #[movI .rbp slotBase, ld .r15 (addr .rbp 16)] (jump TB.render)
    ] }

theorem threadShell_valid_default :
    (threadShell { arity := 3, root := "cx_worker", reduce := .sum, layout := {}, data := fileBase }).valid = true := by
  decide +kernel

theorem threadShell_valid_xor :
    (threadShell { arity := 3, root := "cx_worker", reduce := .xor, layout := {}, data := fileBase }).valid = true := by
  decide +kernel

theorem threadShell_valid_leftSplitMix :
    (threadShell { arity := 3, root := "cx_worker", reduceMode := some .leftSplitMix, layout := {}, data := fileBase }).valid = true := by
  decide +kernel

theorem threadShell_valid_sharedInput :
    (threadShell { arity := 3, root := "cx_worker", reduce := .sum, layout := {}, data := fileBase,
                   sharedInputSize := 4096 }).valid = true := by
  decide +kernel

theorem threadShell_blocks_size (s : ThreadSpec) : (threadShell s).blocks.size = 92 := rfl

theorem threadShell_joinSlot_instrs (s : ThreadSpec) :
    ((threadShell s).blocks[TB.joinSlot]'(by rw [threadShell_blocks_size]; decide)).instructions =
      joinSlotInstrs := rfl

theorem threadShell_reduceCombine_instrs (s : ThreadSpec) :
    ((threadShell s).blocks[TB.reduceCombine]'(by rw [threadShell_blocks_size]; decide)).instructions =
      reduceCombineModeInstrs s.effectiveReduceMode := rfl

/-- Whether a `Shell.Instr` is `.syscall`. -/
def isSyscallInstr : Shell.Instr → Bool
  | .syscall => true
  | _ => false

/-- Whether a `Shell.Block` contains at least one `.syscall` instruction. -/
def blockHasSyscall (b : Shell.Block) : Bool :=
  b.instructions.toList.any isSyscallInstr

/-- The exact 10 block indices in `threadShell` permitted to contain a `.syscall` instruction:
startup confinement (`TB.start` = `prctl`, `TB.seccomp` = `seccomp`) and post-confinement
(`TB.spawnOne` = `clone`, `TB.threadExit` = `exit`, `TB.joinFutex` = `futex`,
`TB.exitGroup` = `exit_group`, `TB.writeSys` = `write`, and the three advisory
`madvise(MADV_HUGEPAGE)` blocks `TB.madviseSharedSys`, `TB.workerMadviseHeapSys`,
`TB.workerMadviseStackSys`). -/
def allowedSyscallBlocks : List Nat :=
  [TB.start, TB.seccomp, TB.spawnOne, TB.threadExit, TB.joinFutex, TB.exitGroup, TB.writeSys,
   TB.madviseSharedSys, TB.workerMadviseHeapSys, TB.workerMadviseStackSys]

/-- **Static AST Syscall-Block Confinement (`threadShell_syscall_blocks_confined`)**:
for ANY `ThreadSpec`, EVERY block at index `idx` in `(threadShell s).blocks` containing a
`.syscall` instruction is one of the exact 10 documented syscall blocks in `allowedSyscallBlocks`
(zero stray syscalls anywhere in the emitted shell). -/
theorem threadShell_syscall_blocks_confined (s : ThreadSpec) (idx : Nat)
    (hi : idx < (threadShell s).blocks.size)
    (hsys : blockHasSyscall ((threadShell s).blocks[idx]'hi) = true) :
    idx ∈ allowedSyscallBlocks := by
  have hlt : idx < 92 := hi
  have hnot : ∀ (v : Nat) (hv : v < 92),
      v ∉ allowedSyscallBlocks →
      blockHasSyscall ((threadShell s).blocks[v]'hv) = false := by
    intro v hv hni
    rcases s with ⟨arity, root, red, redM, L, data, shSz⟩
    have hreduce_false : ∀ m : ReduceMode, blockHasSyscall (blk (reduceCombineModeInstrs m) (jump TB.reduceHead)) = false := by
      intro m; cases m <;> rfl
    have hls_false : ∀ m : ReduceMode, blockHasSyscall (blk (lsCombineInstrs m) (jump TB.lsInner)) = false := by
      intro m; cases m <;> rfl
    have hmsg_false : ∀ m : ThreadMessage,
        blockHasSyscall (messageBlock { arity, root, reduce := red, reduceMode := redM, layout := L, data, sharedInputSize := shSz } m) = false := by
      intro m; rfl
    match v, hv with
    | 0, _ | 1, _ | 12, _ | 26, _ | 31, _ | 42, _ | 44, _ | 79, _ | 81, _ | 83, _ =>
        exact False.elim (hni (by decide))
    | 38, _ => exact hreduce_false (ThreadSpec.effectiveReduceMode { arity, root, reduce := red, reduceMode := redM, layout := L, data, sharedInputSize := shSz })
    | 89, _ => exact hls_false (ThreadSpec.effectiveReduceMode { arity, root, reduce := red, reduceMode := redM, layout := L, data, sharedInputSize := shSz })
    | 66, _ => exact hmsg_false .count
    | 67, _ => exact hmsg_false .numeral
    | 68, _ => exact hmsg_false .threads
    | 69, _ => exact hmsg_false .heap
    | 70, _ => exact hmsg_false .stack
    | 71, _ => exact hmsg_false .overflow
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
    | 62, _ | 63, _ | 64, _ | 65, _ | 78, _ | 80, _ | 82, _ | 84, _ | 85, _
    | 86, _ | 87, _ | 88, _ | 90, _ | 91, _ => rfl
    | _ + 92, hv => exact absurd hv (by omega)
  by_cases hmem : idx ∈ allowedSyscallBlocks
  · exact hmem
  · have hf := hnot idx hlt hmem
    exact False.elim (Bool.noConfusion (hsys.symm.trans hf))

/-- Whether a `Shell.Instr` invokes `mxcsrInitSymbol` (`__ixcc_ldmxcsr`). -/
def isMxcsrInitCall : Shell.Instr → Bool
  | .callExport sym => sym == mxcsrInitSymbol
  | _ => false

/-- Check whether a `Shell.Instr` belongs to the integer-only non-MXCSR opcode subset.
Checking the opcode mnemonic (rather than raw 64-bit immediate data bytes) matches decoded
x86-64 instruction boundaries. -/
def isSafeNonMxcsrInstr : Shell.Instr → Bool
  | .syscall | .ud2 | .callExport _ => true
  | .instr (.call _) => true
  | .instr (.op op _) =>
      match op.mn with
      | .mov | .movzx | .lea | .add | .sub | .xor | .or | .and | .imul | .mul | .div | .shl | .shr
      | .cmp | .test | .ret => true
      | _ => false
  | .instr _ => false

private theorem isSafe_mov (w : Width) (r : GPR) (src : MoveSource) :
    isSafeNonMxcsrInstr (ins (X86.Instr.mov w r src)) = true := by
  cases src with
  | reg => cases w <;> rfl
  | imm v =>
      cases w <;> simp only [ins, X86.Instr.mov, X86.Instr.ofRow, movImmRow] <;>
        (repeat' split) <;> rfl

private theorem isSafe_alu (op : AluOp) (w : Width) (r : GPR) (src : AluSource) :
    isSafeNonMxcsrInstr (ins (X86.Instr.alu op w r src)) = true := by
  cases src with
  | reg => cases op <;> cases w <;> rfl
  | imm v =>
      cases op <;> cases w <;> simp only [ins, X86.Instr.alu, X86.Instr.ofRow, aluImmRow] <;>
        (repeat' split) <;> rfl

private theorem isSafe_ld (w : Width) (d : GPR) (a : MemAddr) :
    isSafeNonMxcsrInstr (ins (X86.Instr.load w d a)) = true := by
  cases w <;> rfl

private theorem isSafe_st (w : Width) (a : MemAddr) (s : GPR) :
    isSafeNonMxcsrInstr (ins (X86.Instr.store w a s)) = true := by
  cases w <;> rfl

private theorem isSafe_list_all {xs : List Shell.Instr}
    (h : xs.all isSafeNonMxcsrInstr = true) :
    xs.toArray.all isSafeNonMxcsrInstr = true := by
  simp only [Array.all_eq_true, List.all_eq_true] at h ⊢
  intro i hi
  exact h _ (List.getElem_mem hi)

private theorem isSafe_cons {x : Shell.Instr} {xs : List Shell.Instr}
    (hx : isSafeNonMxcsrInstr x = true) (hxs : xs.all isSafeNonMxcsrInstr = true) :
    (x :: xs).all isSafeNonMxcsrInstr = true := by
  simp [List.all_cons, hx, hxs]

private theorem isSafe_nil : ([] : List Shell.Instr).all isSafeNonMxcsrInstr = true := rfl

private theorem isSafe_lea (d : GPR) (a : MemAddr) :
    isSafeNonMxcsrInstr (ins (X86.Instr.lea d a)) = true := rfl

private theorem isSafe_imul (d r : GPR) :
    isSafeNonMxcsrInstr (ins (X86.Instr.imul .w64 d r)) = true := rfl

private theorem isMxcsr_cons {x : Shell.Instr} {xs : List Shell.Instr}
    (hx : isMxcsrInitCall x = false) (hxs : xs.any isMxcsrInitCall = false) :
    (x :: xs).any isMxcsrInitCall = false := by
  simp [List.any_cons, hx, hxs]

private theorem isMxcsr_list_false {xs : List Shell.Instr}
    (h : xs.any isMxcsrInitCall = false) :
    xs.toArray.any isMxcsrInitCall = false := by
  cases ha : xs.toArray.any isMxcsrInitCall with
  | false => rfl
  | true =>
      obtain ⟨i, hi, hti⟩ := Array.any_eq_true.mp ha
      have hmem : xs.toArray[i]'hi ∈ xs := List.getElem_mem hi
      rw [List.any_eq_false] at h
      exact False.elim (h _ hmem hti)

private theorem isSafe_movI (r : GPR) (v : Nat) : isSafeNonMxcsrInstr (movI r v) = true := isSafe_mov ..
private theorem isSafe_movR (d s : GPR) : isSafeNonMxcsrInstr (movR d s) = true := isSafe_mov ..
private theorem isSafe_ld' (d : GPR) (a : MemAddr) : isSafeNonMxcsrInstr (ld d a) = true := isSafe_ld ..
private theorem isSafe_ld32 (d : GPR) (a : MemAddr) : isSafeNonMxcsrInstr (ld32 d a) = true := isSafe_ld ..
private theorem isSafe_ld8 (d : GPR) (a : MemAddr) : isSafeNonMxcsrInstr (ld8 d a) = true := isSafe_ld ..
private theorem isSafe_st' (a : MemAddr) (s : GPR) : isSafeNonMxcsrInstr (st a s) = true := isSafe_st ..
private theorem isSafe_st8 (a : MemAddr) (s : GPR) : isSafeNonMxcsrInstr (st8 a s) = true := isSafe_st ..
private theorem isSafe_addI (r : GPR) (v : Nat) : isSafeNonMxcsrInstr (addI r v) = true := isSafe_alu ..
private theorem isSafe_subI (r : GPR) (v : Nat) : isSafeNonMxcsrInstr (subI r v) = true := isSafe_alu ..
private theorem isSafe_addR (d s : GPR) : isSafeNonMxcsrInstr (addR d s) = true := isSafe_alu ..
private theorem isSafe_subR (d s : GPR) : isSafeNonMxcsrInstr (subR d s) = true := isSafe_alu ..
private theorem isSafe_xorR (d s : GPR) : isSafeNonMxcsrInstr (xorR d s) = true := isSafe_alu ..
private theorem isSafe_imulR (d s : GPR) : isSafeNonMxcsrInstr (imulR d s) = true := isSafe_imul ..
private theorem isSafe_shlI (r : GPR) (n : Nat) : isSafeNonMxcsrInstr (shlI r n) = true := rfl
private theorem isSafe_shrI (r : GPR) (n : Nat) : isSafeNonMxcsrInstr (shrI r n) = true := rfl
private theorem isSafe_callBlk (b : Nat) : isSafeNonMxcsrInstr (callBlk b) = true := rfl

private theorem isSafe_messageBlock (s : ThreadSpec) (m : ThreadMessage) :
    (messageBlock s m).instructions.all isSafeNonMxcsrInstr = true := by
  unfold messageBlock blk
  apply isSafe_list_all
  exact isSafe_cons (isSafe_movI ..) (isSafe_cons (isSafe_movI ..) (isSafe_cons (isSafe_movI ..) isSafe_nil))

private theorem isSafe_syscall : isSafeNonMxcsrInstr .syscall = true := rfl
private theorem isSafe_ud2 : isSafeNonMxcsrInstr .ud2 = true := rfl
private theorem isSafe_callExport (s : String) : isSafeNonMxcsrInstr (.callExport s) = true := rfl

local macro "prove_safe_instrs" : tactic =>
  `(tactic| (
    apply isSafe_list_all
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      isSafe_movI, isSafe_movR, isSafe_ld', isSafe_ld32, isSafe_ld8, isSafe_st', isSafe_st8,
      isSafe_addI, isSafe_subI, isSafe_addR, isSafe_subR, isSafe_xorR, isSafe_imulR,
      isSafe_shlI, isSafe_shrI, isSafe_callBlk, isSafe_lea, isSafe_mov, isSafe_alu,
      isSafe_ld, isSafe_st, isSafe_syscall, isSafe_ud2, isSafe_callExport, and_self]
    try decide))

/-- Every instruction in every block of `threadShell s` belongs strictly to the integer-only
non-FPU opcode subset (never mutating `MXCSR` or x87/AMX state directly), and `ldmxcsrStubBytes`
is the sole `0F AE /2` (`ldmxcsr 0x00001F80`) emitter in the executable. -/
theorem threadShell_no_inline_mxcsr_mutation (s : ThreadSpec) :
    (threadShell s).blocks.all (fun b =>
      b.instructions.all isSafeNonMxcsrInstr) = true := by
  have hok : ∀ i : Nat, (hi : i < (threadShell s).blocks.size) →
      ((threadShell s).blocks[i]'hi).instructions.all isSafeNonMxcsrInstr = true := by
    intro i hi
    have hlt : i < 92 := hi
    rcases s with ⟨arity, root, red, redM, L, data, shSz⟩
    have hred : ∀ m : ReduceMode,
        (reduceCombineModeInstrs m).all isSafeNonMxcsrInstr = true := by
      intro m; cases m <;> prove_safe_instrs
    have hls : ∀ m : ReduceMode,
        (lsCombineInstrs m).all isSafeNonMxcsrInstr = true := by
      intro m; cases m <;> prove_safe_instrs
    match i, hlt with
    | 38, _ => exact hred _
    | 89, _ => exact hls _
    | 66, _ => exact isSafe_messageBlock _ .count
    | 67, _ => exact isSafe_messageBlock _ .numeral
    | 68, _ => exact isSafe_messageBlock _ .threads
    | 69, _ => exact isSafe_messageBlock _ .heap
    | 70, _ => exact isSafe_messageBlock _ .stack
    | 71, _ => exact isSafe_messageBlock _ .overflow
    | 72, _ => exact isSafe_messageBlock _ .trap
    | 73, _ => exact isSafe_messageBlock _ .abi
    | 74, _ => exact isSafe_messageBlock _ .notValue
    | 75, _ => exact isSafe_messageBlock _ .confine
    | 76, _ => exact isSafe_messageBlock _ .cloneErr
    | 77, _ => exact isSafe_messageBlock _ .futexErr
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
    | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _
    | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _
    | 32, _ | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ | 39, _ | 40, _ | 41, _ | 42, _
    | 43, _ | 44, _ | 45, _ | 46, _ | 47, _ | 48, _ | 49, _ | 50, _ | 51, _ | 52, _
    | 53, _ | 54, _ | 55, _ | 56, _ | 57, _ | 58, _ | 59, _ | 60, _ | 61, _ | 62, _
    | 63, _ | 64, _ | 65, _ | 78, _ | 79, _ | 80, _ | 81, _ | 82, _ | 83, _ | 84, _
    | 85, _ | 86, _ | 87, _ | 88, _ | 90, _ | 91, _ => prove_safe_instrs
    | _ + 92, hv => exact absurd hv (by omega)
  rw [Array.all_eq_true]
  intro i hi
  exact hok i hi

/-- Both `TB.start` (main thread entry) and `TB.workerRun` (every worker thread entry)
execute `.callExport mxcsrInitSymbol` (`ldmxcsr 0x1F80`) as instruction `0`. -/
theorem threadShell_mxcsr_init_at_entries (s : ThreadSpec) :
    ((threadShell s).blocks[TB.start]'(by rw [threadShell_blocks_size]; decide)).instructions[0]? =
      some (.callExport mxcsrInitSymbol) ∧
    ((threadShell s).blocks[TB.workerRun]'(by rw [threadShell_blocks_size]; decide)).instructions[0]? =
      some (.callExport mxcsrInitSymbol) :=
  ⟨rfl, rfl⟩

/-- `TB.start` and `TB.workerRun` are the sole call sites of `mxcsrInitSymbol` in `threadShell`
(provided `s.root ≠ mxcsrInitSymbol`, enforced by `writeChecked`). -/
theorem threadShell_mxcsr_init_only_at_entries (s : ThreadSpec) (hrootNe : s.root ≠ mxcsrInitSymbol)
    (idx : Nat) (hi : idx < (threadShell s).blocks.size)
    (hcall : ((threadShell s).blocks[idx]'hi).instructions.any isMxcsrInitCall = true) :
    idx = TB.start ∨ idx = TB.workerRun := by
  have hlt : idx < 92 := hi
  have hnot : ∀ (v : Nat) (hv : v < 92), v ≠ TB.start → v ≠ TB.workerRun →
      ((threadShell s).blocks[v]'hv).instructions.any isMxcsrInitCall = false := by
    intro v hv h0 h16
    rcases s with ⟨arity, root, red, redM, L, data, shSz⟩
    have hrootBeq : isMxcsrInitCall (.callExport root) = false := beq_false_of_ne hrootNe
    have hred : ∀ m : ReduceMode, (reduceCombineModeInstrs m).any isMxcsrInitCall = false := by
      intro m; cases m <;> apply isMxcsr_list_false <;>
        repeat (first | exact isMxcsr_cons rfl _ | rfl)
    have hls : ∀ m : ReduceMode, (lsCombineInstrs m).any isMxcsrInitCall = false := by
      intro m; cases m <;> apply isMxcsr_list_false <;>
        repeat (first | exact isMxcsr_cons rfl _ | rfl)
    have hm : ∀ m : ThreadMessage,
        (messageBlock { arity, root, reduce := red, reduceMode := redM, layout := L, data, sharedInputSize := shSz } m).instructions.any isMxcsrInitCall = false := by
      intro m; apply isMxcsr_list_false
      repeat (first | exact isMxcsr_cons rfl _ | rfl)
    match v, hv with
    | 0, _ => exact absurd rfl h0
    | 16, _ => exact absurd rfl h16
    | 38, _ => exact hred _
    | 89, _ => exact hls _
    | 66, _ => exact hm .count
    | 67, _ => exact hm .numeral
    | 68, _ => exact hm .threads
    | 69, _ => exact hm .heap
    | 70, _ => exact hm .stack
    | 71, _ => exact hm .overflow
    | 72, _ => exact hm .trap
    | 73, _ => exact hm .abi
    | 74, _ => exact hm .notValue
    | 75, _ => exact hm .confine
    | 76, _ => exact hm .cloneErr
    | 77, _ => exact hm .futexErr
    | 18, _ =>
        apply isMxcsr_list_false
        dsimp only
        simp [isMxcsrInitCall, movR, movI, ld, ins, addr]
        exact hrootNe
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
    | 12, _ | 13, _ | 14, _ | 15, _ | 17, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _
    | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ | 32, _ | 33, _
    | 34, _ | 35, _ | 36, _ | 37, _ | 39, _ | 40, _ | 41, _ | 42, _ | 43, _ | 44, _
    | 45, _ | 46, _ | 47, _ | 48, _ | 49, _ | 50, _ | 51, _ | 52, _ | 53, _ | 54, _
    | 55, _ | 56, _ | 57, _ | 58, _ | 59, _ | 60, _ | 61, _ | 62, _ | 63, _ | 64, _
    | 65, _ | 78, _ | 79, _ | 80, _ | 81, _ | 82, _ | 83, _ | 84, _ | 85, _ | 86, _
    | 87, _ | 88, _ | 90, _ | 91, _ =>
        apply isMxcsr_list_false
        repeat (first | exact isMxcsr_cons rfl _ | rfl)
    | _ + 92, hv => exact absurd hv (by omega)
  by_cases h0 : idx = TB.start
  · exact .inl h0
  · by_cases h16 : idx = TB.workerRun
    · exact .inr h16
    · exact False.elim (Bool.noConfusion (hcall.symm.trans (hnot idx hlt h0 h16)))

/-! ## Multi-PHDR ELF64 Independent Reader, Frame & Certified Emitter -/

/-- Maximum ELF64 program headers accepted by `parseMultiPhdr` (covers `maxSupportedThreads = 64`:
`1` RX file + `1` optional `.rodata` + `1` ctrl + `2 * 64` per-thread stack/heap + `PT_NOTE` +
`PT_GNU_STACK` = `133 ≤ 256`). -/
def maxThreadProgramHeaders : Nat := 256

/-- Independent ELF64 executable header and program-header reader supporting up to
`maxThreadProgramHeaders` (`256`) program headers for per-thread unmapped guard-page `PT_LOAD`
layouts, reusing `ELFRead.header` and `Exe.Read.programHeader` directly. -/
def parseMultiPhdr (bytes : ByteArray) : Option Read.View := do
  let h ← ELFRead.header bytes
  ELFRead.require (h.programEntrySize == 56 && decide (h.programCount ≤ maxThreadProgramHeaders) &&
    decide (h.programOffset + 56 * h.programCount ≤ bytes.size))
  let programs ← (List.range h.programCount).mapM fun i =>
    Read.programHeader bytes (h.programOffset + 56 * i)
  return { header := h, programs }

/-- `parseMultiPhdr` strictly extends `Exe.Read.parse` (identical on all ELFs with `≤ 16` headers). -/
theorem parseMultiPhdr_of_parse {bytes : ByteArray} {view : Read.View}
    (h : Read.parse bytes = some view) : parseMultiPhdr bytes = some view := by
  unfold Read.parse at h
  simp only [Read.mul56_eq] at h
  unfold parseMultiPhdr
  cases hhdr : ELFRead.header bytes with
  | none =>
      rw [hhdr] at h
      simp at h
  | some hdr =>
      rw [hhdr] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h ⊢
      cases hreq : (hdr.programEntrySize == 56 && decide (hdr.programCount ≤ 16) &&
          decide (hdr.programOffset + 56 * hdr.programCount ≤ bytes.size)) with
      | false =>
          rw [hreq] at h
          simp [ELFRead.require] at h
      | true =>
          rw [hreq] at h
          have hreq' := hreq
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreq'
          have hreq2 : (hdr.programEntrySize == 56 &&
              decide (hdr.programCount ≤ maxThreadProgramHeaders) &&
              decide (hdr.programOffset + 56 * hdr.programCount ≤ bytes.size)) = true := by
            have hm : maxThreadProgramHeaders = 256 := rfl
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
            exact ⟨⟨hreq'.1.1, by omega⟩, hreq'.2⟩
          rw [hreq2]
          simp only [ELFRead.require, ↓reduceIte, Option.bind_some] at h ⊢
          exact h

/-- Structural check of a multi-thread ELF64 file against its plan using `parseMultiPhdr`. -/
def checkThreadFor (f : Frame) (object : ByteArray) (pl : Plan) (bytes : ByteArray) : Bool :=
  let p := pl.placement
  match parseMultiPhdr bytes, ELFRead.parse object with
  | some view, some parsed =>
    view.header == expectedHeaderFor (programCountWith f.segments.length p.hasRodata) p &&
      view.programs == expectedProgramsFor f.segments p &&
      bytes.size == p.fileSize &&
      gapsZero bytes p &&
      ((parsed.sections[3]?).map (·.data)).any (fun note => ELFRead.slice bytes p.noteOffset p.noteSize == some note) &&
      ELFRead.slice bytes p.textOffset p.textSize == some parsed.text &&
      rodataMatches f.segments parsed p bytes &&
      ELFRead.slice bytes p.dataOffset p.dataSize == some (f.data (fileBase + p.dataOffset)) &&
      ELFRead.slice bytes p.shellOffset p.shellSize == some pl.shell &&
      pl.calls.map (·.symbol) == f.exports &&
      pl.calls.all (callLands object bytes p)
  | _, _ => false

/-- The facts established by `checkThreadFor` (matching `X86.Exe.FieldsFor` with `parseMultiPhdr`). -/
structure FieldsThread (f : Frame) (object : ByteArray) (pl : Plan) (bytes : ByteArray) : Prop where
  header : ∃ view, parseMultiPhdr bytes = some view ∧
    view.header = expectedHeaderFor (programCountWith f.segments.length pl.placement.hasRodata) pl.placement ∧
    view.programs = expectedProgramsFor f.segments pl.placement
  size : bytes.size = pl.placement.fileSize
  gaps : gapsZero bytes pl.placement = true
  text : ∃ parsed, ELFRead.parse object = some parsed ∧
    ELFRead.slice bytes pl.placement.textOffset pl.placement.textSize = some parsed.text
  rodata : RodataValid f.segments object pl bytes
  data : ELFRead.slice bytes pl.placement.dataOffset pl.placement.dataSize =
    some (f.data (fileBase + pl.placement.dataOffset))
  shell : ELFRead.slice bytes pl.placement.shellOffset pl.placement.shellSize = some pl.shell
  calls : pl.calls.map (·.symbol) = f.exports
  lands : ∀ c ∈ pl.calls, ∃ offset, ELF.symbol? object c.symbol = some offset ∧
    Read.callTarget bytes fileBase c.field = some ((fileBase + pl.placement.textOffset + offset : Nat) : Int)

theorem checkThreadFor_sound {f : Frame} {object : ByteArray} {pl : Plan} {bytes : ByteArray}
    (h : checkThreadFor f object pl bytes = true) : FieldsThread f object pl bytes := by
  unfold checkThreadFor at h
  split at h
  · rename_i view parsed hv ho
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hp⟩, hs⟩, hg⟩, _⟩, ht⟩, hro⟩, hd⟩, hsh⟩, hc⟩, hl⟩ := h
    refine ⟨⟨view, hv, hh, hp⟩, hs, hg, ⟨parsed, ho, ht⟩, rodataMatches_sound ho hro, hd, hsh, hc, ?_⟩
    intro c hm
    have := hl c hm
    unfold callLands at this
    split at this
    · rename_i offset hsym
      exact ⟨offset, hsym, by simpa using this⟩
    · simp at this
  · simp at h

/-- A checked multi-PHDR executable of frame `f` for `object` (without shared input). -/
structure ThreadChecked (f : Frame) (object : ByteArray) where
  bytes : ByteArray
  plan : Plan
  valid : ∃ parts, objectPartsFor object f.exports = .ok parts ∧ planFor f parts = .ok plan ∧
    FieldsThread f object plan bytes

/-- Write the multi-PHDR executable of frame `f` for `object` and verify it via `checkThreadFor`. -/
def writeThreadFor (f : Frame) (object : ByteArray) : Except Error (ThreadChecked f object) :=
  match hp : objectPartsFor object f.exports with
  | .error e => .error e
  | .ok parts =>
    match hq : planFor f parts with
    | .error e => .error e
    | .ok pl =>
      let bytes := assembleFor f parts pl
      if hv : checkThreadFor f object pl bytes = true then
        .ok { bytes, plan := pl, valid := ⟨parts, hp, hq, checkThreadFor_sound hv⟩ }
      else .error .invalidExecutable

/-! ## C2 Read-Only Shared Input `PT_LOAD` (`PF_R`) Segment Support -/

/-- Normalize an optional C2 frozen read-only shared input: an empty `ByteArray` needs no `PT_LOAD`. -/
def normalizeSharedInput : Option ByteArray → Option ByteArray
  | some bs => if bs.size == 0 then none else some bs
  | none => none

/-- File placement of an optional C2 read-only shared input `PT_LOAD` (`PF_R`) mapped at
`sharedInputBase` (`0x0200_0000_0000`). Placed strictly AFTER the RX file `PT_LOAD` (`p.fileSize`)
on a 4 KiB page boundary so frozen user input bytes are NEVER mapped executable or writable. -/
structure SharedInputPlan where
  offset : Nat
  size : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- The shared read-only input `PT_LOAD` (`alignUp shSize 0x1000` bytes mapped at `sharedInputBase`)
and the RW segment `(address, n)` do not overlap. -/
def sharedInputApart (shSize : Nat) (segment : Nat × Nat) : Bool :=
  decide (sharedInputBase + alignUp shSize 0x1000 ≤ segment.1) ||
    decide (segment.1 + segment.2 ≤ sharedInputBase)

/-- Total ELF64 program headers for `segments` RW segments, optional `.rodata`, and optional C2
read-only shared input segment. -/
def threadProgramCount (segments : Nat) (hasRodata hasShared : Bool) : Nat :=
  programCountWith segments hasRodata + if hasShared then 1 else 0

/-- ELF64 header + program-header table byte size with optional `.rodata` and shared input. -/
def threadHeadersSize (segments : Nat) (hasRodata hasShared : Bool) : Nat :=
  64 + threadProgramCount segments hasRodata hasShared * 56

/-- Program headers for a multi-thread executable with optional `.rodata` (`PF_R` at `rodataBase`)
and optional C2 frozen read-only shared input (`PF_R = 4` at `sharedInputBase`, strictly
non-writable and non-executable). The RX file `PT_LOAD` segment spans `rxFileSize p` so it maps
both `pl.shell` and the immediately following verified `ldmxcsrStubBytes`. -/
def threadProgramHeaders (segments : List (Nat × Nat)) (p : Placement)
    (shared? : Option SharedInputPlan := none) :
    List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(1, 5, 0, fileBase, rxFileSize p, rxFileSize p, 0x1000)] ++
    (if p.hasRodata then [(1, 4, p.rodataOffset, rodataBase, p.rodataSize, p.rodataSize, 0x1000)] else []) ++
    (match shared? with
     | some sh => [(1, 4, sh.offset, sharedInputBase, sh.size, sh.size, 0x1000)]
     | none => []) ++
    segments.map (fun (address, size) => (1, 6, 0, address, 0, size, 0x1000)) ++
    [(4, 4, p.noteOffset, fileBase + p.noteOffset, p.noteSize, p.noteSize, 4),
     (0x6474e551, 6, 0, 0, 0, 0, 16)]

/-- Expected decoded `Read.ProgramHeader`s for `threadProgramHeaders`. -/
def expectedThreadPrograms (segments : List (Nat × Nat)) (p : Placement)
    (shared? : Option SharedInputPlan := none) : List Read.ProgramHeader :=
  (threadProgramHeaders segments p shared?).map
    fun (kind, flags, offset, address, fileSize, memorySize, alignment) =>
      ⟨kind, flags, offset, address, address, fileSize, memorySize, alignment⟩

/-- Complete membership characterization of `threadProgramHeaders`, covering RX file (including
`ldmxcsrStubBytes`), optional `.rodata`, optional C2 `PF_R` shared input, all RW segments,
`PT_NOTE`, and `PT_GNU_STACK`. -/
theorem threadProgramHeaders_mem_iff {segments : List (Nat × Nat)} {p : Placement}
    {shared? : Option SharedInputPlan} {h : Nat × Nat × Nat × Nat × Nat × Nat × Nat} :
    h ∈ threadProgramHeaders segments p shared? ↔
      h = (1, 5, 0, fileBase, rxFileSize p, rxFileSize p, 0x1000) ∨
      (p.hasRodata = true ∧ h = (1, 4, p.rodataOffset, rodataBase, p.rodataSize, p.rodataSize, 0x1000)) ∨
      (∃ sh, shared? = some sh ∧ h = (1, 4, sh.offset, sharedInputBase, sh.size, sh.size, 0x1000)) ∨
      (∃ seg ∈ segments, h = (1, 6, 0, seg.1, 0, seg.2, 0x1000)) ∨
      h = (4, 4, p.noteOffset, fileBase + p.noteOffset, p.noteSize, p.noteSize, 4) ∨
      h = (0x6474e551, 6, 0, 0, 0, 0, 16) := by
  unfold threadProgramHeaders
  have hseg : (∃ a b, (a, b) ∈ segments ∧ (1, 6, 0, a, 0, b, 0x1000) = h) ↔
      (∃ a b, (a, b) ∈ segments ∧ h = (1, 6, 0, a, 0, b, 0x1000)) := by
    constructor <;> rintro ⟨a, b, hab, rfl⟩ <;> exact ⟨a, b, hab, rfl⟩
  cases hro : p.hasRodata <;> cases shared? <;>
    simp [List.mem_append, List.mem_cons, List.mem_map, hseg]

/-- Plan a multi-thread executable with `ldmxcsrStubBytes` (mapped at `mxcsrStubOffset p`) and
optional C2 frozen read-only shared input `ByteArray`. -/
def planThreadFor (f : Frame) (parts : ObjectParts) (sharedInput : Option ByteArray := none) :
    Except Error (Plan × Option SharedInputPlan) := do
  let shNorm := normalizeSharedInput sharedInput
  let hasShared := shNorm.isSome
  unless segmentsOk f.segments do throw .segments
  if let some shBytes := shNorm then
    unless shBytes.size ≤ maxSharedInputBytes &&
        sharedInputBase + alignUp shBytes.size 0x1000 ≤ sharedInputEnd do
      throw (.tooLarge shBytes.size)
  let roSize := (parts.rodata.map ByteArray.size).getD 0
  let hasRodata := decide (0 < roSize)
  let noteOffset := threadHeadersSize f.segments.length hasRodata hasShared
  let textOffset := alignUp (noteOffset + parts.note.size) 64
  let rodataOffset := rodataOffsetFor hasRodata (textOffset + parts.text.size)
  let dataOffset := dataOffsetFor hasRodata (rodataOffset + roSize)
  let data := f.data (fileBase + dataOffset)
  let shellOffset := alignUp (dataOffset + data.size) 16
  let program := f.code (fileBase + dataOffset)
  let encoded ← (Shell.encode program).mapError Error.shell
  let placement : Placement :=
    { noteOffset, noteSize := parts.note.size, textOffset, textSize := parts.text.size,
      rodataOffset, rodataSize := roSize,
      dataOffset, dataSize := data.size, shellOffset, shellSize := encoded.text.size }
  let rxSize := rxFileSize placement
  unless f.segments.all (apart rxSize) &&
      decide (fileBase + rxSize ≤ rodataBase) do
    throw (.tooLarge rxSize)
  if let some shBytes := shNorm then
    unless f.segments.all (sharedInputApart shBytes.size) do
      throw (.tooLarge shBytes.size)
  unless !hasRodata || (decide (rodataBase + alignUp roSize 0x1000 ≤ dataBase) &&
      f.segments.all (rodataApart roSize)) do
    throw (.tooLarge rxSize)
  let mut text := encoded.text
  let mut calls := []
  for (field, symbol) in encoded.exportCalls do
    let targetAbs :=
      if symbol == mxcsrInitSymbol then some (mxcsrStubOffset placement)
      else (parts.offsets.lookup symbol).map (textOffset + ·)
    let some targetFile := targetAbs | throw (.missingExport symbol)
    let displacement := Int.ofNat targetFile - Int.ofNat (shellOffset + field + 4)
    unless Encode.fitsSigned32 displacement do throw .contract
    text ← (Encode.patchSigned32 text field displacement).mapError fun _ => .contract
    calls := calls ++ [{ symbol, field := shellOffset + field, ret := fileBase + shellOffset + field + 4 }]
  let syscalls := (Shell.syscallOffsets program encoded).map (shellOffset + ·)
  let shPlan? := shNorm.map fun shBytes =>
    { offset := alignUp rxSize 0x1000, size := shBytes.size }
  return ({ placement, shell := text, calls, syscalls }, shPlan?)

/-- Assemble a multi-thread executable with `ldmxcsrStubBytes` placed right after `pl.shell`
and optional C2 read-only shared input segment appended on a 4 KiB page boundary strictly past
the RX file `PT_LOAD`. -/
def assembleThreadFor (f : Frame) (parts : ObjectParts) (pl : Plan)
    (shared? : Option (SharedInputPlan × ByteArray) := none) : ByteArray :=
  let p := pl.placement
  let hasShared := shared?.isSome
  let shPlan? := shared?.map Prod.fst
  let headers := headerBytesFor (threadProgramCount f.segments.length p.hasRodata hasShared) p ++
    (threadProgramHeaders f.segments p shPlan?).flatMap programHeaderBytes
  let withNote := padTo headers p.noteOffset ++ parts.note.toList
  let withText := padTo withNote p.textOffset ++ parts.text.toList
  let withRodata := match parts.rodata with
    | some ro => if 0 < ro.size then padTo withText p.rodataOffset ++ ro.toList else withText
    | none => withText
  let withData := padTo withRodata p.dataOffset ++ (f.data (fileBase + p.dataOffset)).toList
  let withShell := padTo withData p.shellOffset ++ pl.shell.toList
  let withStub := withShell ++ ldmxcsrStubBytes.toList
  match shared? with
  | none => ⟨withStub.toArray⟩
  | some (shPlan, shBytes) =>
      ⟨(padTo withStub shPlan.offset ++ shBytes.toList).toArray⟩

/-- Check that the RX stub bound and optional C2 read-only shared input `PT_LOAD` placement,
bounds, zero gap, and byte slice match `sharedInput` exactly. -/
def sharedInputMatches (segments : List (Nat × Nat)) (sharedInput : Option ByteArray)
    (sharedPlan? : Option SharedInputPlan) (p : Placement) (bytes : ByteArray) : Bool :=
  match normalizeSharedInput sharedInput, sharedPlan? with
  | none, none =>
      bytes.size == rxFileSize p &&
      decide (fileBase + rxFileSize p ≤ rodataBase)
  | some shBytes, some sh =>
      decide (0 < sh.size) &&
      sh.offset == alignUp (rxFileSize p) 0x1000 &&
      sh.offset % 0x1000 == 0 &&
      bytes.size == sh.offset + sh.size &&
      zerosBetween bytes (rxFileSize p) sh.offset &&
      decide (fileBase + rxFileSize p ≤ rodataBase) &&
      (!p.hasRodata || decide (rodataBase + alignUp p.rodataSize 0x1000 ≤ dataBase)) &&
      decide (sharedInputBase + alignUp sh.size 0x1000 ≤ sharedInputEnd) &&
      segments.all (sharedInputApart sh.size) &&
      ELFRead.slice bytes sh.offset sh.size == some shBytes
  | _, _ => false

/-- Proposition established by `sharedInputMatches`. -/
def SharedInputValid (segments : List (Nat × Nat)) (sharedInput : Option ByteArray)
    (sharedPlan? : Option SharedInputPlan) (p : Placement) (bytes : ByteArray) : Prop :=
  match normalizeSharedInput sharedInput, sharedPlan? with
  | none, none =>
      bytes.size = rxFileSize p ∧
      fileBase + rxFileSize p ≤ rodataBase
  | some shBytes, some sh =>
      0 < sh.size ∧
      sh.offset = alignUp (rxFileSize p) 0x1000 ∧
      sh.offset % 0x1000 = 0 ∧
      bytes.size = sh.offset + sh.size ∧
      zerosBetween bytes (rxFileSize p) sh.offset = true ∧
      fileBase + rxFileSize p ≤ rodataBase ∧
      (p.hasRodata = true → rodataBase + alignUp p.rodataSize 0x1000 ≤ dataBase) ∧
      sharedInputBase + alignUp sh.size 0x1000 ≤ sharedInputEnd ∧
      segments.all (sharedInputApart sh.size) = true ∧
      ELFRead.slice bytes sh.offset sh.size = some shBytes
  | _, _ => False

theorem sharedInputMatches_sound {segments : List (Nat × Nat)} {sharedInput : Option ByteArray}
    {sharedPlan? : Option SharedInputPlan} {p : Placement} {bytes : ByteArray}
    (h : sharedInputMatches segments sharedInput sharedPlan? p bytes = true) :
    SharedInputValid segments sharedInput sharedPlan? p bytes := by
  unfold sharedInputMatches at h
  unfold SharedInputValid
  cases hnorm : normalizeSharedInput sharedInput <;> cases hsp : sharedPlan? <;>
    simp only [hnorm, hsp] at h ⊢
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact h
  · simp at h
  · simp at h
  · rename_i shBytes sh
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpos, hoff⟩, hmod⟩, hsz⟩, hz⟩, hfile⟩, hro⟩, hhi⟩, hap⟩, hsl⟩ := h
    refine ⟨hpos, hoff, hmod, hsz, hz, hfile, ?_, hhi, hap, hsl⟩
    intro hpr
    rcases hro with hfalse | hle
    · rw [hpr] at hfalse; cases hfalse
    · exact hle

/-- Verify that a `call rel32` lands on `ldmxcsrStubBytes` (for `mxcsrInitSymbol`) or on the
object's exported symbol offset (for `cx_init` and `cx_<root>`). -/
def callLandsThread (object bytes : ByteArray) (p : Placement) (c : Call) : Bool :=
  if c.symbol == mxcsrInitSymbol then
    Read.callTarget bytes fileBase c.field == some ((fileBase + mxcsrStubOffset p : Nat) : Int)
  else
    callLands object bytes p c

/-- Full structural check of a multi-thread ELF64 file including `ldmxcsrStubBytes`, optional
C2 read-only shared input, and all `call rel32` landing addresses. -/
def checkThreadForWith (f : Frame) (object : ByteArray) (pl : Plan)
    (sharedInput : Option ByteArray) (sharedPlan? : Option SharedInputPlan) (bytes : ByteArray) : Bool :=
  let p := pl.placement
  match parseMultiPhdr bytes, ELFRead.parse object with
  | some view, some parsed =>
    view.header == expectedHeaderFor (threadProgramCount f.segments.length p.hasRodata sharedPlan?.isSome) p &&
      view.programs == expectedThreadPrograms f.segments p sharedPlan? &&
      sharedInputMatches f.segments sharedInput sharedPlan? p bytes &&
      gapsZero bytes p &&
      ((parsed.sections[3]?).map (·.data)).any (fun note => ELFRead.slice bytes p.noteOffset p.noteSize == some note) &&
      ELFRead.slice bytes p.textOffset p.textSize == some parsed.text &&
      rodataMatches f.segments parsed p bytes &&
      ELFRead.slice bytes p.dataOffset p.dataSize == some (f.data (fileBase + p.dataOffset)) &&
      ELFRead.slice bytes p.shellOffset p.shellSize == some pl.shell &&
      ELFRead.slice bytes (mxcsrStubOffset p) ldmxcsrStubBytes.size == some ldmxcsrStubBytes &&
      pl.calls.map (·.symbol) == expectedThreadCalls f.exports &&
      pl.calls.all (callLandsThread object bytes p)
  | _, _ => false

/-- Facts established by `checkThreadForWith`, including verified `ldmxcsrStubBytes` and C2
`PF_R` shared input segment. -/
structure FieldsThreadWith (f : Frame) (object : ByteArray) (pl : Plan)
    (sharedInput : Option ByteArray) (sharedPlan? : Option SharedInputPlan) (bytes : ByteArray) : Prop where
  header : ∃ view, parseMultiPhdr bytes = some view ∧
    view.header = expectedHeaderFor (threadProgramCount f.segments.length pl.placement.hasRodata sharedPlan?.isSome) pl.placement ∧
    view.programs = expectedThreadPrograms f.segments pl.placement sharedPlan?
  shared : SharedInputValid f.segments sharedInput sharedPlan? pl.placement bytes
  gaps : gapsZero bytes pl.placement = true
  text : ∃ parsed, ELFRead.parse object = some parsed ∧
    ELFRead.slice bytes pl.placement.textOffset pl.placement.textSize = some parsed.text
  rodata : RodataValid f.segments object pl bytes
  data : ELFRead.slice bytes pl.placement.dataOffset pl.placement.dataSize =
    some (f.data (fileBase + pl.placement.dataOffset))
  shell : ELFRead.slice bytes pl.placement.shellOffset pl.placement.shellSize = some pl.shell
  mxcsrStub : ELFRead.slice bytes (mxcsrStubOffset pl.placement) ldmxcsrStubBytes.size = some ldmxcsrStubBytes
  calls : pl.calls.map (·.symbol) = expectedThreadCalls f.exports
  lands : ∀ c ∈ pl.calls,
    (c.symbol = mxcsrInitSymbol ∧
      Read.callTarget bytes fileBase c.field = some ((fileBase + mxcsrStubOffset pl.placement : Nat) : Int)) ∨
    (∃ offset, ELF.symbol? object c.symbol = some offset ∧
      Read.callTarget bytes fileBase c.field = some ((fileBase + pl.placement.textOffset + offset : Nat) : Int))

theorem checkThreadForWith_sound {f : Frame} {object : ByteArray} {pl : Plan}
    {sharedInput : Option ByteArray} {sharedPlan? : Option SharedInputPlan} {bytes : ByteArray}
    (h : checkThreadForWith f object pl sharedInput sharedPlan? bytes = true) :
    FieldsThreadWith f object pl sharedInput sharedPlan? bytes := by
  unfold checkThreadForWith at h
  split at h
  · rename_i view parsed hv ho
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh, hp⟩, hshIn⟩, hg⟩, _⟩, ht⟩, hro⟩, hd⟩, hsh⟩, hmx⟩, hc⟩, hl⟩ := h
    refine ⟨⟨view, hv, hh, hp⟩, sharedInputMatches_sound hshIn, hg, ⟨parsed, ho, ht⟩,
      rodataMatches_sound ho hro, hd, hsh, hmx, hc, ?_⟩
    intro c hm
    have hlc := hl c hm
    unfold callLandsThread at hlc
    by_cases hsym : c.symbol = mxcsrInitSymbol
    · left
      have hbeq : (c.symbol == mxcsrInitSymbol) = true := beq_iff_eq.mpr hsym
      simp only [hbeq, ↓reduceIte, beq_iff_eq] at hlc
      exact ⟨hsym, hlc⟩
    · right
      have hbeq : (c.symbol == mxcsrInitSymbol) = false := beq_false_of_ne hsym
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hlc
      unfold callLands at hlc
      split at hlc
      · rename_i offset hoff
        exact ⟨offset, hoff, by simpa using hlc⟩
      · simp at hlc
  · simp at h

/-- A checked multi-PHDR executable of frame `f` for `object` with optional C2 shared input. -/
structure ThreadCheckedWith (f : Frame) (object : ByteArray) (sharedInput : Option ByteArray) where
  bytes : ByteArray
  plan : Plan
  sharedPlan : Option SharedInputPlan
  valid : ∃ parts, objectPartsFor object f.exports = .ok parts ∧
    planThreadFor f parts sharedInput = .ok (plan, sharedPlan) ∧
    FieldsThreadWith f object plan sharedInput sharedPlan bytes

/-- Write and structurally verify a multi-PHDR executable with optional C2 frozen read-only
shared input `ByteArray`. -/
def writeThreadForWith (f : Frame) (object : ByteArray) (sharedInput : Option ByteArray := none) :
    Except Error (ThreadCheckedWith f object sharedInput) :=
  match hp : objectPartsFor object f.exports with
  | .error e => .error e
  | .ok parts =>
    match hq : planThreadFor f parts sharedInput with
    | .error e => .error e
    | .ok (pl, shPlan?) =>
      let shPair? := match normalizeSharedInput sharedInput, shPlan? with
        | some bs, some sh => some (sh, bs)
        | _, _ => none
      let bytes := assembleThreadFor f parts pl shPair?
      if hv : checkThreadForWith f object pl sharedInput shPlan? bytes = true then
        .ok { bytes, plan := pl, sharedPlan := shPlan?,
              valid := ⟨parts, hp, hq, checkThreadForWith_sound hv⟩ }
      else .error .invalidExecutable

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
  /-- Optional generalized reduction mode (`leftSplit` tree or exact integer quire);
  defaults to `reduce.toMode`. -/
  reduceMode : Option ReduceMode := none
  /-- Disjoint multi-thread memory layout. -/
  layout : ThreadLayout := {}
  /-- Optional C2 frozen read-only shared input `ByteArray` mapped `PF_R` at `sharedInputBase`
  (`0x0200_0000_0000`, `1 TiB` window) for zero-copy concurrent reads by all worker threads. -/
  sharedInput : Option ByteArray := none
  deriving Inhabited

/-- Byte length of `input.sharedInput` after normalization (`0` when `none` or empty). -/
def ThreadInput.sharedInputSize (input : ThreadInput) : Nat :=
  match normalizeSharedInput input.sharedInput with
  | some bs => bs.size
  | none => 0

/-- The `Write.Frame` for a certified multi-core `ThreadShell` executable. -/
def ThreadInput.frame (input : ThreadInput) : Frame where
  data := threadDataBytes input.arity
  code := fun data =>
    threadShell { arity := input.arity, root := input.root, reduce := input.reduce,
                  reduceMode := input.reduceMode, layout := input.layout, data,
                  sharedInputSize := input.sharedInputSize }
  exports := [initSymbol, input.root]
  segments := input.layout.segments

/-- Shell byte-decode check for `ThreadShell` resolving `mxcsrInitSymbol` to `ldmxcsrStubBytes`
and all object exports via `exportAt`. -/
def threadShellOk (f : Frame) (object : ByteArray) (pl : Plan) (bytes : ByteArray) : Bool :=
  Shell.check (f.code (fileBase + pl.placement.dataOffset)) bytes pl.placement.shellOffset
    (threadExportAt object pl.placement)

/-- A certified standalone multi-core ELF64 executable:
- ELF64 headers, separate per-thread stack/heap `PT_LOAD` segments (with unmapped 4 KiB MMU
  guard pages), `.text`, `.rodata`, `ldmxcsrStubBytes` (`0x1F80`), optional C2 read-only `PF_R`
  shared input segment at `sharedInputBase`, and patched `call rel32` displacements verified by
  `writeThreadForWith` (`FieldsThreadWith`);
- `2 ≤ input.arity ≤ 5` and `input.layout.check = true`;
- Every call return address lies between `.text` and `dataBase`;
- Every x86-64 instruction, branch target, `syscall`, and export/`__ixcc_ldmxcsr` call
  byte-decoded and verified by `Shell.check_sound` (`Shell.Valid`). -/
structure Certified (input : ThreadInput) where
  checked : ThreadCheckedWith input.frame input.object input.sharedInput
  arityOk : 2 ≤ input.arity ∧ input.arity ≤ 5
  layoutOk : input.layout.check = true
  rootNotMxcsr : input.root ≠ mxcsrInitSymbol
  callsInText : ∀ c ∈ checked.plan.calls,
    fileBase + checked.plan.placement.textOffset + checked.plan.placement.textSize ≤ c.ret ∧
    c.ret < dataBase
  shell : Shell.Valid (input.frame.code (fileBase + checked.plan.placement.dataOffset))
    checked.bytes checked.plan.placement.shellOffset
    (threadExportAt input.object checked.plan.placement)

/-- Build and formally certify a standalone multi-core Linux x86-64 ELF64 executable from
any compiled IxCC worker `.o` (with `ldmxcsr 0x1F80` in both `TB.start` and `TB.workerRun`,
advisory `madvise(MADV_HUGEPAGE)` on arenas `≥ 2 MiB`, and optional C2 read-only shared input
`ByteArray`). Refuses invalid arity, invalid layout, oversized shared input, missing exports,
relocations, or any structural/byte-decoding check failure. -/
def writeChecked (input : ThreadInput) : Except Error (Certified input) :=
  if ha : 2 ≤ input.arity ∧ input.arity ≤ 5 then
    if hL : input.layout.check = true then
      if hr : input.root ≠ mxcsrInitSymbol then
        match writeThreadForWith input.frame input.object input.sharedInput with
        | .error e => .error e
        | .ok c =>
            if hc : ∀ call ∈ c.plan.calls,
                fileBase + c.plan.placement.textOffset + c.plan.placement.textSize ≤ call.ret ∧
                call.ret < dataBase then
              if hs : threadShellOk input.frame input.object c.plan c.bytes = true then
                .ok { checked := c, arityOk := ha, layoutOk := hL, rootNotMxcsr := hr,
                      callsInText := hc, shell := Shell.check_sound hs }
              else
                .error .invalidExecutable
            else
              .error .contract
      else
        .error .contract
    else
      .error .layout
  else
    .error (.arity input.arity)

end IxCC.X86.Exe.ThreadShell
