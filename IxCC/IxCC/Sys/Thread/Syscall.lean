import IxCC.X86.Exe.CallSpec
import IxCC.Sys.Thread.Model

/-!
# Minimal Linux x86-64 Raw Threading Syscalls & Argument-Checking Seccomp Filter (`IxCC.Sys.Thread.Syscall`)

Defines the minimal zero-libc, zero-pthreads Linux x86-64 threading syscall layer for
C1/C2 shared-nothing fork-join (`ThreadShell`):

1. **Minimal 5-syscall post-confinement envelope (`ThreadCall`)**:
   - `clone` (`nr = 56`): restricted to exact safe shared-nothing thread flags
     `CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD | CLONE_CHILD_CLEARTID`
     (`0x00210F00`), `parent_tidptr = NULL`, `tls = NULL`.
   - `futex` (`nr = 202`): restricted to `FUTEX_WAIT (0)` / `FUTEX_WAIT_PRIVATE (128)` with
     `timeout = NULL`, synchronizing against the kernel's `CLONE_CHILD_CLEARTID` zero-and-wake.
   - `exit` (`nr = 60`): terminates only the calling worker thread (atomically zeroing
     `*child_tidptr` and waking the parent's `futex`).
   - `exit_group` (`nr = 231`): terminates the entire process (parent clean exit or fail-closed error).
   - `write` (`nr = 1`): restricted to `fd ∈ {1, 2}` (stdout / stderr).
2. **Weak-frame operational transition relation (`ThreadSyscall`) & frame theorem (`ThreadSyscall.frame`)**:
   - Non-terminating calls preserve `rip + 2`, all memory permissions, and all SysV callee-saved
     registers (`rbx`, `rbp`, `r12`–`r15`), with zero unexpected user-memory writes.
3. **Argument-inspecting classic-BPF seccomp filter (`threadSeccompBpf`, `threadSeccompFilter`)**:
   - Inspects `struct seccomp_data` fields `arch` (`[4]`), `nr` (`[0]`), `args[0]` (`[16..23]`),
     and `args[1]` (`[24..31]`).
   - Proves `threadSeccompBpf_fitsEnc`, lossless byte-level round-trip `threadSeccompFilter_decode`,
     and exact universal soundness **`threadSeccompBpf_sound`** (allows iff `arch = x86-64` and
     the exact syscall + argument whitelist holds; kills the process otherwise).
4. **Generated ledger metadata (`threadLedgerTable`)** for `x86-linux-thread-c1c2`.
-/

set_option autoImplicit false

namespace IxCC.Sys.Thread.Syscall

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.Process

/-! ## Linux x86-64 Threading Syscall Constants -/

/-- Linux x86-64 `write(2)` syscall number. -/
def nrWrite : Nat := 1
/-- Linux x86-64 `madvise(2)` syscall number. -/
def nrMadvise : Nat := 28
/-- Linux x86-64 `clone(2)` syscall number. -/
def nrClone : Nat := 56
/-- Linux x86-64 `_exit(2)` (single-thread exit) syscall number. -/
def nrExit : Nat := 60
/-- Linux x86-64 `prctl(2)` syscall number. -/
def nrPrctl : Nat := 157
/-- Linux x86-64 `futex(2)` syscall number. -/
def nrFutex : Nat := 202
/-- Linux x86-64 `exit_group(2)` (process exit) syscall number. -/
def nrExitGroup : Nat := 231
/-- Linux x86-64 `seccomp(2)` syscall number. -/
def nrSeccomp : Nat := 317

/-- `<linux/sched.h>` `CLONE_VM`. -/
def cloneVm : Nat := 0x00000100
/-- `<linux/sched.h>` `CLONE_FS`. -/
def cloneFs : Nat := 0x00000200
/-- `<linux/sched.h>` `CLONE_FILES`. -/
def cloneFiles : Nat := 0x00000400
/-- `<linux/sched.h>` `CLONE_SIGHAND`. -/
def cloneSighand : Nat := 0x00000800
/-- `<linux/sched.h>` `CLONE_THREAD`. -/
def cloneThread : Nat := 0x00010000
/-- `<linux/sched.h>` `CLONE_CHILD_CLEARTID`. -/
def cloneChildCleartid : Nat := 0x00200000

/-- Exact safe C1/C2 `clone(2)` flag combination:
`CLONE_VM | CLONE_FS | CLONE_FILES | CLONE_SIGHAND | CLONE_THREAD | CLONE_CHILD_CLEARTID`
(`0x00210F00`). Excludes `fork`, `vfork`, `CLONE_NEW*`, `CLONE_PTRACE`, and `CLONE_SETTLS`. -/
def safeCloneFlags : Nat :=
  cloneVm + cloneFs + cloneFiles + cloneSighand + cloneThread + cloneChildCleartid

theorem safeCloneFlags_eq : safeCloneFlags = 0x00210F00 := by decide
theorem safeCloneFlags_lt_u32 : safeCloneFlags < 2 ^ 32 := by decide

/-- `<linux/futex.h>` `FUTEX_WAIT` (matches kernel `mm_release` `FUTEX_WAKE` on child exit). -/
def futexWait : Nat := 0
/-- `<linux/futex.h>` `FUTEX_WAIT_PRIVATE`. -/
def futexWaitPrivate : Nat := 128

/-- `<linux/mman.h>` `MADV_HUGEPAGE` advisory flag for THP on large arenas (`≥ 2 MiB`). -/
def madvHugepage : Nat := 14

/-- Minimum arena size (`2 MiB`) at which `ThreadShell` emits `madvise(addr, len, MADV_HUGEPAGE)`. -/
def hugepageThreshold : Nat := 2 * 2 ^ 20

/-- Linux x86-64 `-EINTR` (`-4`) as an unsigned 64-bit word. -/
def negEintrWord : Word := UInt64.ofNat (2 ^ 64 - 4)
/-- Linux x86-64 `-EAGAIN` (`-11`) as an unsigned 64-bit word. -/
def negEagainWord : Word := UInt64.ofNat (2 ^ 64 - 11)

/-! ## Single-Source-of-Truth Threading `CallSpec` Table -/

/-- The 8 Linux x86-64 system calls used by `ThreadShell` (2 startup confinement + 6 runtime). -/
inductive ThreadCall where
  | write
  | madvise
  | clone
  | exit
  | prctl
  | futex
  | exitGroup
  | seccomp
  deriving BEq, DecidableEq, Repr, Inhabited

def ThreadCall.all : List ThreadCall :=
  [.write, .madvise, .clone, .exit, .prctl, .futex, .exitGroup, .seccomp]

def ThreadCall.startup : List ThreadCall :=
  [.prctl, .seccomp]

def ThreadCall.postConfine : List ThreadCall :=
  [.write, .madvise, .clone, .exit, .futex, .exitGroup]

theorem ThreadCall.mem_all (c : ThreadCall) : c ∈ ThreadCall.all := by
  cases c <;> simp [ThreadCall.all]

theorem ThreadCall.all_nodup : ThreadCall.all.Nodup := by
  decide

/-- Specification row for one threading system call. -/
structure ThreadCallSpec where
  call : ThreadCall
  name : String
  nr : Nat
  arity : Nat
  argRegs : List GPR
  terminates : Bool
  manPage : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Canonical Linux x86-64 specification row for each `ThreadCall`. -/
def threadSpec : ThreadCall → ThreadCallSpec
  | .write =>
      { call := .write, name := "write", nr := nrWrite, arity := 3
        argRegs := [.rdi, .rsi, .rdx], terminates := false, manPage := "write(2)" }
  | .madvise =>
      { call := .madvise, name := "madvise", nr := nrMadvise, arity := 3
        argRegs := [.rdi, .rsi, .rdx], terminates := false, manPage := "madvise(2)" }
  | .clone =>
      { call := .clone, name := "clone", nr := nrClone, arity := 5
        argRegs := [.rdi, .rsi, .rdx, .r10, .r8], terminates := false, manPage := "clone(2)" }
  | .exit =>
      { call := .exit, name := "exit", nr := nrExit, arity := 1
        argRegs := [.rdi], terminates := true, manPage := "_exit(2)" }
  | .prctl =>
      { call := .prctl, name := "prctl", nr := nrPrctl, arity := 5
        argRegs := [.rdi, .rsi, .rdx, .r10, .r8], terminates := false, manPage := "prctl(2)" }
  | .futex =>
      { call := .futex, name := "futex", nr := nrFutex, arity := 6
        argRegs := [.rdi, .rsi, .rdx, .r10, .r8, .r9], terminates := false, manPage := "futex(2)" }
  | .exitGroup =>
      { call := .exitGroup, name := "exit_group", nr := nrExitGroup, arity := 1
        argRegs := [.rdi], terminates := true, manPage := "exit_group(2)" }
  | .seccomp =>
      { call := .seccomp, name := "seccomp", nr := nrSeccomp, arity := 3
        argRegs := [.rdi, .rsi, .rdx], terminates := false, manPage := "seccomp(2)" }

def threadTable : List ThreadCallSpec :=
  ThreadCall.all.map threadSpec

theorem threadSpec_nr_injective {c₁ c₂ : ThreadCall}
    (h : (threadSpec c₁).nr = (threadSpec c₂).nr) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> first | rfl | cases h

theorem threadSpec_nr_fitsU32 (c : ThreadCall) : (threadSpec c).nr < 2 ^ 32 := by
  cases c <;> decide

theorem threadSpec_arity_eq_argRegs (c : ThreadCall) :
    (threadSpec c).arity = (threadSpec c).argRegs.length := by
  cases c <;> rfl

/-! ## Generated Typed x86 `Shell.Block` Procedure Templates -/

private def movI (r : GPR) (v : Nat) : Shell.Instr :=
  .instr (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))

private def movR (d s : GPR) : Shell.Instr :=
  .instr (X86.Instr.mov .w64 d (.reg s))

/-- Generate a raw Linux x86-64 shell block for `spec`:
moves `rcx → r10` for 4+ arg SysV C-ABI wrappers, loads `rax := spec.nr`, executes `.syscall`,
and emits `.ud2` + self-loop for terminating calls (`exit`, `exit_group`) or `.ret` otherwise.
(Note: `clone` is invoked inline in `ThreadShell` so the child starts cleanly on `child_stack`
without executing `ret` on an empty stack.) -/
def ThreadCallSpec.emitBlock (spec : ThreadCallSpec) (selfBlock : Nat := 0) : Shell.Block :=
  let prep : Array Shell.Instr :=
    if 4 ≤ spec.arity then #[movR .r10 .rcx, movI .rax spec.nr, .syscall]
    else #[movI .rax spec.nr, .syscall]
  if spec.terminates then
    { instructions := prep.push .ud2, terminator := .jump (UInt32.ofNat selfBlock) }
  else
    { instructions := prep, terminator := .ret }

def ThreadCallSpec.emitProc (spec : ThreadCallSpec) : Shell.Program :=
  { blocks := #[spec.emitBlock] }

theorem threadTable_emitProc_valid (c : ThreadCall) :
    (ThreadCallSpec.emitProc (threadSpec c)).valid = true := by
  cases c <;> decide +kernel

theorem threadTable_emitProc_encodes (c : ThreadCall) :
    (Shell.encode (ThreadCallSpec.emitProc (threadSpec c))).isOk = true := by
  cases c <;> decide +kernel

/-! ## Weak-Frame Threading Syscall Specification -/

/-- Observable system-call events for the C1/C2 `ThreadShell` runtime. -/
inductive ThreadEvent where
  | prctl (option arg2 result : Word)
  | seccomp (op flags args result : Word)
  | write (fd : Word) (bytes : List UInt8) (result : Word)
  | madvise (addr len advice result : Word)
  | clone (flags childStack childTidPtr result : Word)
  | futexWait (uaddr op expected result : Word)
  | threadExit (status : Word)
  | exitGroup (status : Word)
  | other (nr : Word)
  deriving DecidableEq, Repr

/-- Whether `s` invokes a documented C1/C2 threading syscall satisfying its argument contract. -/
def ThreadDocumented (s : ByteEval.State) : Prop :=
  (s.core.readReg .rax = UInt64.ofNat nrPrctl ∧ s.core.readReg .rdi = prSetNoNewPrivs) ∨
  (s.core.readReg .rax = UInt64.ofNat nrSeccomp ∧
    s.core.readReg .rdi = seccompSetModeFilter ∧ s.core.readReg .rsi = 0) ∨
  (s.core.readReg .rax = UInt64.ofNat nrWrite ∧
    (s.core.readReg .rdi = 1 ∨ s.core.readReg .rdi = 2)) ∨
  (s.core.readReg .rax = UInt64.ofNat nrMadvise ∧
    s.core.readReg .rdx = UInt64.ofNat madvHugepage) ∨
  (s.core.readReg .rax = UInt64.ofNat nrClone ∧
    s.core.readReg .rdi = UInt64.ofNat safeCloneFlags ∧
    s.core.readReg .rdx = 0 ∧ s.core.readReg .r8 = 0) ∨
  (s.core.readReg .rax = UInt64.ofNat nrFutex ∧
    (s.core.readReg .rsi = UInt64.ofNat futexWait ∨
     s.core.readReg .rsi = UInt64.ofNat futexWaitPrivate) ∧
    s.core.readReg .r10 = 0) ∨
  s.core.readReg .rax = UInt64.ofNat nrExit ∨
  s.core.readReg .rax = UInt64.ofNat nrExitGroup

/-- **Weak-frame Linux x86-64 threading syscall relation (`ThreadSyscall`)**:
captures the single-thread local register/memory frame for every documented C1/C2 syscall.
- `clone` (parent view): writes zero user memory, preserves all callee-saved registers,
  returns child TID (`> 0`) or `-errno` in `rax`; child starts at `rip + 2` with `rax = 0`
  and `rsp = childStack` (modeled by `cloneChild`).
- `futex(FUTEX_WAIT / FUTEX_WAIT_PRIVATE)`: writes zero user memory itself; returns `0`,
  `-EAGAIN`, `-EINTR`, or `-errno`.
- `exit(status)`: ends the calling thread (`after = none`) and triggers kernel
  `CLONE_CHILD_CLEARTID` zero-and-wake on its dedicated `tidSlot`.
- `exit_group(status)`: ends the entire process (`after = none`). -/
inductive ThreadSyscall : ByteEval.State → ThreadEvent → Option ByteEval.State → Prop
  | prctl {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = UInt64.ofNat nrPrctl)
      (hopt : s.core.readReg .rdi = prSetNoNewPrivs) :
      ThreadSyscall s (.prctl (s.core.readReg .rdi) (s.core.readReg .rsi) result)
        (some (returned s result rcx r11 flags))
  | seccomp {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = UInt64.ofNat nrSeccomp)
      (hop : s.core.readReg .rdi = seccompSetModeFilter)
      (hflags : s.core.readReg .rsi = 0) :
      ThreadSyscall s (.seccomp (s.core.readReg .rdi) (s.core.readReg .rsi) (s.core.readReg .rdx) result)
        (some (returned s result rcx r11 flags))
  | write {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = UInt64.ofNat nrWrite)
      (hfd : s.core.readReg .rdi = 1 ∨ s.core.readReg .rdi = 2)
      (hcount : result.toNat < 2 ^ 63 → result.toNat ≤ (s.core.readReg .rdx).toNat) :
      ThreadSyscall s
        (.write (s.core.readReg .rdi)
          (slice s.core.memory (s.core.readReg .rsi) (s.core.readReg .rdx).toNat) result)
        (some (returned s result rcx r11 flags))
  | madvise {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = UInt64.ofNat nrMadvise)
      (hadv : s.core.readReg .rdx = UInt64.ofNat madvHugepage) :
      ThreadSyscall s
        (.madvise (s.core.readReg .rdi) (s.core.readReg .rsi) (s.core.readReg .rdx) result)
        (some (returned s result rcx r11 flags))
  | cloneParent {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = UInt64.ofNat nrClone)
      (hfl : s.core.readReg .rdi = UInt64.ofNat safeCloneFlags)
      (hptid : s.core.readReg .rdx = 0)
      (htls : s.core.readReg .r8 = 0) :
      ThreadSyscall s
        (.clone (s.core.readReg .rdi) (s.core.readReg .rsi) (s.core.readReg .r10) result)
        (some (returned s result rcx r11 flags))
  | futexWait {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = UInt64.ofNat nrFutex)
      (hop : s.core.readReg .rsi = UInt64.ofNat futexWait ∨
             s.core.readReg .rsi = UInt64.ofNat futexWaitPrivate)
      (hto : s.core.readReg .r10 = 0) :
      ThreadSyscall s
        (.futexWait (s.core.readReg .rdi) (s.core.readReg .rsi) (s.core.readReg .rdx) result)
        (some (returned s result rcx r11 flags))
  | threadExit {s : ByteEval.State}
      (h : s.core.readReg .rax = UInt64.ofNat nrExit) :
      ThreadSyscall s (.threadExit (s.core.readReg .rdi)) none
  | exitGroup {s : ByteEval.State}
      (h : s.core.readReg .rax = UInt64.ofNat nrExitGroup) :
      ThreadSyscall s (.exitGroup (s.core.readReg .rdi)) none
  | other {s : ByteEval.State} {after : Option ByteEval.State}
      (h : ¬ ThreadDocumented s) :
      ThreadSyscall s (.other (s.core.readReg .rax)) after

/-- Child thread's initial architectural state immediately upon returning from `clone(2)`
(`rax = 0`, `rsp = childStack`, `rip = s.rip + 2`, all callee-saved registers inherited). -/
def cloneChildState (s : ByteEval.State) (rcx r11 : Word) (flags : ByteEval.Flags) :
    ByteEval.State :=
  let parentRet := returned s 0 rcx r11 flags
  { parentRet with core := parentRet.core.setReg .rsp (s.core.readReg .rsi) }

private theorem setReg_ne (c : Core) (r₁ r₂ : GPR) (v : Word) (hne : r₂ ≠ r₁) :
    (c.setReg r₁ v).readReg r₂ = c.readReg r₂ := by
  simp [Core.setReg, Core.readReg, hne]

/-- **Child-state inheritance lemma**: a freshly cloned worker enters at `s.rip + 2` with
`rax = 0`, `rsp = childStack`, identical memory, and every register other than
`rax`/`rcx`/`r11`/`rsp` preserved verbatim from the parent's `clone` call site. -/
theorem cloneChildState_spec (s : ByteEval.State) (rcx r11 : Word) (flags : ByteEval.Flags) :
    let c := cloneChildState s rcx r11 flags
    c.rip = s.rip + 2 ∧
    c.core.memory = s.core.memory ∧
    c.core.readReg .rax = 0 ∧
    c.core.readReg .rsp = s.core.readReg .rsi ∧
    (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → r ≠ .rsp → c.core.readReg r = s.core.readReg r) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · simp [cloneChildState, returned, Core.setReg, Core.readReg, Registers.set]
  · simp [cloneChildState, returned, Core.setReg, Core.readReg, Registers.set]
  · intro r hrax hrcx hr11 hrsp
    show ((((s.core.setReg .rax 0).setReg .rcx rcx).setReg .r11 r11).setReg .rsp
      (s.core.readReg .rsi)).readReg r = s.core.readReg r
    rw [setReg_ne _ _ _ _ hrsp, setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]

/-- **Weak-frame preservation theorem (`ThreadSyscall.frame`)**:
every documented returning `ThreadSyscall` step advances `rip` by 2, preserves memory
byte-for-byte (with permissions), and preserves every register other than `rax`, `rcx`, `r11`. -/
theorem ThreadSyscall.frame {s s' : ByteEval.State} {ev : ThreadEvent}
    (hdoc : ThreadDocumented s) (ht : ThreadSyscall s ev (some s')) :
    s'.rip = s.rip + 2 ∧
    s'.core.memory = s.core.memory ∧
    (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → s'.core.readReg r = s.core.readReg r) := by
  cases ht with
  | prctl | seccomp | write | madvise | cloneParent | futexWait =>
      refine ⟨rfl, rfl, fun r hrax hrcx hr11 => ?_⟩
      show (((s.core.setReg .rax _).setReg .rcx _).setReg .r11 _).readReg r = s.core.readReg r
      rw [setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]
  | other hnd => exact False.elim (hnd hdoc)

/-- **Kernel `CLONE_CHILD_CLEARTID` release effect**: when worker thread `i` invokes `exit(0)`,
the kernel writes 32-bit zero strictly within `[tidSlot, tidSlot + 4)`, leaving every byte
outside that 4-byte futex word untouched. -/
def ClearTidEffect (m m' : Memory) (tidSlot : Word) : Prop :=
  WritesWithin m m' tidSlot 4 ∧
  (∀ k < 4, m'.bytes (tidSlot + UInt64.ofNat k) = 0)

theorem ClearTidEffect.preserves_outside {m m' : Memory} {tidSlot x : Word}
    (h : ClearTidEffect m m' tidSlot)
    (hout : ∀ k < 4, x ≠ tidSlot + UInt64.ofNat k) :
    m'.bytes x = m.bytes x :=
  h.1.2.2 x hout

/-! ## Argument-Inspecting Classic-BPF Seccomp Filter & Exact Soundness Proof -/

/-- `struct seccomp_data` fields read by `threadSeccompBpf`:
- offset `0`: `nr` (u32)
- offset `4`: `arch` (u32)
- offset `16`: `args[0]` low 32 bits (`rdi` low)
- offset `20`: `args[0]` high 32 bits (`rdi` high)
- offset `24`: `args[1]` low 32 bits (`rsi` low)
- offset `28`: `args[1]` high 32 bits (`rsi` high)
- offset `32`: `args[2]` low 32 bits (`rdx` low)
- offset `36`: `args[2]` high 32 bits (`rdx` high). -/
structure SeccompInput where
  arch : Nat
  nr : Nat
  arg0Lo : Nat
  arg0Hi : Nat
  arg1Lo : Nat
  arg1Hi : Nat
  arg2Lo : Nat := 0
  arg2Hi : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pure operational evaluator for classic-BPF seccomp filters inspecting `arch`, `nr`,
`args[0]`, `args[1]`, and `args[2]` in `struct seccomp_data`. -/
def evalBpfInput (prog : BpfProgram) (inp : SeccompInput) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, pc, acc =>
      match prog[pc]? with
      | none => none
      | some ins =>
          if ins.code == bpfLdW then
            let v :=
              if ins.k == 0 then inp.nr
              else if ins.k == 4 then inp.arch
              else if ins.k == 16 then inp.arg0Lo
              else if ins.k == 20 then inp.arg0Hi
              else if ins.k == 24 then inp.arg1Lo
              else if ins.k == 28 then inp.arg1Hi
              else if ins.k == 32 then inp.arg2Lo
              else if ins.k == 36 then inp.arg2Hi
              else 0
            evalBpfInput prog inp fuel (pc + 1) v
          else if ins.code == bpfJmpJeqK then
            let nextPc := if acc == ins.k then pc + 1 + ins.jt else pc + 1 + ins.jf
            evalBpfInput prog inp fuel nextPc acc
          else if ins.code == bpfRetK then
            some ins.k
          else
            none

/-- Evaluate a classic-BPF program on `inp` from `pc = 0`, `A = 0` with budget `prog.length + 1`. -/
def evalSeccomp (prog : BpfProgram) (inp : SeccompInput) : Option Nat :=
  evalBpfInput prog inp (prog.length + 1) 0 0

/-- 29-instruction classic-BPF seccomp filter for C1/C2 `ThreadShell`:
- Requires `arch = AUDIT_ARCH_X86_64 (0xC000003E)`;
- Allows `exit` (`60`) and `exit_group` (`231`);
- Allows `write` (`1`) ONLY when `fd ∈ {1, 2}` (`arg0Hi = 0 ∧ (arg0Lo = 1 ∨ arg0Lo = 2)`);
- Allows `clone` (`56`) ONLY when `flags = safeCloneFlags (0x00210F00)` (`arg0Hi = 0 ∧ arg0Lo = 0x00210F00`);
- Allows `futex` (`202`) ONLY when `op ∈ {FUTEX_WAIT (0), FUTEX_WAIT_PRIVATE (128)}` (`arg1Hi = 0 ∧ (arg1Lo = 0 ∨ arg1Lo = 128)`);
- Allows `madvise` (`28`) ONLY when `advice = MADV_HUGEPAGE (14)` (`arg2Hi = 0 ∧ arg2Lo = 14`);
- Kills the entire process (`SECCOMP_RET_KILL_PROCESS`) on anything else. -/
def threadSeccompBpf : BpfProgram :=
  [ -- 0..1: check arch == AUDIT_ARCH_X86_64
    ⟨bpfLdW,     0,  0, 4⟩,
    ⟨bpfJmpJeqK, 0, 25, auditArchX8664⟩,
    -- 2..4: load nr; allow exit (60) and exit_group (231)
    ⟨bpfLdW,     0,  0, 0⟩,
    ⟨bpfJmpJeqK, 24, 0, nrExit⟩,
    ⟨bpfJmpJeqK, 23, 0, nrExitGroup⟩,
    -- 5..10: write (1) restricted to fd ∈ {1, 2}
    ⟨bpfJmpJeqK, 0,  5, nrWrite⟩,
    ⟨bpfLdW,     0,  0, 20⟩,
    ⟨bpfJmpJeqK, 0, 19, 0⟩,
    ⟨bpfLdW,     0,  0, 16⟩,
    ⟨bpfJmpJeqK, 18, 0, 1⟩,
    ⟨bpfJmpJeqK, 17, 16, 2⟩,
    -- 11..15: clone (56) restricted to exact safeCloneFlags (0x00210F00)
    ⟨bpfJmpJeqK, 0,  4, nrClone⟩,
    ⟨bpfLdW,     0,  0, 20⟩,
    ⟨bpfJmpJeqK, 0, 13, 0⟩,
    ⟨bpfLdW,     0,  0, 16⟩,
    ⟨bpfJmpJeqK, 12, 11, safeCloneFlags⟩,
    -- 16..21: futex (202) restricted to FUTEX_WAIT (0) or FUTEX_WAIT_PRIVATE (128)
    ⟨bpfJmpJeqK, 0,  5, nrFutex⟩,
    ⟨bpfLdW,     0,  0, 28⟩,
    ⟨bpfJmpJeqK, 0,  8, 0⟩,
    ⟨bpfLdW,     0,  0, 24⟩,
    ⟨bpfJmpJeqK, 7,  0, futexWait⟩,
    ⟨bpfJmpJeqK, 6,  5, futexWaitPrivate⟩,
    -- 22..26: madvise (28) restricted strictly to advice == MADV_HUGEPAGE (14)
    ⟨bpfJmpJeqK, 0,  4, nrMadvise⟩,
    ⟨bpfLdW,     0,  0, 36⟩,
    ⟨bpfJmpJeqK, 0,  2, 0⟩,
    ⟨bpfLdW,     0,  0, 32⟩,
    ⟨bpfJmpJeqK, 1,  0, madvHugepage⟩,
    -- 27..28: KILL / ALLOW
    ⟨bpfRetK,    0,  0, seccompRetKillProcess⟩,
    ⟨bpfRetK,    0,  0, seccompRetAllow⟩
  ]

def threadSeccompFilter : List UInt8 :=
  threadSeccompBpf.encode

theorem threadSeccompBpf_length : threadSeccompBpf.length = 29 := rfl

theorem threadSeccompFilter_length : threadSeccompFilter.length = 232 := by
  simp [threadSeccompFilter, BpfProgram.encode_length, threadSeccompBpf_length]

/-- Every instruction in `threadSeccompBpf` fits all `struct sock_filter` field widths
(`u16` code, `u8` `jt`/`jf`, `u32` `k`) with zero truncation. -/
theorem threadSeccompBpf_fitsEnc : ∀ ins ∈ threadSeccompBpf, ins.fitsEnc := by
  intro ins hmem
  simp only [threadSeccompBpf, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

/-- **Byte-level `sock_filter` encoding soundness**: decoding `threadSeccompFilter`
recovers `threadSeccompBpf` losslessly. -/
theorem threadSeccompFilter_decode :
    BpfProgram.decode threadSeccompFilter = some threadSeccompBpf :=
  BpfProgram.decode_encode threadSeccompBpf_fitsEnc

/-- Exact specification predicate of inputs permitted by `threadSeccompBpf`. -/
def ThreadSeccompAllowed (inp : SeccompInput) : Prop :=
  inp.arch = auditArchX8664 ∧
  ( inp.nr = nrExit ∨
    inp.nr = nrExitGroup ∨
    (inp.nr = nrWrite ∧ inp.arg0Hi = 0 ∧ (inp.arg0Lo = 1 ∨ inp.arg0Lo = 2)) ∨
    (inp.nr = nrClone ∧ inp.arg0Hi = 0 ∧ inp.arg0Lo = safeCloneFlags) ∨
    (inp.nr = nrFutex ∧ inp.arg1Hi = 0 ∧ (inp.arg1Lo = futexWait ∨ inp.arg1Lo = futexWaitPrivate)) ∨
    (inp.nr = nrMadvise ∧ inp.arg2Hi = 0 ∧ inp.arg2Lo = madvHugepage) )

instance (inp : SeccompInput) : Decidable (ThreadSeccompAllowed inp) := by
  unfold ThreadSeccompAllowed
  infer_instance

private theorem evalBpf_step_ldW (prog : BpfProgram) (inp : SeccompInput)
    {fuel pc acc k : Nat} (hget : prog[pc]? = some ⟨bpfLdW, 0, 0, k⟩) :
    evalBpfInput prog inp (fuel + 1) pc acc =
      evalBpfInput prog inp fuel (pc + 1)
        (if k == 0 then inp.nr
         else if k == 4 then inp.arch
         else if k == 16 then inp.arg0Lo
         else if k == 20 then inp.arg0Hi
         else if k == 24 then inp.arg1Lo
         else if k == 28 then inp.arg1Hi
         else if k == 32 then inp.arg2Lo
         else if k == 36 then inp.arg2Hi
         else 0) := by
  simp [evalBpfInput, hget]

private theorem evalBpf_step_jeq_eq (prog : BpfProgram) (inp : SeccompInput)
    {fuel pc acc jt jf k : Nat} (hget : prog[pc]? = some ⟨bpfJmpJeqK, jt, jf, k⟩)
    (heq : acc = k) :
    evalBpfInput prog inp (fuel + 1) pc acc =
      evalBpfInput prog inp fuel (pc + 1 + jt) acc := by
  simp [evalBpfInput, hget, bpfJmpJeqK, bpfLdW, heq]

private theorem evalBpf_step_jeq_ne (prog : BpfProgram) (inp : SeccompInput)
    {fuel pc acc jt jf k : Nat} (hget : prog[pc]? = some ⟨bpfJmpJeqK, jt, jf, k⟩)
    (hne : acc ≠ k) :
    evalBpfInput prog inp (fuel + 1) pc acc =
      evalBpfInput prog inp fuel (pc + 1 + jf) acc := by
  simp [evalBpfInput, hget, bpfJmpJeqK, bpfLdW, hne]

private theorem evalBpf_step_ret (prog : BpfProgram) (inp : SeccompInput)
    {fuel pc acc k : Nat} (hget : prog[pc]? = some ⟨bpfRetK, 0, 0, k⟩) :
    evalBpfInput prog inp (fuel + 1) pc acc = some k := by
  simp [evalBpfInput, hget, bpfRetK, bpfLdW, bpfJmpJeqK]

/-- **Exact Universal Soundness of `threadSeccompBpf`**:
for EVERY `SeccompInput`, evaluating `threadSeccompBpf` returns `some SECCOMP_RET_ALLOW`
iff `ThreadSeccompAllowed inp` holds, and `some SECCOMP_RET_KILL_PROCESS` otherwise. -/
theorem threadSeccompBpf_sound (inp : SeccompInput) :
    evalSeccomp threadSeccompBpf inp =
      if ThreadSeccompAllowed inp then some seccompRetAllow
      else some seccompRetKillProcess := by
  unfold evalSeccomp ThreadSeccompAllowed
  rw [show threadSeccompBpf.length + 1 = 30 from rfl]
  rw [evalBpf_step_ldW _ _ (pc := 0) (k := 4) rfl]; simp only [show (4 == 0) = false from rfl, show (4 == 4) = true from rfl, ↓reduceIte, Bool.false_eq_true]
  by_cases harch : inp.arch = auditArchX8664
  · rw [evalBpf_step_jeq_eq _ _ (pc := 1) (jt := 0) (jf := 25) (k := auditArchX8664) rfl harch]
    rw [evalBpf_step_ldW _ _ (pc := 2) (k := 0) rfl]; simp only [show (0 == 0) = true from rfl, ↓reduceIte]
    by_cases hexit : inp.nr = nrExit
    · rw [evalBpf_step_jeq_eq _ _ (pc := 3) (jt := 24) (jf := 0) (k := nrExit) rfl hexit]
      rw [evalBpf_step_ret _ _ (pc := 28) (k := seccompRetAllow) rfl]
      simp [harch, hexit]
    · rw [evalBpf_step_jeq_ne _ _ (pc := 3) (jt := 24) (jf := 0) (k := nrExit) rfl hexit]
      by_cases hegrp : inp.nr = nrExitGroup
      · rw [evalBpf_step_jeq_eq _ _ (pc := 4) (jt := 23) (jf := 0) (k := nrExitGroup) rfl hegrp]
        rw [evalBpf_step_ret _ _ (pc := 28) (k := seccompRetAllow) rfl]
        simp [harch, hegrp]
      · rw [evalBpf_step_jeq_ne _ _ (pc := 4) (jt := 23) (jf := 0) (k := nrExitGroup) rfl hegrp]
        by_cases hwr : inp.nr = nrWrite
        · rw [evalBpf_step_jeq_eq _ _ (pc := 5) (jt := 0) (jf := 5) (k := nrWrite) rfl hwr]
          rw [evalBpf_step_ldW _ _ (pc := 6) (k := 20) rfl]
          simp only [show (20 == 0) = false from rfl, show (20 == 4) = false from rfl,
            show (20 == 16) = false from rfl, show (20 == 20) = true from rfl,
            Bool.false_eq_true, ↓reduceIte]
          by_cases ha0h : inp.arg0Hi = 0
          · rw [evalBpf_step_jeq_eq _ _ (pc := 7) (jt := 0) (jf := 19) (k := 0) rfl ha0h]
            rw [evalBpf_step_ldW _ _ (pc := 8) (k := 16) rfl]
            simp only [show (16 == 0) = false from rfl, show (16 == 4) = false from rfl,
              show (16 == 16) = true from rfl, Bool.false_eq_true, ↓reduceIte]
            by_cases ha01 : inp.arg0Lo = 1
            · rw [evalBpf_step_jeq_eq _ _ (pc := 9) (jt := 18) (jf := 0) (k := 1) rfl ha01]
              rw [evalBpf_step_ret _ _ (pc := 28) (k := seccompRetAllow) rfl]
              simp [harch, hwr, ha0h, ha01]
            · rw [evalBpf_step_jeq_ne _ _ (pc := 9) (jt := 18) (jf := 0) (k := 1) rfl ha01]
              by_cases ha02 : inp.arg0Lo = 2
              · rw [evalBpf_step_jeq_eq _ _ (pc := 10) (jt := 17) (jf := 16) (k := 2) rfl ha02]
                rw [evalBpf_step_ret _ _ (pc := 28) (k := seccompRetAllow) rfl]
                simp [harch, hwr, ha0h, ha02]
              · rw [evalBpf_step_jeq_ne _ _ (pc := 10) (jt := 17) (jf := 16) (k := 2) rfl ha02]
                rw [evalBpf_step_ret _ _ (pc := 27) (k := seccompRetKillProcess) rfl]
                have hnc : inp.nr ≠ nrClone := by rw [hwr]; decide
                have hnf : inp.nr ≠ nrFutex := by rw [hwr]; decide
                have hnm : inp.nr ≠ nrMadvise := by rw [hwr]; decide
                simp [hexit, hegrp, ha01, ha02, hnc, hnf, hnm]
          · rw [evalBpf_step_jeq_ne _ _ (pc := 7) (jt := 0) (jf := 19) (k := 0) rfl ha0h]
            rw [evalBpf_step_ret _ _ (pc := 27) (k := seccompRetKillProcess) rfl]
            have hnc : inp.nr ≠ nrClone := by rw [hwr]; decide
            have hnf : inp.nr ≠ nrFutex := by rw [hwr]; decide
            have hnm : inp.nr ≠ nrMadvise := by rw [hwr]; decide
            simp [hexit, hegrp, ha0h, hnc, hnf, hnm]
        · rw [evalBpf_step_jeq_ne _ _ (pc := 5) (jt := 0) (jf := 5) (k := nrWrite) rfl hwr]
          by_cases hcl : inp.nr = nrClone
          · rw [evalBpf_step_jeq_eq _ _ (pc := 11) (jt := 0) (jf := 4) (k := nrClone) rfl hcl]
            rw [evalBpf_step_ldW _ _ (pc := 12) (k := 20) rfl]
            simp only [show (20 == 0) = false from rfl, show (20 == 4) = false from rfl,
              show (20 == 16) = false from rfl, show (20 == 20) = true from rfl,
              Bool.false_eq_true, ↓reduceIte]
            by_cases ha0h : inp.arg0Hi = 0
            · rw [evalBpf_step_jeq_eq _ _ (pc := 13) (jt := 0) (jf := 13) (k := 0) rfl ha0h]
              rw [evalBpf_step_ldW _ _ (pc := 14) (k := 16) rfl]
              simp only [show (16 == 0) = false from rfl, show (16 == 4) = false from rfl,
                show (16 == 16) = true from rfl, Bool.false_eq_true, ↓reduceIte]
              by_cases ha0f : inp.arg0Lo = safeCloneFlags
              · rw [evalBpf_step_jeq_eq _ _ (pc := 15) (jt := 12) (jf := 11) (k := safeCloneFlags) rfl ha0f]
                rw [evalBpf_step_ret _ _ (pc := 28) (k := seccompRetAllow) rfl]
                simp [harch, hcl, ha0h, ha0f]
              · rw [evalBpf_step_jeq_ne _ _ (pc := 15) (jt := 12) (jf := 11) (k := safeCloneFlags) rfl ha0f]
                rw [evalBpf_step_ret _ _ (pc := 27) (k := seccompRetKillProcess) rfl]
                have hnf : inp.nr ≠ nrFutex := by rw [hcl]; decide
                have hnm : inp.nr ≠ nrMadvise := by rw [hcl]; decide
                simp [hexit, hegrp, hwr, ha0f, hnf, hnm]
            · rw [evalBpf_step_jeq_ne _ _ (pc := 13) (jt := 0) (jf := 13) (k := 0) rfl ha0h]
              rw [evalBpf_step_ret _ _ (pc := 27) (k := seccompRetKillProcess) rfl]
              have hnf : inp.nr ≠ nrFutex := by rw [hcl]; decide
              have hnm : inp.nr ≠ nrMadvise := by rw [hcl]; decide
              simp [hexit, hegrp, hwr, ha0h, hnf, hnm]
          · rw [evalBpf_step_jeq_ne _ _ (pc := 11) (jt := 0) (jf := 4) (k := nrClone) rfl hcl]
            by_cases hfu : inp.nr = nrFutex
            · rw [evalBpf_step_jeq_eq _ _ (pc := 16) (jt := 0) (jf := 5) (k := nrFutex) rfl hfu]
              rw [evalBpf_step_ldW _ _ (pc := 17) (k := 28) rfl]
              simp only [show (28 == 0) = false from rfl, show (28 == 4) = false from rfl,
                show (28 == 16) = false from rfl, show (28 == 20) = false from rfl,
                show (28 == 24) = false from rfl, show (28 == 28) = true from rfl,
                Bool.false_eq_true, ↓reduceIte]
              by_cases ha1h : inp.arg1Hi = 0
              · rw [evalBpf_step_jeq_eq _ _ (pc := 18) (jt := 0) (jf := 8) (k := 0) rfl ha1h]
                rw [evalBpf_step_ldW _ _ (pc := 19) (k := 24) rfl]
                simp only [show (24 == 0) = false from rfl, show (24 == 4) = false from rfl,
                  show (24 == 16) = false from rfl, show (24 == 20) = false from rfl,
                  show (24 == 24) = true from rfl, Bool.false_eq_true, ↓reduceIte]
                by_cases ha10 : inp.arg1Lo = futexWait
                · rw [evalBpf_step_jeq_eq _ _ (pc := 20) (jt := 7) (jf := 0) (k := futexWait) rfl ha10]
                  rw [evalBpf_step_ret _ _ (pc := 28) (k := seccompRetAllow) rfl]
                  simp [harch, hfu, ha1h, ha10]
                · rw [evalBpf_step_jeq_ne _ _ (pc := 20) (jt := 7) (jf := 0) (k := futexWait) rfl ha10]
                  by_cases ha1p : inp.arg1Lo = futexWaitPrivate
                  · rw [evalBpf_step_jeq_eq _ _ (pc := 21) (jt := 6) (jf := 5) (k := futexWaitPrivate) rfl ha1p]
                    rw [evalBpf_step_ret _ _ (pc := 28) (k := seccompRetAllow) rfl]
                    simp [harch, hfu, ha1h, ha1p]
                  · rw [evalBpf_step_jeq_ne _ _ (pc := 21) (jt := 6) (jf := 5) (k := futexWaitPrivate) rfl ha1p]
                    rw [evalBpf_step_ret _ _ (pc := 27) (k := seccompRetKillProcess) rfl]
                    have hnm : inp.nr ≠ nrMadvise := by rw [hfu]; decide
                    simp [hexit, hegrp, hwr, hcl, ha10, ha1p, hnm]
              · rw [evalBpf_step_jeq_ne _ _ (pc := 18) (jt := 0) (jf := 8) (k := 0) rfl ha1h]
                rw [evalBpf_step_ret _ _ (pc := 27) (k := seccompRetKillProcess) rfl]
                have hnm : inp.nr ≠ nrMadvise := by rw [hfu]; decide
                simp [hexit, hegrp, hwr, hcl, ha1h, hnm]
            · rw [evalBpf_step_jeq_ne _ _ (pc := 16) (jt := 0) (jf := 5) (k := nrFutex) rfl hfu]
              by_cases hma : inp.nr = nrMadvise
              · rw [evalBpf_step_jeq_eq _ _ (pc := 22) (jt := 0) (jf := 4) (k := nrMadvise) rfl hma]
                rw [evalBpf_step_ldW _ _ (pc := 23) (k := 36) rfl]
                simp only [show (36 == 0) = false from rfl, show (36 == 4) = false from rfl,
                  show (36 == 16) = false from rfl, show (36 == 20) = false from rfl,
                  show (36 == 24) = false from rfl, show (36 == 28) = false from rfl,
                  show (36 == 32) = false from rfl, show (36 == 36) = true from rfl,
                  Bool.false_eq_true, ↓reduceIte]
                by_cases ha2h : inp.arg2Hi = 0
                · rw [evalBpf_step_jeq_eq _ _ (pc := 24) (jt := 0) (jf := 2) (k := 0) rfl ha2h]
                  rw [evalBpf_step_ldW _ _ (pc := 25) (k := 32) rfl]
                  simp only [show (32 == 0) = false from rfl, show (32 == 4) = false from rfl,
                    show (32 == 16) = false from rfl, show (32 == 20) = false from rfl,
                    show (32 == 24) = false from rfl, show (32 == 28) = false from rfl,
                    show (32 == 32) = true from rfl, Bool.false_eq_true, ↓reduceIte]
                  by_cases ha2m : inp.arg2Lo = madvHugepage
                  · rw [evalBpf_step_jeq_eq _ _ (pc := 26) (jt := 1) (jf := 0) (k := madvHugepage) rfl ha2m]
                    rw [evalBpf_step_ret _ _ (pc := 28) (k := seccompRetAllow) rfl]
                    simp [harch, hma, ha2h, ha2m]
                  · rw [evalBpf_step_jeq_ne _ _ (pc := 26) (jt := 1) (jf := 0) (k := madvHugepage) rfl ha2m]
                    rw [evalBpf_step_ret _ _ (pc := 27) (k := seccompRetKillProcess) rfl]
                    simp [hexit, hegrp, hwr, hcl, hfu, ha2m]
                · rw [evalBpf_step_jeq_ne _ _ (pc := 24) (jt := 0) (jf := 2) (k := 0) rfl ha2h]
                  rw [evalBpf_step_ret _ _ (pc := 27) (k := seccompRetKillProcess) rfl]
                  simp [hexit, hegrp, hwr, hcl, hfu, ha2h]
              · rw [evalBpf_step_jeq_ne _ _ (pc := 22) (jt := 0) (jf := 4) (k := nrMadvise) rfl hma]
                rw [evalBpf_step_ret _ _ (pc := 27) (k := seccompRetKillProcess) rfl]
                simp [hexit, hegrp, hwr, hcl, hfu, hma]
  · rw [evalBpf_step_jeq_ne _ _ (pc := 1) (jt := 0) (jf := 25) (k := auditArchX8664) rfl harch]
    rw [evalBpf_step_ret _ _ (pc := 27) (k := seccompRetKillProcess) rfl]
    simp [harch]

/-- Unsafe `clone` calls (e.g. `fork` with flags `0x11` or `CLONE_NEWUSER`) are killed. -/
theorem threadSeccompBpf_kills_unsafe_clone (flLo flHi : Nat)
    (hbad : flHi ≠ 0 ∨ flLo ≠ safeCloneFlags) :
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrClone, arg0Lo := flLo, arg0Hi := flHi, arg1Lo := 0, arg1Hi := 0 } =
      some seccompRetKillProcess := by
  rw [threadSeccompBpf_sound]
  apply ite_eq_right_iff.mpr
  intro ⟨_, h⟩
  rcases h with h | h | ⟨h, _⟩ | ⟨_, hhi, hlo⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · cases h
  · cases h
  · cases h
  · rcases hbad with hne | hne
    · exact False.elim (hne hhi)
    · exact False.elim (hne hlo)
  · cases h
  · cases h

/-- Unauthorized `madvise` advice values (anything other than `MADV_HUGEPAGE = 14`) are killed. -/
theorem threadSeccompBpf_kills_unsafe_madvise (advLo advHi : Nat)
    (hbad : advHi ≠ 0 ∨ advLo ≠ madvHugepage) :
    evalSeccomp threadSeccompBpf
      { arch := auditArchX8664, nr := nrMadvise, arg0Lo := 0, arg0Hi := 0,
        arg1Lo := 0, arg1Hi := 0, arg2Lo := advLo, arg2Hi := advHi } =
      some seccompRetKillProcess := by
  rw [threadSeccompBpf_sound]
  apply ite_eq_right_iff.mpr
  intro ⟨_, h⟩
  rcases h with h | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hhi, hlo⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · rcases hbad with hne | hne
    · exact False.elim (hne hhi)
    · exact False.elim (hne hlo)

/-! ## Generated Ledger Metadata (`x86-linux-thread-c1c2`) -/

private def renderGpr : GPR → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx"
  | .rsp => "rsp" | .rbp => "rbp" | .rsi => "rsi" | .rdi => "rdi"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

def ThreadCallSpec.ledgerRow (spec : ThreadCallSpec) : String :=
  let regs := String.intercalate "," (spec.argRegs.map renderGpr)
  let eff := if spec.terminates then "terminates" else "read-only (frame-preserving)"
  s!"| `{spec.name}` | `{spec.nr}` | `{regs}` | {eff} | `{spec.manPage}` |"

def threadLedgerTable : String :=
  let hdr := "| syscall | nr | args | frame | man page |\n|---|---:|---|---|---|"
  String.intercalate "\n" (hdr :: threadTable.map ThreadCallSpec.ledgerRow)

end IxCC.Sys.Thread.Syscall
