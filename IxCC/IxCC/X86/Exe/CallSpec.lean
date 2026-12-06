import IxCC.Sys.Op
import IxCC.Sys.Prog
import IxCC.X86.Exe.Process.Syscall
import IxCC.X86.Exe.Code

/-!
# Single-source-of-truth P0 Linux x86-64 `CallSpec` table (`IxCC.X86.Exe.CallSpec`)

Implements the Rust parity P3 `CallSpec` architecture (`E4` + Tier2 confinement bridge):
one declarative table `p0Table` over the 15 Linux x86-64 P0 + startup/confinement system
calls (`read`, `write`, `close`, `lseek`, `rt_sigaction`, `pread64`, `pwrite64`, `prctl`,
`getdents64`, `clock_gettime`, `exit_group`, `openat`, `seccomp`, `getrandom`, `statx`)
generates four synchronized artifacts:

1. **Weak frame clause & byte-slice trace events (`CallSpec.Transition`, `P0Event`, `P0Syscall`)**:
   - Uses the unified `WritesWithin` buffer-frame relation from `Process.Syscall` (D-P3g).
   - Restricts sub-operation-multiplexed syscalls via `CallSpec.Precond`:
     `prctl(PR_SET_NO_NEW_PRIVS, …)`, `seccomp(SECCOMP_SET_MODE_FILTER, 0, …)`, and
     `rt_sigaction(SIGPIPE, {sa_handler = SIG_IGN}, NULL, 8)` (startup `SIGPIPE` ignore:
     zero user-memory writes, zero asynchronous handlers).
   - Records exact input byte slices (`write`, `pwrite64`) and output byte slices (`read`,
     `pread64`, `getdents64`, `getrandom`, `clock_gettime`, `statx`) in `P0Event`, bridging
     directly to `IxCC.Sys.Answer` (`P0Event.toAnswer?`) and `Prog.next` / `Tier1S`.
2. **Typed x86 `Shell.Program` procedure templates (`CallSpec.emitProc`)**:
   - Handles SysV C-ABI `rcx → r10` for 4+ argument syscalls (`openat`, `pread64`, `pwrite64`,
     `rt_sigaction`, `prctl`, `statx`) and `.ud2` after `exit_group`.
   - Proved valid (`p0Table_emitProc_valid`) and encodable (`p0Table_emitProc_encodes`) for
     every row in `p0Table`.
3. **Classic-BPF seccomp filter generator (`seccompBpf`, `seccompFilter`)**:
   - Deduplicates `allowed` canonically against `P0Call.all` (`dedupCalls`, length `≤ 15 ≤ 253`),
     eliminating any possibility of 8-bit `jt`/`jf` wraparound even on duplicate-laden inputs.
   - Proves `seccompBpf_fitsU8`, `seccompBpf_nr_fitsU32`, `seccompBpf_fitsEnc`, lossless
     encoded byte-level round-trip `seccompFilter_decode`, **`seccompBpf_sound`**, and the
     end-to-end **`prog_seccomp_allowed`** bridge from `IxCC.Sys.Prog.UsesOnly`.
4. **Ledger metadata (`CallSpec.ledgerRow`, `p0LedgerTable`)** for `x86-linux-io-p0`.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.CallSpec

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process

/-! ## P0 syscall schema and table -/

/-- The 15 Linux x86-64 system calls in the P0 + startup/confinement family. -/
inductive P0Call where
  | read
  | write
  | close
  | lseek
  | rtSigaction
  | pread64
  | pwrite64
  | prctl
  | getdents64
  | clockGettime
  | exitGroup
  | openat
  | seccomp
  | getrandom
  | statx
  deriving BEq, DecidableEq, Repr, Inhabited

def P0Call.all : List P0Call :=
  [.read, .write, .close, .lseek, .rtSigaction, .pread64, .pwrite64, .prctl,
   .getdents64, .clockGettime, .exitGroup, .openat, .seccomp, .getrandom, .statx]

theorem P0Call.mem_all (c : P0Call) : c ∈ P0Call.all := by
  cases c <;> simp [P0Call.all]

theorem P0Call.all_nodup : P0Call.all.Nodup := by
  decide

/-- Map a high-level `IxCC.Sys.OpTag` to its corresponding Linux x86-64 `P0Call`. -/
def P0Call.ofOpTag : IxCC.Sys.OpTag → P0Call
  | .read => .read
  | .write => .write
  | .openat => .openat
  | .close => .close
  | .lseek => .lseek
  | .pread64 => .pread64
  | .pwrite64 => .pwrite64
  | .statx => .statx
  | .getdents64 => .getdents64
  | .clockGettime => .clockGettime
  | .getrandom => .getrandom
  | .exitGroup => .exitGroup

/-- Declared user-memory write footprint of a system call. -/
inductive MemEffect where
  /-- Writes no user-space memory. -/
  | none
  /-- May write within `[readReg ptrReg, readReg ptrReg + (readReg lenReg).toNat)`. -/
  | bufArg (ptrReg lenReg : GPR)
  /-- May write within `[readReg ptrReg, readReg ptrReg + size)`. -/
  | fixedOut (ptrReg : GPR) (size : Nat)
  /-- Terminates the process (`after = none`). -/
  | terminates
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Declared return-value bound in `rax`. -/
inductive RetBound where
  /-- Any 64-bit return word (non-negative value or `-errno`). -/
  | any
  /-- When non-negative (`< 2^63`), bounded above by `(readReg lenReg).toNat`. -/
  | leArg (lenReg : GPR)
  /-- Never returns. -/
  | neverReturns
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One row of the single-source-of-truth syscall specification table. -/
structure CallSpec where
  call : P0Call
  name : String
  nr : Nat
  arity : Nat
  argRegs : List GPR
  memEffect : MemEffect
  retBound : RetBound
  manPage : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Canonical Linux x86-64 specification row for each `P0Call`. -/
def p0Spec : P0Call → CallSpec
  | .read =>
      { call := .read, name := "read", nr := 0, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .bufArg .rsi .rdx, retBound := .leArg .rdx, manPage := "read(2)" }
  | .write =>
      { call := .write, name := "write", nr := 1, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .none, retBound := .leArg .rdx, manPage := "write(2)" }
  | .close =>
      { call := .close, name := "close", nr := 3, arity := 1
        argRegs := [.rdi]
        memEffect := .none, retBound := .any, manPage := "close(2)" }
  | .lseek =>
      { call := .lseek, name := "lseek", nr := 8, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .none, retBound := .any, manPage := "lseek(2)" }
  | .rtSigaction =>
      { call := .rtSigaction, name := "rt_sigaction", nr := 13, arity := 4
        argRegs := [.rdi, .rsi, .rdx, .r10]
        memEffect := .none, retBound := .any, manPage := "rt_sigaction(2)" }
  | .pread64 =>
      { call := .pread64, name := "pread64", nr := 17, arity := 4
        argRegs := [.rdi, .rsi, .rdx, .r10]
        memEffect := .bufArg .rsi .rdx, retBound := .leArg .rdx, manPage := "pread64(2)" }
  | .pwrite64 =>
      { call := .pwrite64, name := "pwrite64", nr := 18, arity := 4
        argRegs := [.rdi, .rsi, .rdx, .r10]
        memEffect := .none, retBound := .leArg .rdx, manPage := "pwrite64(2)" }
  | .prctl =>
      { call := .prctl, name := "prctl", nr := 157, arity := 5
        argRegs := [.rdi, .rsi, .rdx, .r10, .r8]
        memEffect := .none, retBound := .any, manPage := "prctl(2)" }
  | .getdents64 =>
      { call := .getdents64, name := "getdents64", nr := 217, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .bufArg .rsi .rdx, retBound := .leArg .rdx, manPage := "getdents64(2)" }
  | .clockGettime =>
      { call := .clockGettime, name := "clock_gettime", nr := 228, arity := 2
        argRegs := [.rdi, .rsi]
        memEffect := .fixedOut .rsi 16, retBound := .any, manPage := "clock_gettime(2)" }
  | .exitGroup =>
      { call := .exitGroup, name := "exit_group", nr := 231, arity := 1
        argRegs := [.rdi]
        memEffect := .terminates, retBound := .neverReturns, manPage := "exit_group(2)" }
  | .openat =>
      { call := .openat, name := "openat", nr := 257, arity := 4
        argRegs := [.rdi, .rsi, .rdx, .r10]
        memEffect := .none, retBound := .any, manPage := "openat(2)" }
  | .seccomp =>
      { call := .seccomp, name := "seccomp", nr := 317, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .none, retBound := .any, manPage := "seccomp(2)" }
  | .getrandom =>
      { call := .getrandom, name := "getrandom", nr := 318, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .bufArg .rdi .rsi, retBound := .leArg .rsi, manPage := "getrandom(2)" }
  | .statx =>
      { call := .statx, name := "statx", nr := 332, arity := 5
        argRegs := [.rdi, .rsi, .rdx, .r10, .r8]
        memEffect := .fixedOut .r8 256, retBound := .any, manPage := "statx(2)" }

/-- The complete P0 + startup/confinement specification table. -/
def p0Table : List CallSpec :=
  P0Call.all.map p0Spec

theorem p0Spec_nr_ofOpTag (t : IxCC.Sys.OpTag) :
    (p0Spec (P0Call.ofOpTag t)).nr = t.linuxNr := by
  cases t <;> rfl

theorem p0Spec_nr_injective {c₁ c₂ : P0Call}
    (h : (p0Spec c₁).nr = (p0Spec c₂).nr) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> first | rfl | cases h

theorem p0Spec_nr_fitsU32 (c : P0Call) : (p0Spec c).nr < 2 ^ 32 := by
  cases c <;> decide

theorem p0Spec_arity_eq_argRegs (c : P0Call) :
    (p0Spec c).arity = (p0Spec c).argRegs.length := by
  cases c <;> rfl

/-! ## 1. Generated Weak Frame Relation & Byte-Slice Trace Events -/

/-- Linux x86-64 `SIGPIPE` (`<asm-generic/signal.h>`). -/
def sigPipe : Word := 13
/-- Linux x86-64 `SIG_IGN` handler sentinel (`<asm-generic/signal-defs.h>`, 8-byte LE). -/
def sigIgnBytes : List UInt8 := le64 1
/-- Linux x86-64 `sizeof(sigset_t)` passed as `sigsetsize` to `rt_sigaction(2)`. -/
def rtSigsetSize : Word := 8

/-- Memory postcondition generated from a `CallSpec`'s `memEffect`. -/
def CallSpec.MemOk (spec : CallSpec) (s : ByteEval.State) (mem : Memory) : Prop :=
  match spec.memEffect with
  | .none => mem = s.core.memory
  | .bufArg ptr len => WritesWithin s.core.memory mem (s.core.readReg ptr) (s.core.readReg len).toNat
  | .fixedOut ptr sz => WritesWithin s.core.memory mem (s.core.readReg ptr) sz
  | .terminates => False

/-- Return-value postcondition generated from a `CallSpec`'s `retBound`. -/
def CallSpec.RetOk (spec : CallSpec) (s : ByteEval.State) (result : Word) : Prop :=
  match spec.retBound with
  | .any => True
  | .leArg len => result.toNat < 2 ^ 63 → result.toNat ≤ (s.core.readReg len).toNat
  | .neverReturns => False

/-- Address `x` lies outside `spec`'s declared write footprint at state `s`. -/
def CallSpec.OutsideMem (spec : CallSpec) (s : ByteEval.State) (x : Word) : Prop :=
  match spec.memEffect with
  | .none => True
  | .bufArg ptr len => ∀ i < (s.core.readReg len).toNat, x ≠ s.core.readReg ptr + UInt64.ofNat i
  | .fixedOut ptr sz => ∀ i < sz, x ≠ s.core.readReg ptr + UInt64.ofNat i
  | .terminates => True

/-- Calling precondition for sub-operation-multiplexed and startup-guard syscalls:
- `prctl(2)` is restricted to `PR_SET_NO_NEW_PRIVS` (option 38), excluding memory-writing
  sub-ops such as `PR_GET_NAME`;
- `seccomp(2)` is restricted to `SECCOMP_SET_MODE_FILTER` with `flags = 0`, matching
  `Process.Syscall.seccomp` and excluding memory-writing sub-ops such as `SECCOMP_GET_NOTIF_SIZES`;
- `rt_sigaction(2)` is restricted to the startup `SIGPIPE` ignore guard:
  `signum = SIGPIPE (13)`, `oldact = NULL (0)` (guaranteeing zero user-memory writes),
  `sigsetsize = 8`, and `act->sa_handler = SIG_IGN (1)` (excluding asynchronous signal handlers). -/
def CallSpec.Precond (spec : CallSpec) (s : ByteEval.State) : Prop :=
  match spec.call with
  | .prctl => s.core.readReg .rdi = prSetNoNewPrivs
  | .seccomp => s.core.readReg .rdi = seccompSetModeFilter ∧ s.core.readReg .rsi = 0
  | .rtSigaction =>
      s.core.readReg .rdi = sigPipe ∧
      s.core.readReg .rdx = 0 ∧
      s.core.readReg .r10 = rtSigsetSize ∧
      slice s.core.memory (s.core.readReg .rsi) 8 = sigIgnBytes
  | _ => True

/-- Input byte slice passed from caller memory to the kernel before a syscall. -/
def CallSpec.inBytes (spec : CallSpec) (s : ByteEval.State) : List UInt8 :=
  match spec.call with
  | .write | .pwrite64 =>
      slice s.core.memory (s.core.readReg .rsi) (s.core.readReg .rdx).toNat
  | _ => []

/-- Output byte slice written by the kernel into caller memory upon return. -/
def CallSpec.outBytes (spec : CallSpec) (s : ByteEval.State) (mem : Memory) (result : Word) :
    List UInt8 :=
  match spec.memEffect with
  | .none | .terminates => []
  | .bufArg ptr _ =>
      if result.toNat < 2 ^ 63 then slice mem (s.core.readReg ptr) result.toNat else []
  | .fixedOut ptr sz =>
      if result = 0 then slice mem (s.core.readReg ptr) sz else []

/-- System-call trace event generated by `P0Syscall`, carrying register arguments,
input byte slice (`write`, `pwrite64`), output byte slice (`read`, `pread64`, `getdents64`,
`getrandom`, `clock_gettime`, `statx`), and optional return word (`none` for `exit_group`). -/
inductive P0Event where
  | call (c : P0Call) (args : List Word)
      (inBytes : List UInt8) (outBytes : List UInt8) (result : Option Word)
  | other (nr : Word)
  deriving DecidableEq, Repr

/-- Weak-frame operational step generated from a single `CallSpec` row. -/
def CallSpec.Transition (spec : CallSpec) (s : ByteEval.State)
    (ev : P0Event) (after : Option ByteEval.State) : Prop :=
  s.core.readReg .rax = UInt64.ofNat spec.nr ∧
  spec.Precond s ∧
  match spec.memEffect with
  | .terminates =>
      ev = .call spec.call (spec.argRegs.map s.core.readReg) (spec.inBytes s) [] none ∧
      after = none
  | _ =>
      ∃ mem result rcx r11 flags,
        spec.MemOk s mem ∧
        spec.RetOk s result ∧
        ev = .call spec.call (spec.argRegs.map s.core.readReg)
               (spec.inBytes s) (spec.outBytes s mem result) (some result) ∧
        after = some (returnedWithMem s mem result rcx r11 flags)

/-- Whether state `s` invokes a documented P0 syscall satisfying its sub-op precondition. -/
def P0Documented (s : ByteEval.State) : Prop :=
  ∃ c : P0Call, s.core.readReg .rax = UInt64.ofNat (p0Spec c).nr ∧ (p0Spec c).Precond s

/-- The generated P0 Linux x86-64 system-call transition relation. -/
inductive P0Syscall : ByteEval.State → P0Event → Option ByteEval.State → Prop
  | spec (c : P0Call) {s : ByteEval.State} {ev : P0Event} {after : Option ByteEval.State}
      (h : (p0Spec c).Transition s ev after) : P0Syscall s ev after
  | other {s : ByteEval.State} {after : Option ByteEval.State}
      (h : ¬ P0Documented s) :
      P0Syscall s (.other (s.core.readReg .rax)) after

/-- Memory-writing `prctl` sub-operations (e.g., `PR_GET_NAME = 16`, anything with
`rdi ≠ PR_SET_NO_NEW_PRIVS`) are excluded from `P0Documented`. -/
theorem prctl_other_not_documented {s : ByteEval.State}
    (hax : s.core.readReg .rax = 157) (hopt : s.core.readReg .rdi ≠ prSetNoNewPrivs) :
    ¬ P0Documented s := by
  rintro ⟨c, hnr, hpre⟩
  rw [hax] at hnr
  cases c with
  | prctl => exact hopt hpre
  | read | write | close | lseek | rtSigaction | pread64 | pwrite64 | getdents64
  | clockGettime | exitGroup | openat | seccomp | getrandom | statx =>
      exact absurd hnr (by decide)

/-- Non-guard `rt_sigaction` calls (non-null `oldact`, non-`SIGPIPE`, non-`SIG_IGN` handler,
or wrong `sigsetsize`) are excluded from `P0Documented` and cannot claim the zero-write
frame of `p0Spec .rtSigaction`. -/
theorem rtSigaction_other_not_documented {s : ByteEval.State}
    (hax : s.core.readReg .rax = 13)
    (hbad : ¬ (s.core.readReg .rdi = sigPipe ∧ s.core.readReg .rdx = 0 ∧
      s.core.readReg .r10 = rtSigsetSize ∧
      slice s.core.memory (s.core.readReg .rsi) 8 = sigIgnBytes)) :
    ¬ P0Documented s := by
  rintro ⟨c, hnr, hpre⟩
  rw [hax] at hnr
  cases c with
  | rtSigaction => exact hbad hpre
  | read | write | close | lseek | pread64 | pwrite64 | prctl | getdents64
  | clockGettime | exitGroup | openat | seccomp | getrandom | statx =>
      exact absurd hnr (by decide)

private theorem setReg_ne (c : Core) (r₁ r₂ : GPR) (v : Word) (hne : r₂ ≠ r₁) :
    (c.setReg r₁ v).readReg r₂ = c.readReg r₂ := by
  simp [Core.setReg, Core.readReg, hne]

/-- Every returning `CallSpec.Transition` preserves `rip + 2`, all memory permissions,
every memory byte outside its declared write window, and every register other than
`rax`, `rcx`, `r11` (in particular all SysV callee-saved registers). -/
theorem CallSpec.Transition.frame {spec : CallSpec} {s s' : ByteEval.State} {ev : P0Event}
    (ht : spec.Transition s ev (some s')) :
    s'.rip = s.rip + 2 ∧
    s'.core.memory.readable = s.core.memory.readable ∧
    s'.core.memory.writable = s.core.memory.writable ∧
    (∀ x, spec.OutsideMem s x → s'.core.memory.bytes x = s.core.memory.bytes x) ∧
    (∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .r11 → s'.core.readReg r = s.core.readReg r) := by
  obtain ⟨_, _, hbody⟩ := ht
  cases hme : spec.memEffect with
  | terminates =>
      rw [hme] at hbody
      cases hbody.2
  | none =>
      rw [hme] at hbody
      obtain ⟨mem, result, rcx, r11, flags, hmem, _, _, hsome⟩ := hbody
      cases hsome
      simp only [CallSpec.MemOk, hme] at hmem
      subst hmem
      refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun r hrax hrcx hr11 => ?_⟩
      show (((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11).readReg r = s.core.readReg r
      rw [setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]
  | bufArg ptr len =>
      rw [hme] at hbody
      obtain ⟨mem, result, rcx, r11, flags, hmem, _, _, hsome⟩ := hbody
      cases hsome
      simp only [CallSpec.MemOk, hme] at hmem
      refine ⟨rfl, hmem.1, hmem.2.1, fun x hout => ?_, fun r hrax hrcx hr11 => ?_⟩
      · simp only [CallSpec.OutsideMem, hme] at hout
        exact hmem.2.2 x hout
      · show (((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11).readReg r = s.core.readReg r
        rw [setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]
  | fixedOut ptr sz =>
      rw [hme] at hbody
      obtain ⟨mem, result, rcx, r11, flags, hmem, _, _, hsome⟩ := hbody
      cases hsome
      simp only [CallSpec.MemOk, hme] at hmem
      refine ⟨rfl, hmem.1, hmem.2.1, fun x hout => ?_, fun r hrax hrcx hr11 => ?_⟩
      · simp only [CallSpec.OutsideMem, hme] at hout
        exact hmem.2.2 x hout
      · show (((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11).readReg r = s.core.readReg r
        rw [setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]

/-- Agreement with `Process.Syscall`: every returning `write` transition of `Process.Syscall`
satisfies `(p0Spec .write).Transition` (recording the exact written byte slice in `inBytes`). -/
theorem write_of_syscall {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
    (hax : s.core.readReg .rax = 1)
    (hcount : result.toNat < 2 ^ 63 → result.toNat ≤ (s.core.readReg .rdx).toNat) :
    P0Syscall s
      (.call .write
        [s.core.readReg .rdi, s.core.readReg .rsi, s.core.readReg .rdx]
        (slice s.core.memory (s.core.readReg .rsi) (s.core.readReg .rdx).toNat)
        [] (some result))
      (some (returned s result rcx r11 flags)) := by
  refine .spec .write ⟨hax, trivial, s.core.memory, result, rcx, r11, flags, rfl, hcount, rfl, ?_⟩
  rfl

/-- Agreement with `Process.Syscall`: every `prctl(PR_SET_NO_NEW_PRIVS, …)` transition
satisfies `P0Syscall`. -/
theorem prctl_of_syscall {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
    (hax : s.core.readReg .rax = 157) (hopt : s.core.readReg .rdi = prSetNoNewPrivs) :
    P0Syscall s
      (.call .prctl
        [s.core.readReg .rdi, s.core.readReg .rsi, s.core.readReg .rdx,
         s.core.readReg .r10, s.core.readReg .r8] [] [] (some result))
      (some (returned s result rcx r11 flags)) := by
  refine .spec .prctl ⟨hax, hopt, s.core.memory, result, rcx, r11, flags, rfl, trivial, rfl, ?_⟩
  rfl

/-- Agreement with `Process.Syscall`: every `seccomp(SECCOMP_SET_MODE_FILTER, 0, …)`
transition satisfies `P0Syscall`. -/
theorem seccomp_of_syscall {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
    (hax : s.core.readReg .rax = 317)
    (hop : s.core.readReg .rdi = seccompSetModeFilter) (hflags : s.core.readReg .rsi = 0) :
    P0Syscall s
      (.call .seccomp
        [s.core.readReg .rdi, s.core.readReg .rsi, s.core.readReg .rdx] [] [] (some result))
      (some (returned s result rcx r11 flags)) := by
  refine .spec .seccomp ⟨hax, ⟨hop, hflags⟩, s.core.memory, result, rcx, r11, flags, rfl, trivial, rfl, ?_⟩
  rfl

/-- Startup `rt_sigaction(SIGPIPE, {sa_handler = SIG_IGN}, NULL, 8)` guard satisfies `P0Syscall`
with zero user-memory writes. -/
theorem rtSigaction_sigpipe_ign {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
    (hax : s.core.readReg .rax = 13)
    (hsig : s.core.readReg .rdi = sigPipe)
    (hold : s.core.readReg .rdx = 0)
    (hsz : s.core.readReg .r10 = rtSigsetSize)
    (hign : slice s.core.memory (s.core.readReg .rsi) 8 = sigIgnBytes) :
    P0Syscall s
      (.call .rtSigaction
        [s.core.readReg .rdi, s.core.readReg .rsi, s.core.readReg .rdx, s.core.readReg .r10]
        [] [] (some result))
      (some (returned s result rcx r11 flags)) := by
  refine .spec .rtSigaction
    ⟨hax, ⟨hsig, hold, hsz, hign⟩, s.core.memory, result, rcx, r11, flags, rfl, trivial, rfl, ?_⟩
  rfl

/-- Agreement with unified weak-frame `IoSyscall.read`: every `IoSyscall.read` transition
satisfies `P0Syscall` and records the exact read byte slice `bytes` in `outBytes`. -/
theorem read_of_ioSyscall {s : ByteEval.State} {mem : Memory} {bytes : List UInt8}
    {result rcx r11 : Word} {flags : ByteEval.Flags}
    (hax : s.core.readReg .rax = 0)
    (hframe : WritesWithin s.core.memory mem (s.core.readReg .rsi) (s.core.readReg .rdx).toNat)
    (hcount : result.toNat < 2 ^ 63 →
      result.toNat ≤ (s.core.readReg .rdx).toNat ∧
      bytes = slice mem (s.core.readReg .rsi) result.toNat)
    (herr : 2 ^ 63 ≤ result.toNat → bytes = []) :
    P0Syscall s
      (.call .read
        [s.core.readReg .rdi, s.core.readReg .rsi, s.core.readReg .rdx]
        [] bytes (some result))
      (some (returnedWithMem s mem result rcx r11 flags)) := by
  have hout : (p0Spec .read).outBytes s mem result = bytes := by
    simp only [CallSpec.outBytes, p0Spec]
    by_cases hlt : result.toNat < 2 ^ 63
    · simp only [hlt, ↓reduceIte]
      exact (hcount hlt).2.symm
    · simp only [hlt, ↓reduceIte]
      exact (herr (Nat.le_of_not_lt hlt)).symm
  refine .spec .read ⟨hax, trivial, mem, result, rcx, r11, flags, hframe,
    fun hlt => (hcount hlt).1, ?_, rfl⟩
  rw [← hout]
  rfl

/-! ## Bridge from `P0Event` to `IxCC.Sys.Answer` (`Prog.next` / `Tier1S`) -/

/-- Project a returning `P0Event` (with its recorded byte slices) to the corresponding
`IxCC.Sys.Answer` for `IxCC.Sys.Prog.next` / `Tier1S`. -/
def P0Event.toAnswer? : P0Event → Option IxCC.Sys.Answer
  | .call c _ _ outBytes (some res) =>
      match IxCC.Sys.Errno.ofSyscallRet res with
      | some e => some (.err e)
      | none =>
          if res.toNat < 2 ^ 63 then
            match c with
            | .read => some (.readOk ⟨outBytes.toArray⟩)
            | .write => some (.writeOk res.toNat)
            | .openat =>
                if res.toNat < 2 ^ 31 then some (.openatOk ⟨UInt32.ofNat res.toNat⟩) else none
            | .close =>
                if res = 0 then some .closeOk else none
            | .lseek => some (.lseekOk res.toNat)
            | .pread64 => some (.preadOk ⟨outBytes.toArray⟩)
            | .pwrite64 => some (.pwriteOk res.toNat)
            | .getdents64 => some (.getdentsOk ⟨outBytes.toArray⟩)
            | .clockGettime =>
                if res = 0 then
                  (IxCC.Sys.Timespec.ofBytes? ⟨outBytes.toArray⟩).map .clockOk
                else none
            | .getrandom => some (.getrandomOk ⟨outBytes.toArray⟩)
            | .statx =>
                if res = 0 then some (.statxOk ⟨outBytes.toArray⟩) else none
            | .prctl | .seccomp | .rtSigaction | .exitGroup => none
          else
            none
  | _ => none

private theorem slice_length (m : Memory) (a : Word) (n : Nat) : (slice m a n).length = n := by
  simp [slice]

/-- Every `read` transition whose `P0Event` projects to `ans` decodes validly against
`Op.read fd count` (the recorded `outBytes` satisfy `bs.size ≤ count`). -/
theorem read_transition_toAnswer_valid {s s' : ByteEval.State} {ev : P0Event}
    {ans : IxCC.Sys.Answer} {fd : IxCC.Sys.Fd}
    (ht : (p0Spec .read).Transition s ev (some s'))
    (hproj : ev.toAnswer? = some ans) :
    ∃ r, IxCC.Sys.Answer.decode (.read fd (s.core.readReg .rdx).toNat) ans = some r := by
  obtain ⟨_, _, mem, result, rcx, r11, flags, _, hret, hev, _⟩ := ht
  subst hev
  simp only [P0Event.toAnswer?] at hproj
  cases herr : IxCC.Sys.Errno.ofSyscallRet result with
  | some e =>
      rw [herr] at hproj
      cases hproj
      exact ⟨.error e, rfl⟩
  | none =>
      rw [herr] at hproj
      by_cases hlt : result.toNat < 2 ^ 63
      · simp only [hlt, ↓reduceIte] at hproj
        cases hproj
        have hle : result.toNat ≤ (s.core.readReg .rdx).toNat := hret hlt
        have hsz : (⟨((p0Spec .read).outBytes s mem result).toArray⟩ : ByteArray).size ≤
            (s.core.readReg .rdx).toNat := by
          simp only [ByteArray.size, List.size_toArray, CallSpec.outBytes, p0Spec, hlt,
            ↓reduceIte, slice_length]
          exact hle
        exact ⟨.ok ⟨((p0Spec .read).outBytes s mem result).toArray⟩,
          by simp [IxCC.Sys.Answer.decode, hsz]⟩
      · simp [hlt] at hproj

/-- Every `write` transition whose `P0Event` projects to `ans` decodes validly against
`Op.write fd inBytes` (`result ≤ inBytes.size`). -/
theorem write_transition_toAnswer_valid {s s' : ByteEval.State} {ev : P0Event}
    {ans : IxCC.Sys.Answer} {fd : IxCC.Sys.Fd}
    (ht : (p0Spec .write).Transition s ev (some s'))
    (hproj : ev.toAnswer? = some ans) :
    ∃ r, IxCC.Sys.Answer.decode (.write fd ⟨((p0Spec .write).inBytes s).toArray⟩) ans = some r := by
  obtain ⟨_, _, mem, result, rcx, r11, flags, _, hret, hev, _⟩ := ht
  subst hev
  simp only [P0Event.toAnswer?] at hproj
  cases herr : IxCC.Sys.Errno.ofSyscallRet result with
  | some e =>
      rw [herr] at hproj
      cases hproj
      exact ⟨.error e, rfl⟩
  | none =>
      rw [herr] at hproj
      by_cases hlt : result.toNat < 2 ^ 63
      · simp only [hlt, ↓reduceIte] at hproj
        cases hproj
        have hle : result.toNat ≤ (⟨((p0Spec .write).inBytes s).toArray⟩ : ByteArray).size := by
          simp only [ByteArray.size, List.size_toArray, CallSpec.inBytes, p0Spec, slice_length]
          exact hret hlt
        exact ⟨.ok result.toNat, by simp [IxCC.Sys.Answer.decode, hle]⟩
      · simp [hlt] at hproj

/-- Every `pread64` transition whose `P0Event` projects to `ans` decodes validly against
`Op.pread64 fd count offset`. -/
theorem pread64_transition_toAnswer_valid {s s' : ByteEval.State} {ev : P0Event}
    {ans : IxCC.Sys.Answer} {fd : IxCC.Sys.Fd} {off : UInt64}
    (ht : (p0Spec .pread64).Transition s ev (some s'))
    (hproj : ev.toAnswer? = some ans) :
    ∃ r, IxCC.Sys.Answer.decode (.pread64 fd (s.core.readReg .rdx).toNat off) ans = some r := by
  obtain ⟨_, _, mem, result, rcx, r11, flags, _, hret, hev, _⟩ := ht
  subst hev
  simp only [P0Event.toAnswer?] at hproj
  cases herr : IxCC.Sys.Errno.ofSyscallRet result with
  | some e =>
      rw [herr] at hproj
      cases hproj
      exact ⟨.error e, rfl⟩
  | none =>
      rw [herr] at hproj
      by_cases hlt : result.toNat < 2 ^ 63
      · simp only [hlt, ↓reduceIte] at hproj
        cases hproj
        have hsz : (⟨((p0Spec .pread64).outBytes s mem result).toArray⟩ : ByteArray).size ≤
            (s.core.readReg .rdx).toNat := by
          simp only [ByteArray.size, List.size_toArray, CallSpec.outBytes, p0Spec, hlt,
            ↓reduceIte, slice_length]
          exact hret hlt
        exact ⟨.ok ⟨((p0Spec .pread64).outBytes s mem result).toArray⟩,
          by simp [IxCC.Sys.Answer.decode, hsz]⟩
      · simp [hlt] at hproj

/-- Every `statx` transition whose `P0Event` projects to `ans` decodes validly against
`Op.statx dirfd path flags mask` (yielding an exact 256-byte `struct statx` on success). -/
theorem statx_transition_toAnswer_valid {s s' : ByteEval.State} {ev : P0Event}
    {ans : IxCC.Sys.Answer} {dirfd : IxCC.Sys.DirFd} {path : ByteArray} {fl mask : UInt32}
    (ht : (p0Spec .statx).Transition s ev (some s'))
    (hproj : ev.toAnswer? = some ans) :
    ∃ r, IxCC.Sys.Answer.decode (.statx dirfd path fl mask) ans = some r := by
  obtain ⟨_, _, mem, result, rcx, r11, flags, _, _, hev, _⟩ := ht
  subst hev
  simp only [P0Event.toAnswer?] at hproj
  cases herr : IxCC.Sys.Errno.ofSyscallRet result with
  | some e =>
      rw [herr] at hproj
      cases hproj
      exact ⟨.error e, rfl⟩
  | none =>
      rw [herr] at hproj
      by_cases hlt : result.toNat < 2 ^ 63
      · simp only [hlt, ↓reduceIte] at hproj
        by_cases hz : result = 0
        · subst hz
          simp only [↓reduceIte] at hproj
          cases hproj
          have hsz : (⟨((p0Spec .statx).outBytes s mem 0).toArray⟩ : ByteArray).size =
              IxCC.Sys.StatxFlags.structSize := by
            simp [ByteArray.size, CallSpec.outBytes, p0Spec, slice_length,
              IxCC.Sys.StatxFlags.structSize]
          exact ⟨.ok ⟨((p0Spec .statx).outBytes s mem 0).toArray⟩,
            by simp [IxCC.Sys.Answer.decode, hsz]⟩
        · simp [p0Spec, hz] at hproj
      · simp [hlt] at hproj

/-- Every `getdents64` transition whose `P0Event` projects to `ans` decodes validly against
`Op.getdents64 fd count`. -/
theorem getdents64_transition_toAnswer_valid {s s' : ByteEval.State} {ev : P0Event}
    {ans : IxCC.Sys.Answer} {fd : IxCC.Sys.Fd}
    (ht : (p0Spec .getdents64).Transition s ev (some s'))
    (hproj : ev.toAnswer? = some ans) :
    ∃ r, IxCC.Sys.Answer.decode (.getdents64 fd (s.core.readReg .rdx).toNat) ans = some r := by
  obtain ⟨_, _, mem, result, rcx, r11, flags, _, hret, hev, _⟩ := ht
  subst hev
  simp only [P0Event.toAnswer?] at hproj
  cases herr : IxCC.Sys.Errno.ofSyscallRet result with
  | some e =>
      rw [herr] at hproj
      cases hproj
      exact ⟨.error e, rfl⟩
  | none =>
      rw [herr] at hproj
      by_cases hlt : result.toNat < 2 ^ 63
      · simp only [hlt, ↓reduceIte] at hproj
        cases hproj
        have hsz : (⟨((p0Spec .getdents64).outBytes s mem result).toArray⟩ : ByteArray).size ≤
            (s.core.readReg .rdx).toNat := by
          simp only [ByteArray.size, List.size_toArray, CallSpec.outBytes, p0Spec, hlt,
            ↓reduceIte, slice_length]
          exact hret hlt
        exact ⟨.ok ⟨((p0Spec .getdents64).outBytes s mem result).toArray⟩,
          by simp [IxCC.Sys.Answer.decode, hsz]⟩
      · simp [hlt] at hproj

/-! ## 2. Generated Typed x86 `Shell.Program` Procedure Templates -/

private def movI (r : GPR) (v : Nat) : Shell.Instr :=
  .instr (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))

private def movR (d s : GPR) : Shell.Instr :=
  .instr (X86.Instr.mov .w64 d (.reg s))

/-- Generate the raw Linux x86-64 shell block for `spec`:
- moves `rcx → r10` when `spec.arity ≥ 4` (SysV C-ABI arg 4 → Linux syscall ABI arg 4);
- loads `rax := spec.nr`;
- executes `.syscall`;
- terminates with `.ud2` + self-loop when `spec.memEffect = .terminates`, else `.ret`. -/
def CallSpec.emitBlock (spec : CallSpec) (selfBlock : Nat := 0) : Shell.Block :=
  let prep : Array Shell.Instr :=
    if 4 ≤ spec.arity then #[movR .r10 .rcx, movI .rax spec.nr, .syscall]
    else #[movI .rax spec.nr, .syscall]
  match spec.memEffect with
  | .terminates => { instructions := prep.push .ud2, terminator := .jump (UInt32.ofNat selfBlock) }
  | _ => { instructions := prep, terminator := .ret }

/-- Standalone one-block `Shell.Program` template for `spec`. -/
def CallSpec.emitProc (spec : CallSpec) : Shell.Program :=
  { blocks := #[spec.emitBlock] }

/-- Every P0 procedure template is accepted by `Shell.Program.valid`. -/
theorem p0Table_emitProc_valid (c : P0Call) :
    (CallSpec.emitProc (p0Spec c)).valid = true := by
  cases c <;> decide +kernel

/-- Every P0 procedure template encodes cleanly with `Shell.encode`. -/
theorem p0Table_emitProc_encodes (c : P0Call) :
    (Shell.encode (CallSpec.emitProc (p0Spec c))).isOk = true := by
  cases c <;> decide +kernel

/-! ## 3. Generated Classic-BPF Seccomp Filter + Deduplication & Byte-Encoding Soundness -/

/-- `AUDIT_ARCH_X86_64` (`<linux/audit.h>`). -/
def auditArchX8664 : Nat := 0xC000003E
/-- `SECCOMP_RET_KILL_PROCESS` (`<linux/seccomp.h>`). -/
def seccompRetKillProcess : Nat := 0x80000000
/-- `SECCOMP_RET_ALLOW` (`<linux/seccomp.h>`). -/
def seccompRetAllow : Nat := 0x7FFF0000

/-- Classic-BPF opcode `BPF_LD | BPF_W | BPF_ABS`. -/
def bpfLdW : Nat := 0x20
/-- Classic-BPF opcode `BPF_JMP | BPF_JEQ | BPF_K`. -/
def bpfJmpJeqK : Nat := 0x15
/-- Classic-BPF opcode `BPF_RET | BPF_K`. -/
def bpfRetK : Nat := 0x06

/-- One classic-BPF instruction (`struct sock_filter`). -/
structure BpfInstr where
  code : Nat
  jt : Nat
  jf : Nat
  k : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Encode one classic-BPF instruction as 8 little-endian bytes (`X86.Exe.bpf`). -/
def BpfInstr.encode (i : BpfInstr) : List UInt8 :=
  bpf i.code i.jt i.jf i.k

/-- Whether `jt` and `jf` fit in the 8-bit jump fields of `struct sock_filter`. -/
def BpfInstr.fitsU8 (i : BpfInstr) : Prop :=
  i.jt < 256 ∧ i.jf < 256

/-- Whether all four fields of `struct sock_filter` fit without truncation (`u16`, `u8`, `u8`, `u32`). -/
def BpfInstr.fitsEnc (i : BpfInstr) : Prop :=
  i.code < 2 ^ 16 ∧ i.jt < 256 ∧ i.jf < 256 ∧ i.k < 2 ^ 32

/-- Decode 8 little-endian bytes of `struct sock_filter` back into a `BpfInstr`. -/
def BpfInstr.decode : List UInt8 → Option BpfInstr
  | [c0, c1, jt, jf, k0, k1, k2, k3] =>
      let code := c0.toNat + 256 * c1.toNat
      let k := k0.toNat + 256 * (k1.toNat + 256 * (k2.toNat + 256 * k3.toNat))
      some ⟨code, jt.toNat, jf.toNat, k⟩
  | _ => none

private theorem le32_eq (n : Nat) :
    le32 n = [UInt8.ofNat n, UInt8.ofNat (n / 256), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 16777216)] := by
  simp [le32, List.range_succ]

theorem BpfInstr.decode_encode {i : BpfInstr} (h : i.fitsEnc) :
    BpfInstr.decode i.encode = some i := by
  cases i with
  | mk code jt jf k =>
      obtain ⟨hc, hjt, hjf, hk⟩ := h
      dsimp only at hc hjt hjf hk
      simp only [BpfInstr.encode, bpf, le16, le32_eq, BpfInstr.decode, List.cons_append, List.nil_append]
      congr 1
      simp only [BpfInstr.mk.injEq, UInt8.toNat_ofNat']
      refine ⟨by omega, by omega, by omega, by omega⟩

/-- A classic-BPF program. -/
abbrev BpfProgram := List BpfInstr

/-- Encode a classic-BPF program to bytes (`8 * prog.length` bytes). -/
def BpfProgram.encode (prog : BpfProgram) : List UInt8 :=
  prog.flatMap BpfInstr.encode

/-- Decode a byte stream into a `BpfProgram` (8 bytes per `struct sock_filter`). -/
def BpfProgram.decode : List UInt8 → Option BpfProgram
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      match BpfInstr.decode [b0, b1, b2, b3, b4, b5, b6, b7], BpfProgram.decode rest with
      | some ins, some tail => some (ins :: tail)
      | _, _ => none
  | _ => none

theorem BpfInstr.encode_length (i : BpfInstr) : i.encode.length = 8 := by
  simp [BpfInstr.encode, bpf, le16, le32]

theorem BpfProgram.encode_length (prog : BpfProgram) :
    (BpfProgram.encode prog).length = 8 * prog.length := by
  induction prog with
  | nil => rfl
  | cons i rest ih =>
      simp only [BpfProgram.encode, List.flatMap_cons, List.length_append,
        BpfInstr.encode_length, List.length_cons]
      change 8 + (BpfProgram.encode rest).length = 8 * (rest.length + 1)
      rw [ih]
      omega

theorem BpfProgram.decode_encode {prog : BpfProgram} (h : ∀ ins ∈ prog, ins.fitsEnc) :
    BpfProgram.decode (BpfProgram.encode prog) = some prog := by
  induction prog with
  | nil => rfl
  | cons i rest ih =>
      have hi : i.fitsEnc := h i (List.mem_cons_self ..)
      have hrest : ∀ ins ∈ rest, ins.fitsEnc := fun ins hm => h ins (List.mem_cons_of_mem _ hm)
      have hdec := BpfInstr.decode_encode hi
      have htail := ih hrest
      simp only [BpfProgram.encode, List.flatMap_cons, BpfInstr.encode, bpf, le16, le32_eq,
        List.cons_append, List.nil_append, BpfProgram.decode]
      simp only [BpfInstr.encode, bpf, le16, le32_eq, List.cons_append, List.nil_append] at hdec
      simp only [BpfProgram.encode] at htail
      rw [hdec, htail]

/-- Pure operational evaluator for classic-BPF seccomp filters over `struct seccomp_data`
fields `nr` (offset 0) and `arch` (offset 4). Structurally recursive on step budget. -/
def BpfProgram.evalAt (prog : BpfProgram) (arch nr : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, pc, acc =>
      match prog[pc]? with
      | none => none
      | some ins =>
          if ins.code == bpfLdW then
            let v := if ins.k == 0 then nr else if ins.k == 4 then arch else 0
            evalAt prog arch nr fuel (pc + 1) v
          else if ins.code == bpfJmpJeqK then
            let nextPc := if acc == ins.k then pc + 1 + ins.jt else pc + 1 + ins.jf
            evalAt prog arch nr fuel nextPc acc
          else if ins.code == bpfRetK then
            some ins.k
          else
            none

/-- Evaluate a classic-BPF seccomp program from `pc = 0`, `A = 0` with budget `prog.length + 1`. -/
def BpfProgram.eval (prog : BpfProgram) (arch nr : Nat) : Option Nat :=
  prog.evalAt arch nr (prog.length + 1) 0 0

/-- Comparison chain checking each allowed syscall number in `nrs`, jumping to `ALLOW`
(past the remaining checks and the `KILL` instruction) on match, or falling through to `KILL`. -/
def checkChain : List Nat → BpfProgram
  | [] => []
  | nr :: rest => ⟨bpfJmpJeqK, rest.length + 1, 0, nr⟩ :: checkChain rest

theorem checkChain_length (nrs : List Nat) : (checkChain nrs).length = nrs.length := by
  induction nrs with
  | nil => rfl
  | cons _ rest ih => simp [checkChain, ih]

/-- Generate the classic-BPF seccomp filter allowing exactly `nrs` on x86-64. -/
def seccompBpfNrs (nrs : List Nat) : BpfProgram :=
  [ ⟨bpfLdW, 0, 0, 4⟩,
    ⟨bpfJmpJeqK, 0, nrs.length + 1, auditArchX8664⟩,
    ⟨bpfLdW, 0, 0, 0⟩ ] ++
  checkChain nrs ++
  [ ⟨bpfRetK, 0, 0, seccompRetKillProcess⟩,
    ⟨bpfRetK, 0, 0, seccompRetAllow⟩ ]

/-- Canonical deduplication of `allowed` against `P0Call.all`:
contains every `c ∈ allowed` at most once, so `(dedupCalls allowed).length ≤ P0Call.all.length`
even when `allowed` contains arbitrarily many duplicates. -/
private def memCallBool (c : P0Call) : List P0Call → Bool
  | [] => false
  | x :: xs => decide (c = x) || memCallBool c xs

private theorem memCallBool_iff (c : P0Call) (l : List P0Call) :
    memCallBool c l = true ↔ c ∈ l := by
  induction l with
  | nil => simp [memCallBool]
  | cons x xs ih => simp [memCallBool, ih]

def dedupCalls (allowed : List P0Call) : List P0Call :=
  P0Call.all.filter (fun c => memCallBool c allowed)

theorem dedupCalls_length_le (allowed : List P0Call) :
    (dedupCalls allowed).length ≤ P0Call.all.length :=
  List.length_filter_le _ _

theorem dedupCalls_nodup (allowed : List P0Call) :
    (dedupCalls allowed).Nodup :=
  P0Call.all_nodup.filter _

theorem mem_dedupCalls {allowed : List P0Call} {c : P0Call} :
    c ∈ dedupCalls allowed ↔ c ∈ allowed := by
  simp [dedupCalls, P0Call.mem_all, memCallBool_iff]

/-- Generate the classic-BPF seccomp filter allowing exactly the reached `P0Call`s on x86-64,
deduplicated canonically so jump offsets always fit in 8-bit `sock_filter` fields. -/
def seccompBpf (allowed : List P0Call) : BpfProgram :=
  seccompBpfNrs ((dedupCalls allowed).map fun c => (p0Spec c).nr)

/-- Encoded bytes of the generated seccomp filter (`8 * ((dedupCalls allowed).length + 5)` bytes). -/
def seccompFilter (allowed : List P0Call) : List UInt8 :=
  (seccompBpf allowed).encode

theorem seccompBpfNrs_length (nrs : List Nat) :
    (seccompBpfNrs nrs).length = nrs.length + 5 := by
  simp [seccompBpfNrs, checkChain_length]

theorem seccompBpf_length (allowed : List P0Call) :
    (seccompBpf allowed).length = (dedupCalls allowed).length + 5 := by
  simp [seccompBpf, seccompBpfNrs_length]

theorem seccompBpf_length_le (allowed : List P0Call) :
    (seccompBpf allowed).length ≤ P0Call.all.length + 5 := by
  rw [seccompBpf_length]
  have h := dedupCalls_length_le allowed
  omega

theorem seccompFilter_length (allowed : List P0Call) :
    (seccompFilter allowed).length = 8 * ((dedupCalls allowed).length + 5) := by
  simp [seccompFilter, BpfProgram.encode_length, seccompBpf_length]

/-- Every instruction in `seccompBpfNrs nrs` fits in 8-bit BPF jump offsets whenever
`nrs.length ≤ 253`. -/
theorem seccompBpfNrs_fitsU8 {nrs : List Nat} (hlen : nrs.length ≤ 253) :
    ∀ ins ∈ seccompBpfNrs nrs, ins.fitsU8 := by
  have hchain : ∀ (l : List Nat), l.length ≤ 253 → ∀ ins ∈ checkChain l, ins.fitsU8 := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons x xs ih =>
        intro hl ins hmem
        simp only [checkChain, List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · simp only [BpfInstr.fitsU8]; simp only [List.length_cons] at hl; omega
        · exact ih (by simp only [List.length_cons] at hl; omega) ins hrest
  intro ins hmem
  simp only [seccompBpfNrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ((rfl | rfl | rfl) | hc) | (rfl | rfl)
  · exact ⟨by decide, by decide⟩
  · simp only [BpfInstr.fitsU8]; omega
  · exact ⟨by decide, by decide⟩
  · exact hchain nrs hlen ins hc
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

/-- Every instruction in `seccompBpfNrs nrs` fits all `struct sock_filter` field widths
(`u16` code, `u8` `jt`/`jf`, `u32` `k`) whenever `nrs.length ≤ 253` and every `nr < 2^32`. -/
theorem seccompBpfNrs_fitsEnc {nrs : List Nat} (hlen : nrs.length ≤ 253)
    (hu32 : ∀ nr ∈ nrs, nr < 2 ^ 32) :
    ∀ ins ∈ seccompBpfNrs nrs, ins.fitsEnc := by
  have hchain : ∀ (l : List Nat), l.length ≤ 253 → (∀ nr ∈ l, nr < 2 ^ 32) →
      ∀ ins ∈ checkChain l, ins.fitsEnc := by
    intro l
    induction l with
    | nil => intro _ _ _ h; cases h
    | cons x xs ih =>
        intro hl h32 ins hmem
        simp only [checkChain, List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · simp only [BpfInstr.fitsEnc]
          refine ⟨by decide, ?_, by decide, h32 x (List.mem_cons_self ..)⟩
          simp only [List.length_cons] at hl; omega
        · exact ih (by simp only [List.length_cons] at hl; omega)
            (fun nr hm => h32 nr (List.mem_cons_of_mem _ hm)) ins hrest
  intro ins hmem
  simp only [seccompBpfNrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with ((rfl | rfl | rfl) | hc) | (rfl | rfl)
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · simp only [BpfInstr.fitsEnc]
    exact ⟨by decide, by decide, by omega, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact hchain nrs hlen hu32 ins hc
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩

/-- Every instruction in `seccompBpf allowed` fits in 8-bit `jt`/`jf` jump fields for
**any** `allowed : List P0Call` (even with arbitrarily many duplicates). -/
theorem seccompBpf_fitsU8 (allowed : List P0Call) :
    ∀ ins ∈ seccompBpf allowed, ins.fitsU8 := by
  apply seccompBpfNrs_fitsU8
  have hlen := dedupCalls_length_le allowed
  have hall : P0Call.all.length = 15 := rfl
  simp only [List.length_map]
  omega

/-- Every instruction in `seccompBpf allowed` fits in 32-bit `k` (`< 2^32`). -/
theorem seccompBpf_nr_fitsU32 (allowed : List P0Call) :
    ∀ ins ∈ seccompBpf allowed, ins.k < 2 ^ 32 := by
  intro ins hmem
  have henc : ins.fitsEnc := by
    apply seccompBpfNrs_fitsEnc _ _ ins hmem
    · have hlen := dedupCalls_length_le allowed
      have hall : P0Call.all.length = 15 := rfl
      simp only [List.length_map]; omega
    · intro nr hnr
      rcases List.mem_map.1 hnr with ⟨c, _, rfl⟩
      exact p0Spec_nr_fitsU32 c
  exact henc.2.2.2

/-- Every instruction in `seccompBpf allowed` fits every `struct sock_filter` field width. -/
theorem seccompBpf_fitsEnc (allowed : List P0Call) :
    ∀ ins ∈ seccompBpf allowed, ins.fitsEnc := by
  apply seccompBpfNrs_fitsEnc
  · have hlen := dedupCalls_length_le allowed
    have hall : P0Call.all.length = 15 := rfl
    simp only [List.length_map]; omega
  · intro nr hnr
    rcases List.mem_map.1 hnr with ⟨c, _, rfl⟩
    exact p0Spec_nr_fitsU32 c

/-- **Byte-level `sock_filter` encoding soundness**: decoding the emitted byte array
`seccompFilter allowed` recovers `seccompBpf allowed` losslessly with zero truncation or
mod-256 jump wraparound, for any `allowed : List P0Call`. -/
theorem seccompFilter_decode (allowed : List P0Call) :
    BpfProgram.decode (seccompFilter allowed) = some (seccompBpf allowed) :=
  BpfProgram.decode_encode (seccompBpf_fitsEnc allowed)

private theorem getElem?_append_right_eq {α : Type} (l₁ l₂ : List α) (k : Nat) :
    (l₁ ++ l₂)[l₁.length + k]? = l₂[k]? := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
      simp only [List.cons_append, List.length_cons]
      have h : xs.length + 1 + k = (xs.length + k) + 1 := by omega
      rw [h, List.getElem?_cons_succ]
      exact ih

private def killInstr : BpfInstr := ⟨bpfRetK, 0, 0, seccompRetKillProcess⟩
private def allowInstr : BpfInstr := ⟨bpfRetK, 0, 0, seccompRetAllow⟩

private theorem evalAt_checkChain (pre : BpfProgram) (arch nr : Nat) :
    ∀ (nrs : List Nat) (fuel : Nat),
      nrs.length + 2 ≤ fuel →
      let prog := pre ++ checkChain nrs ++ [killInstr, allowInstr]
      prog.evalAt arch nr fuel pre.length nr =
        if nr ∈ nrs then some seccompRetAllow else some seccompRetKillProcess
  | [], fuel, hfuel => by
      intro prog
      cases fuel with
      | zero => omega
      | succ f =>
          have hprog : prog = pre ++ [killInstr, allowInstr] := by
            simp [prog, checkChain]
          have hget : prog[pre.length]? = some killInstr := by
            rw [hprog]
            have h := getElem?_append_right_eq pre [killInstr, allowInstr] 0
            rw [Nat.add_zero] at h
            exact h
          simp [BpfProgram.evalAt, hget, killInstr, bpfRetK, bpfLdW, bpfJmpJeqK]
  | x :: xs, fuel, hfuel => by
      intro prog
      cases fuel with
      | zero => omega
      | succ f =>
          let stepIns : BpfInstr := ⟨bpfJmpJeqK, xs.length + 1, 0, x⟩
          have hprog : prog = pre ++ (stepIns :: (checkChain xs ++ [killInstr, allowInstr])) := by
            simp [prog, stepIns, checkChain, List.append_assoc]
          have hget : prog[pre.length]? = some stepIns := by
            rw [hprog]
            have h := getElem?_append_right_eq pre (stepIns :: (checkChain xs ++ [killInstr, allowInstr])) 0
            rw [Nat.add_zero] at h
            exact h
          simp only [BpfProgram.evalAt, hget, stepIns, bpfJmpJeqK, bpfLdW, beq_iff_eq,
            show ¬ (0x15 = 0x20) from by decide, ↓reduceIte]
          by_cases hEq : nr = x
          · simp only [hEq, ↓reduceIte, List.mem_cons, true_or]
            cases f with
            | zero => simp only [List.length_cons] at hfuel; omega
            | succ f' =>
                have hallow : prog[pre.length + 1 + (xs.length + 1)]? = some allowInstr := by
                  have hsplit : prog = (pre ++ [stepIns] ++ checkChain xs) ++ [killInstr, allowInstr] := by
                    simp [prog, stepIns, checkChain, List.append_assoc]
                  rw [hsplit]
                  have hlen : (pre ++ [stepIns] ++ checkChain xs).length = pre.length + 1 + xs.length := by
                    simp [checkChain_length]
                    omega
                  have hidx : pre.length + 1 + (xs.length + 1) =
                      (pre ++ [stepIns] ++ checkChain xs).length + 1 := by
                    rw [hlen]; omega
                  rw [hidx, getElem?_append_right_eq]
                  rfl
                simp [BpfProgram.evalAt, hallow, allowInstr, bpfRetK, bpfLdW, bpfJmpJeqK]
          · simp only [hEq, ↓reduceIte, Nat.add_zero, List.mem_cons, false_or]
            have hpre' : pre.length + 1 = (pre ++ [stepIns]).length := by simp
            have hprog' : prog = (pre ++ [stepIns]) ++ checkChain xs ++ [killInstr, allowInstr] := by
              simp [prog, stepIns, checkChain, List.append_assoc]
            rw [hpre', hprog']
            exact evalAt_checkChain (pre ++ [stepIns]) arch nr xs f
              (by simp only [List.length_cons] at hfuel; omega)

/-- **Soundness of generated classic-BPF seccomp filter**:
evaluating `seccompBpfNrs nrs` on `(arch, nr)` returns `some SECCOMP_RET_ALLOW` iff
`arch = AUDIT_ARCH_X86_64 ∧ nr ∈ nrs`, and `some SECCOMP_RET_KILL_PROCESS` otherwise. -/
theorem seccompBpfNrs_sound (nrs : List Nat) (arch nr : Nat) :
    (seccompBpfNrs nrs).eval arch nr =
      if arch = auditArchX8664 ∧ nr ∈ nrs then some seccompRetAllow
      else some seccompRetKillProcess := by
  unfold BpfProgram.eval
  rw [seccompBpfNrs_length]
  let hdr : BpfProgram :=
    [ ⟨bpfLdW, 0, 0, 4⟩,
      ⟨bpfJmpJeqK, 0, nrs.length + 1, auditArchX8664⟩,
      ⟨bpfLdW, 0, 0, 0⟩ ]
  have h0 : (seccompBpfNrs nrs)[0]? = some ⟨bpfLdW, 0, 0, 4⟩ := rfl
  have h1 : (seccompBpfNrs nrs)[1]? = some ⟨bpfJmpJeqK, 0, nrs.length + 1, auditArchX8664⟩ := rfl
  have h2 : (seccompBpfNrs nrs)[2]? = some ⟨bpfLdW, 0, 0, 0⟩ := rfl
  have hstep0 : (seccompBpfNrs nrs).evalAt arch nr (nrs.length + 6) 0 0 =
      (seccompBpfNrs nrs).evalAt arch nr (nrs.length + 5) 1 arch := by
    simp [BpfProgram.evalAt, h0, bpfLdW]
  rw [show nrs.length + 5 + 1 = nrs.length + 6 from rfl, hstep0]
  by_cases harch : arch = auditArchX8664
  · have hstep1 : (seccompBpfNrs nrs).evalAt arch nr (nrs.length + 5) 1 arch =
        (seccompBpfNrs nrs).evalAt arch nr (nrs.length + 4) 2 arch := by
      simp [BpfProgram.evalAt, h1, harch, bpfJmpJeqK, bpfLdW]
    rw [hstep1]
    have hstep2 : (seccompBpfNrs nrs).evalAt arch nr (nrs.length + 4) 2 arch =
        (seccompBpfNrs nrs).evalAt arch nr (nrs.length + 3) 3 nr := by
      simp [BpfProgram.evalAt, h2, bpfLdW]
    rw [hstep2]
    have hc := evalAt_checkChain hdr arch nr nrs (nrs.length + 3) (by omega)
    simpa [seccompBpfNrs, hdr, killInstr, allowInstr, harch] using hc
  · have hstep1 : (seccompBpfNrs nrs).evalAt arch nr (nrs.length + 5) 1 arch =
        (seccompBpfNrs nrs).evalAt arch nr (nrs.length + 4) (nrs.length + 3) arch := by
      unfold BpfProgram.evalAt
      rw [h1]
      have h12 : (bpfJmpJeqK == bpfLdW) = false := by decide
      have h22 : (bpfJmpJeqK == bpfJmpJeqK) = true := by decide
      have hneq : (arch == auditArchX8664) = false := beq_false_of_ne harch
      simp only [h12, h22, hneq, Bool.false_eq_true, ↓reduceIte]
      have hpc : 1 + 1 + (nrs.length + 1) = nrs.length + 3 := by omega
      rw [hpc]
      rfl
    rw [hstep1]
    have hkill : (seccompBpfNrs nrs)[nrs.length + 3]? = some killInstr := by
      have hlen : (hdr ++ checkChain nrs).length = nrs.length + 3 := by
        simp [hdr, checkChain_length]
      have heq : seccompBpfNrs nrs = (hdr ++ checkChain nrs) ++ [killInstr, allowInstr] := rfl
      rw [heq, ← hlen]
      have h := getElem?_append_right_eq (hdr ++ checkChain nrs) [killInstr, allowInstr] 0
      rw [Nat.add_zero] at h
      exact h
    simp [BpfProgram.evalAt, hkill, killInstr, bpfRetK, bpfLdW, bpfJmpJeqK, harch]

/-- **Soundness of `seccompBpf` over `P0Call`**: allows iff `arch = x86-64` and `nr` is the
syscall number of some `c ∈ allowed` (regardless of duplicates in `allowed`). -/
theorem seccompBpf_sound (allowed : List P0Call) (arch nr : Nat) :
    (seccompBpf allowed).eval arch nr =
      if arch = auditArchX8664 ∧ ∃ c ∈ allowed, (p0Spec c).nr = nr then
        some seccompRetAllow
      else
        some seccompRetKillProcess := by
  unfold seccompBpf
  rw [seccompBpfNrs_sound]
  simp only [List.mem_map, mem_dedupCalls]

/-- **End-to-end Tier2 confinement bridge**: if a `Prog Unit` satisfies
`Prog.UsesOnly (fun t => t ∈ tags)`, then every system call `op` requested by
`Prog.next p answers` is allowed by the generated x86-64 classic-BPF seccomp filter
`seccompBpf (tags.map P0Call.ofOpTag)`. -/
theorem prog_seccomp_allowed {tags : List IxCC.Sys.OpTag} {p : IxCC.Sys.Prog Unit}
    (hu : IxCC.Sys.Prog.UsesOnly (fun t => t ∈ tags) p)
    (answers : List IxCC.Sys.Answer) {op : IxCC.Sys.Op}
    (hreq : IxCC.Sys.Prog.next p answers = .request op) :
    (seccompBpf (tags.map P0Call.ofOpTag)).eval auditArchX8664 op.tag.linuxNr =
      some seccompRetAllow := by
  have hmem : op.tag ∈ tags := IxCC.Sys.Prog.next_usesOnly hu answers hreq
  rw [seccompBpf_sound]
  have hex : ∃ c ∈ tags.map P0Call.ofOpTag, (p0Spec c).nr = op.tag.linuxNr :=
    ⟨P0Call.ofOpTag op.tag, List.mem_map.2 ⟨op.tag, hmem, rfl⟩, p0Spec_nr_ofOpTag op.tag⟩
  exact ite_eq_left_iff.mpr (fun h => absurd ⟨rfl, hex⟩ h)

/-! ## 4. Generated Ledger Metadata (`x86-linux-io-p0`) -/

private def renderGpr : GPR → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx"
  | .rsp => "rsp" | .rbp => "rbp" | .rsi => "rsi" | .rdi => "rdi"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

private def renderMemEffect : MemEffect → String
  | .none => "read-only"
  | .bufArg p l => s!"WritesWithin([{renderGpr p}, {renderGpr p} + {renderGpr l}))"
  | .fixedOut p sz => s!"WritesWithin([{renderGpr p}, {renderGpr p} + {sz}))"
  | .terminates => "terminates"

private def renderRetBound : RetBound → String
  | .any => "word/-errno"
  | .leArg l => s!"0..{renderGpr l} or -errno"
  | .neverReturns => "never returns"

/-- Render one structured ledger row for the `x86-linux-io-p0` family. -/
def CallSpec.ledgerRow (spec : CallSpec) : String :=
  let regs := String.intercalate "," (spec.argRegs.map renderGpr)
  s!"| `{spec.name}` | `{spec.nr}` | `{regs}` | `{renderMemEffect spec.memEffect}` | `{renderRetBound spec.retBound}` | `{spec.manPage}` |"

/-- Complete generated markdown ledger table for `x86-linux-io-p0`. -/
def p0LedgerTable : String :=
  let hdr := "| syscall | nr | args | memory frame | return bound | man page |\n|---|---:|---|---|---|---|"
  String.intercalate "\n" (hdr :: p0Table.map CallSpec.ledgerRow)

end IxCC.X86.Exe.CallSpec
