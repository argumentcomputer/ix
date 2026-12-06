import IxCC.Sys.Op
import IxCC.Sys.Prog
import IxCC.X86.Exe.Process.Syscall
import IxCC.X86.Exe.Code

/-!
# Single-source-of-truth P0 Linux x86-64 `CallSpec` table (`IxCC.X86.Exe.CallSpec`)

Implements the Rust parity P3 `CallSpec` architecture (`E4` + Tier2 confinement bridge):
one declarative table `p0Table` over the 10 Linux x86-64 P0 + confinement system calls
(`read`, `write`, `close`, `lseek`, `prctl`, `clock_gettime`, `exit_group`, `openat`,
`seccomp`, `getrandom`) generates four synchronized artifacts:

1. **Weak frame clause (`CallSpec.Transition`, `P0Syscall`)**:
   - Uses the unified `WritesWithin` buffer-frame relation from `Process.Syscall` (D-P3g).
   - Proves frame soundness (`preserves_reg`, `preserves_rip`, `preserves_perms`,
     `preserves_outside`) and agreement with `Process.Syscall` on `write`, `prctl`, `seccomp`.
2. **Typed x86 `Shell.Program` procedure templates (`CallSpec.emitProc`)**:
   - Handles SysV C-ABI `rcx → r10` for 4+ argument syscalls and `.ud2` after `exit_group`.
   - Proved valid (`p0Table_emitProc_valid`) and encodable (`p0Table_emitProc_encodes`) for
     every row in `p0Table`.
3. **Classic-BPF seccomp filter generator (`seccompBpf`, `seccompFilter`)**:
   - Computed directly from any reached list of `P0Call`s (or `IxCC.Sys.OpTag`s).
   - Accompanied by a pure BPF evaluator (`BpfProgram.eval`) and proved **`seccompBpf_sound`**
     (allows iff `arch = AUDIT_ARCH_X86_64 ∧ nr ∈ allowed`, kills otherwise) plus the
     end-to-end **`prog_seccomp_allowed`** bridge from `IxCC.Sys.Prog.UsesOnly`.
4. **Ledger metadata (`CallSpec.ledgerRow`, `p0LedgerTable`)** for `x86-linux-io-p0`.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.CallSpec

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process

/-! ## P0 syscall schema and table -/

/-- The 10 Linux x86-64 system calls in the P0 + confinement family. -/
inductive P0Call where
  | read
  | write
  | close
  | lseek
  | prctl
  | clockGettime
  | exitGroup
  | openat
  | seccomp
  | getrandom
  deriving BEq, DecidableEq, Repr, Inhabited

def P0Call.all : List P0Call :=
  [.read, .write, .close, .lseek, .prctl, .clockGettime, .exitGroup, .openat, .seccomp, .getrandom]

/-- Map a high-level `IxCC.Sys.OpTag` to its corresponding Linux x86-64 `P0Call`. -/
def P0Call.ofOpTag : IxCC.Sys.OpTag → P0Call
  | .read => .read
  | .write => .write
  | .openat => .openat
  | .close => .close
  | .lseek => .lseek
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
  | .prctl =>
      { call := .prctl, name := "prctl", nr := 157, arity := 5
        argRegs := [.rdi, .rsi, .rdx, .r10, .r8]
        memEffect := .none, retBound := .any, manPage := "prctl(2)" }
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

/-- The complete P0 + confinement specification table. -/
def p0Table : List CallSpec :=
  P0Call.all.map p0Spec

theorem p0Spec_nr_ofOpTag (t : IxCC.Sys.OpTag) :
    (p0Spec (P0Call.ofOpTag t)).nr = t.linuxNr := by
  cases t <;> rfl

theorem p0Spec_nr_injective {c₁ c₂ : P0Call}
    (h : (p0Spec c₁).nr = (p0Spec c₂).nr) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> first | rfl | cases h

theorem p0Spec_arity_eq_argRegs (c : P0Call) :
    (p0Spec c).arity = (p0Spec c).argRegs.length := by
  cases c <;> rfl

/-! ## 1. Generated Weak Frame Relation (`CallSpec.Transition`, `P0Syscall`) -/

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

/-- Calling precondition for sub-operation-multiplexed syscalls:
- `prctl(2)` is restricted to `PR_SET_NO_NEW_PRIVS` (option 38), excluding memory-writing
  sub-ops such as `PR_GET_NAME`;
- `seccomp(2)` is restricted to `SECCOMP_SET_MODE_FILTER` with `flags = 0`, matching
  `Process.Syscall.seccomp` and excluding memory-writing sub-ops such as `SECCOMP_GET_NOTIF_SIZES`. -/
def CallSpec.Precond (spec : CallSpec) (s : ByteEval.State) : Prop :=
  match spec.call with
  | .prctl => s.core.readReg .rdi = prSetNoNewPrivs
  | .seccomp => s.core.readReg .rdi = seccompSetModeFilter ∧ s.core.readReg .rsi = 0
  | _ => True

/-- System-call trace event generated by `P0Syscall`. -/
inductive P0Event where
  | call (c : P0Call) (args : List Word) (result : Option Word)
  | other (nr : Word)
  deriving DecidableEq, Repr

/-- Weak-frame operational step generated from a single `CallSpec` row. -/
def CallSpec.Transition (spec : CallSpec) (s : ByteEval.State)
    (ev : P0Event) (after : Option ByteEval.State) : Prop :=
  s.core.readReg .rax = UInt64.ofNat spec.nr ∧
  spec.Precond s ∧
  match spec.memEffect with
  | .terminates =>
      ev = .call spec.call (spec.argRegs.map s.core.readReg) none ∧
      after = none
  | _ =>
      ∃ mem result rcx r11 flags,
        spec.MemOk s mem ∧
        spec.RetOk s result ∧
        ev = .call spec.call (spec.argRegs.map s.core.readReg) (some result) ∧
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
`rdi ≠ PR_SET_NO_NEW_PRIVS`) are explicitly excluded from `P0Documented` and therefore
cannot claim the zero-write frame of `p0Spec .prctl`. -/
theorem prctl_other_not_documented {s : ByteEval.State}
    (hax : s.core.readReg .rax = 157) (hopt : s.core.readReg .rdi ≠ prSetNoNewPrivs) :
    ¬ P0Documented s := by
  rintro ⟨c, hnr, hpre⟩
  rw [hax] at hnr
  cases c with
  | prctl => exact hopt hpre
  | read | write | close | lseek | clockGettime | exitGroup | openat | seccomp | getrandom =>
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
satisfies `(p0Spec .write).Transition` (and hence `P0Syscall`). -/
theorem write_of_syscall {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
    (hax : s.core.readReg .rax = 1)
    (hcount : result.toNat < 2 ^ 63 → result.toNat ≤ (s.core.readReg .rdx).toNat) :
    P0Syscall s
      (.call .write [s.core.readReg .rdi, s.core.readReg .rsi, s.core.readReg .rdx] (some result))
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
         s.core.readReg .r10, s.core.readReg .r8] (some result))
      (some (returned s result rcx r11 flags)) := by
  refine .spec .prctl ⟨hax, hopt, s.core.memory, result, rcx, r11, flags, rfl, trivial, rfl, ?_⟩
  rfl

/-- Agreement with `Process.Syscall`: every `seccomp(SECCOMP_SET_MODE_FILTER, 0, …)`
transition satisfies `P0Syscall`. -/
theorem seccomp_of_syscall {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
    (hax : s.core.readReg .rax = 317)
    (hop : s.core.readReg .rdi = seccompSetModeFilter) (hflags : s.core.readReg .rsi = 0) :
    P0Syscall s
      (.call .seccomp [s.core.readReg .rdi, s.core.readReg .rsi, s.core.readReg .rdx] (some result))
      (some (returned s result rcx r11 flags)) := by
  refine .spec .seccomp ⟨hax, ⟨hop, hflags⟩, s.core.memory, result, rcx, r11, flags, rfl, trivial, rfl, ?_⟩
  rfl

/-- Agreement with unified weak-frame `IoSyscall.read`: every `IoSyscall.read` transition
satisfies `P0Syscall`. -/
theorem read_of_ioSyscall {s : ByteEval.State} {mem : Memory} {result rcx r11 : Word}
    {flags : ByteEval.Flags}
    (hax : s.core.readReg .rax = 0)
    (hframe : WritesWithin s.core.memory mem (s.core.readReg .rsi) (s.core.readReg .rdx).toNat)
    (hcount : result.toNat < 2 ^ 63 → result.toNat ≤ (s.core.readReg .rdx).toNat) :
    P0Syscall s
      (.call .read [s.core.readReg .rdi, s.core.readReg .rsi, s.core.readReg .rdx] (some result))
      (some (returnedWithMem s mem result rcx r11 flags)) :=
  .spec .read ⟨hax, trivial, mem, result, rcx, r11, flags, hframe, hcount, rfl, rfl⟩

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

/-! ## 3. Generated Classic-BPF Seccomp Filter + Proved Soundness -/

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

/-- A classic-BPF program. -/
abbrev BpfProgram := List BpfInstr

/-- Encode a classic-BPF program to bytes (`8 * prog.length` bytes). -/
def BpfProgram.encode (prog : BpfProgram) : List UInt8 :=
  prog.flatMap BpfInstr.encode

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

/-- Generate the classic-BPF seccomp filter allowing exactly the reached `P0Call`s on x86-64. -/
def seccompBpf (allowed : List P0Call) : BpfProgram :=
  seccompBpfNrs (allowed.map fun c => (p0Spec c).nr)

/-- Encoded bytes of the generated seccomp filter (`8 * (allowed.length + 5)` bytes). -/
def seccompFilter (allowed : List P0Call) : List UInt8 :=
  (seccompBpf allowed).encode

theorem seccompBpfNrs_length (nrs : List Nat) :
    (seccompBpfNrs nrs).length = nrs.length + 5 := by
  simp [seccompBpfNrs, checkChain_length]

theorem seccompFilter_length (allowed : List P0Call) :
    (seccompFilter allowed).length = 8 * (allowed.length + 5) := by
  simp [seccompFilter, seccompBpf, BpfProgram.encode_length, seccompBpfNrs_length]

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
syscall number of some `c ∈ allowed`. -/
theorem seccompBpf_sound (allowed : List P0Call) (arch nr : Nat) :
    (seccompBpf allowed).eval arch nr =
      if arch = auditArchX8664 ∧ ∃ c ∈ allowed, (p0Spec c).nr = nr then
        some seccompRetAllow
      else
        some seccompRetKillProcess := by
  unfold seccompBpf
  rw [seccompBpfNrs_sound]
  simp only [List.mem_map]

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
