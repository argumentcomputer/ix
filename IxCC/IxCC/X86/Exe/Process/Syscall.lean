import IxCC.X86.ByteEval

/-!
# The platform's system calls (a specification)

One of the three hypotheses of the shell theorem (with `Process.Loaded` and
`Process.Step`): what a Linux x86-64 system call does to the process, as a
relation from the state at a `syscall` instruction to the event it records and
the state after it. It transcribes:

- **the calling convention** (`syscall(2)`, "Architecture calling
  conventions", x86-64): the number in `rax`, the arguments in `rdi`, `rsi`,
  `rdx`, `r10`, `r8`, `r9`, the result in `rax`; the instruction itself
  writes `rcx` and `r11` (Intel SDM Vol. 2B, `SYSCALL`), and the kernel
  returns with every other register and the memory as they were, past the
  two-byte instruction;
- **the four calls the shell makes**, each with only what its manual page
  documents for the arguments the shell passes:
  - `prctl(PR_SET_NO_NEW_PRIVS, 1, …)` (`prctl(2)`; number 157, option 38)
    and `seccomp(SECCOMP_SET_MODE_FILTER, 0, prog)` (`seccomp(2)`; number 317,
    operation 1): any result, and nothing else changed (neither writes the
    caller's memory);
  - `write(fd, buf, count)` (`write(2)`; number 1): the `count` bytes at
    `buf` recorded, and a result that is a byte count no larger than `count`
    when it is non-negative as a signed word (a negative one is `-errno`);
  - `exit(status)` (number 60, the system call `_exit(2)` describes): the
    process ends. The call ends the calling thread (the C library's `_exit`
    calls `exit_group` instead); it ends the process because the process has
    one thread (below);
- **anything else**: any other number, or `prctl` and `seccomp` with other
  arguments, may do anything, including end the process (`other`).

**The environment.** This is the kernel's own behaviour for a process nothing
outside it interferes with, which the specification assumes in four ways
(`Process.Step` relies on the same four):
- *No tracer is attached.* A `ptrace` tracer (a debugger, `strace`) can change
  a call's result, registers and memory: `strace -e inject=exit:error=EPERM`
  makes `exit` return, and the shell's exit block, which jumps back to itself,
  then repeats the call, a trace no theorem allows (`exit` is last).
- *No seccomp filter or supervisor installed by an ancestor changes what
  `write`, `exit`, `prctl` or `seccomp` do or return* (a filter survives
  `execve`). A filter answering `exit` with an error (`SECCOMP_RET_ERRNO`, or
  `SECCOMP_RET_TRACE` with no tracer) makes it return, as above; a
  user-notification supervisor can answer `write` with more than its count,
  and the report loop then steps past its message and writes bytes the
  specification does not allow. A filter that kills the process does no harm
  (the trace ends there).
- *No other process writes this process's memory* (`process_vm_writev`,
  `/proc/PID/mem`) *or the file it is mapped from.* Each call here leaves the
  memory as it was, and `Process.Step` fetches from the file; a writer outside
  would change the bytes the shell writes or runs.
- *The process has one thread.* `execve` leaves one and the shell creates none
  (its only system calls are the four above until a call the model shows
  stuck). With another thread, system call 60 would end only the calling
  thread, and the other could change the memory between instructions.

**Not assumed**: that the confinement works (the theorem never relies on the
filter the shell installs), that a write succeeds or writes all its bytes,
that the flags survive a call, or anything of a call the shell does not make.
A signal that ends the process (the filter's kill, `SIGPIPE`) ends its trace,
which the traces of `IxCC/X86/Exe/Process.lean` already allow: every prefix
of a trace is a trace.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Process

/-- `PR_SET_NO_NEW_PRIVS` (`prctl(2)`; `<linux/prctl.h>`). -/
def prSetNoNewPrivs : Word := 38

/-- `SECCOMP_SET_MODE_FILTER` (`seccomp(2)`; `<linux/seccomp.h>`). -/
def seccompSetModeFilter : Word := 1

/-- A system call the process makes, with its arguments and the platform's
answer. -/
inductive Sys where
  /-- `prctl(option, arg2, …)` (`prctl(2)`) and its result. -/
  | prctl (option arg2 result : Word)
  /-- `seccomp(operation, flags, args)` (`seccomp(2)`) and its result. -/
  | seccomp (operation flags args result : Word)
  /-- `write(fd, buf, count)` (`write(2)`): the `count` bytes at `buf`, and
  the result (how many of them it wrote, or `-errno`). -/
  | write (fd : Word) (bytes : List UInt8) (result : Word)
  /-- `exit(status)` (number 60, `_exit(2)`): the calling thread ends, so the
  process, which has one thread, ends with `status & 0xff`. -/
  | exit (status : Word)
  /-- `read(fd, buf, count)` (`read(2)`): the bytes the platform delivered,
  and the result (how many it delivered, or `-errno`). -/
  | read (fd : Word) (bytes : List UInt8) (result : Word)
  /-- Any other system call, by its number (the theorem shows none occurs). -/
  | other (number : Word)
  deriving DecidableEq, Repr

/-- The bytes `[a, a + n)` of a memory. -/
def slice (m : Memory) (a : Word) (n : Nat) : List UInt8 := (List.range n).map fun i => m.bytes (a + UInt64.ofNat i)

/-- After a system call that returns (Intel SDM, `SYSCALL`; `syscall(2)`):
`rax` the result, `rcx` and `r11` whatever the instruction and the kernel
leave there, the flags anything, every other register and the memory
unchanged, `rip` past the two-byte instruction. -/
def returned (s : ByteEval.State) (result rcx r11 : Word) (flags : ByteEval.Flags) : ByteEval.State :=
  { core := ((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11
    rip := s.rip + 2
    flags }

/-- A memory after a `read` into the `count` bytes at `buf`: the delivered
bytes `data` from `buf` on, the platform's `fill` at the buffer's other
addresses, every byte outside the buffer and the permissions as they were. -/
def readInto (m : Memory) (buf count : Word) (data : List UInt8) (fill : Word → UInt8) : Memory :=
  { m with
    bytes := fun a =>
      if (a - buf).toNat < count.toNat then (data[(a - buf).toNat]?).getD (fill a) else m.bytes a }

/-- After a `read(fd, rsi, rdx)` that returns: as `returned`, with the
memory `readInto` leaves. -/
def returnedRead (s : ByteEval.State) (result rcx r11 : Word) (flags : ByteEval.Flags)
    (data : List UInt8) (fill : Word → UInt8) : ByteEval.State :=
  { core := { (((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11) with
      memory := readInto s.core.memory (s.core.readReg .rsi) (s.core.readReg .rdx) data fill }
    rip := s.rip + 2
    flags }

/-- The calls the argument shells make (the four, with the arguments the
shell passes to `prctl` and `seccomp`). With `read` (number 0) they are the
calls this specification describes; every other is `Syscall.other`. -/
def Documented (s : ByteEval.State) : Prop :=
  (s.core.readReg .rax = 157 ∧ s.core.readReg .rdi = prSetNoNewPrivs) ∨
  (s.core.readReg .rax = 317 ∧ s.core.readReg .rdi = seccompSetModeFilter ∧ s.core.readReg .rsi = 0) ∨
  s.core.readReg .rax = 1 ∨ s.core.readReg .rax = 60

/-- A documented call of the argument shells is not a `read`. -/
theorem Documented.rax_ne_zero {s : ByteEval.State} (h : Documented s) : s.core.readReg .rax ≠ 0 := by
  rcases h with ⟨h, -⟩ | ⟨h, -, -⟩ | h | h <;> rw [h] <;> decide

/-- **The platform's system calls** (Linux x86-64; see the module note): from
the state at a `syscall`, the event and the state after it (`none`: the
process ended). The results are unconstrained but for `write`'s and
`read`'s, whose non-negative value is at most their count. -/
inductive Syscall : ByteEval.State → Sys → Option ByteEval.State → Prop
  /-- `prctl(PR_SET_NO_NEW_PRIVS, arg2, …)`: any result. -/
  | prctl {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = 157) (hopt : s.core.readReg .rdi = prSetNoNewPrivs) :
      Syscall s (.prctl (s.core.readReg .rdi) (s.core.readReg .rsi) result) (some (returned s result rcx r11 flags))
  /-- `seccomp(SECCOMP_SET_MODE_FILTER, 0, args)`: any result. -/
  | seccomp {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = 317) (hop : s.core.readReg .rdi = seccompSetModeFilter)
      (hflags : s.core.readReg .rsi = 0) :
      Syscall s (.seccomp (s.core.readReg .rdi) (s.core.readReg .rsi) (s.core.readReg .rdx) result)
        (some (returned s result rcx r11 flags))
  /-- `write(fd, buf, count)`: the bytes at `buf` recorded; a non-negative
  result is at most `count`. -/
  | write {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = 1)
      (hcount : result.toNat < 2 ^ 63 → result.toNat ≤ (s.core.readReg .rdx).toNat) :
      Syscall s (.write (s.core.readReg .rdi) (slice s.core.memory (s.core.readReg .rsi) (s.core.readReg .rdx).toNat)
        result) (some (returned s result rcx r11 flags))
  /-- `exit(status)`: the process ends. -/
  | exit {s : ByteEval.State} (h : s.core.readReg .rax = 60) : Syscall s (.exit (s.core.readReg .rdi)) none
  /-- `read(fd, buf, count)`: a non-negative result is the number of bytes
  delivered, at most `count`, and they are at `buf`; an error delivers none;
  the rest of the buffer is the platform's (`fill`). -/
  | read {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags} {data : List UInt8}
      {fill : Word → UInt8}
      (h : s.core.readReg .rax = 0)
      (hcount : result.toNat < 2 ^ 63 →
        data.length = result.toNat ∧ result.toNat ≤ (s.core.readReg .rdx).toNat)
      (herr : 2 ^ 63 ≤ result.toNat → data = []) :
      Syscall s (.read (s.core.readReg .rdi) data result) (some (returnedRead s result rcx r11 flags data fill))
  /-- Any other call: anything. -/
  | other {s : ByteEval.State} {after : Option ByteEval.State} (h : ¬ Documented s)
      (hread : s.core.readReg .rax ≠ 0) :
      Syscall s (.other (s.core.readReg .rax)) after

/-! ## Streaming `ByteArray` I/O system calls (`read` + `write` + confinement)

Extends the four-syscall specification above with Linux `read(fd, buf, count)` (syscall 0)
while leaving `Sys`, `Documented`, and `Syscall` untouched so existing `--machine` and
plain `--exe` shell proofs require zero churn. -/

/-- Write `bs` into memory starting at `a`, leaving all addresses outside `[a, a + bs.length)`
and all permission predicates unchanged. -/
def writeBytes (m : Memory) (a : Word) : List UInt8 → Memory
  | [] => m
  | b :: rest => writeBytes { m with bytes := fun x => if x = a then b else m.bytes x } (a + 1) rest

theorem writeBytes_nil (m : Memory) (a : Word) : writeBytes m a [] = m := rfl

theorem writeBytes_perms (m : Memory) (a : Word) (bs : List UInt8) :
    (writeBytes m a bs).readable = m.readable ∧ (writeBytes m a bs).writable = m.writable := by
  induction bs generalizing m a with
  | nil => exact ⟨rfl, rfl⟩
  | cons b rest ih =>
    exact ih _ _

private theorem add_ofNat_succ (a : Word) (k : Nat) :
    a + UInt64.ofNat (k + 1) = (a + 1) + UInt64.ofNat k := by
  rw [Nat.add_comm k 1, UInt64.ofNat_add, ← UInt64.add_assoc]
  rfl

theorem writeBytes_out (m : Memory) (a : Word) (bs : List UInt8) (x : Word)
    (hout : ∀ i < bs.length, x ≠ a + UInt64.ofNat i) :
    (writeBytes m a bs).bytes x = m.bytes x := by
  induction bs generalizing m a with
  | nil => rfl
  | cons b rest ih =>
    have h0 : x ≠ a := by
      simpa using hout 0 (Nat.zero_lt_succ _)
    have hrest : ∀ i < rest.length, x ≠ (a + 1) + UInt64.ofNat i := by
      intro i hi
      have hne := hout (i + 1) (Nat.succ_lt_succ hi)
      rw [add_ofNat_succ] at hne
      exact hne
    rw [writeBytes, ih _ _ hrest]
    simp [h0]

theorem writeBytes_in (m : Memory) (a : Word) (bs : List UInt8)
    (hfit : a.toNat + bs.length < 2 ^ 64) {i : Nat} (hi : i < bs.length) :
    (writeBytes m a bs).bytes (a + UInt64.ofNat i) = bs[i]'hi := by
  induction bs generalizing m a i with
  | nil => cases hi
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [writeBytes, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, List.getElem_cons_zero]
      rw [writeBytes_out]
      · simp
      · intro j hj heq
        have h1 : a.toNat = ((a + 1) + UInt64.ofNat j).toNat := congrArg UInt64.toNat heq
        have h2 : ((a + 1) + UInt64.ofNat j).toNat = a.toNat + 1 + j := by
          have ha1 : (a + 1).toNat = a.toNat + 1 := by
            rw [UInt64.toNat_add]
            change (a.toNat + 1) % 2 ^ 64 = a.toNat + 1
            exact Nat.mod_eq_of_lt (by simp only [List.length_cons] at hfit; omega)
          rw [UInt64.toNat_add, ha1,
            UInt64.toNat_ofNat_of_lt' (by simp only [List.length_cons] at hfit; show j < 18446744073709551616; omega)]
          exact Nat.mod_eq_of_lt (by simp only [List.length_cons] at hfit; omega)
        omega
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have haddr : a + UInt64.ofNat (k + 1) = (a + 1) + UInt64.ofNat k := add_ofNat_succ a k
      have ha1 : (a + 1).toNat = a.toNat + 1 := by
        rw [UInt64.toNat_add]
        change (a.toNat + 1) % 2 ^ 64 = a.toNat + 1
        exact Nat.mod_eq_of_lt (by simp only [List.length_cons] at hfit; omega)
      have hfit' : (a + 1).toNat + rest.length < 2 ^ 64 := by
        rw [ha1]; simp only [List.length_cons] at hfit; omega
      rw [writeBytes, haddr, ih _ (a + 1) hfit' hk]
      rfl

theorem slice_writeBytes (m : Memory) (a : Word) (bs : List UInt8)
    (hfit : a.toNat + bs.length < 2 ^ 64) :
    slice (writeBytes m a bs) a bs.length = bs := by
  apply List.ext_getElem
  · simp [slice]
  · intro i h1 h2
    simp only [slice, List.getElem_map, List.getElem_range]
    exact writeBytes_in m a bs hfit h2

/-- **Weak buffer-frame predicate (D-P3g / E1)**: `m'` agrees with `m` on all memory
permissions and on every byte outside `[buf, buf + count)`. Bytes inside `[buf, buf + count)`
beyond a returned byte count (or on `-errno`) are unconstrained, matching Linux `read(2)`,
`getrandom(2)`, and `clock_gettime(2)`. -/
def WritesWithin (m m' : Memory) (buf : Word) (count : Nat) : Prop :=
  m'.readable = m.readable ∧
  m'.writable = m.writable ∧
  ∀ x : Word, (∀ i < count, x ≠ buf + UInt64.ofNat i) → m'.bytes x = m.bytes x

theorem WritesWithin.refl (m : Memory) (buf : Word) (count : Nat) :
    WritesWithin m m buf count :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem WritesWithin.mono {m m' : Memory} {buf : Word} {c₁ c₂ : Nat}
    (hle : c₁ ≤ c₂) (h : WritesWithin m m' buf c₁) : WritesWithin m m' buf c₂ :=
  ⟨h.1, h.2.1, fun x hout => h.2.2 x (fun i hi => hout i (Nat.lt_of_lt_of_le hi hle))⟩

theorem WritesWithin.trans {m₁ m₂ m₃ : Memory} {buf : Word} {count : Nat}
    (h₁ : WritesWithin m₁ m₂ buf count) (h₂ : WritesWithin m₂ m₃ buf count) :
    WritesWithin m₁ m₃ buf count :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, fun x hout => (h₂.2.2 x hout).trans (h₁.2.2 x hout)⟩

theorem WritesWithin.of_writeBytes (m : Memory) (buf : Word) (bs : List UInt8) {count : Nat}
    (hle : bs.length ≤ count) : WritesWithin m (writeBytes m buf bs) buf count := by
  have hp := writeBytes_perms m buf bs
  refine ⟨hp.1, hp.2, fun x hout => ?_⟩
  exact writeBytes_out m buf bs x (fun i hi => hout i (Nat.lt_of_lt_of_le hi hle))

theorem WritesWithin.slice_preserved {m m' : Memory} {buf a : Word} {count len : Nat}
    (h : WritesWithin m m' buf count)
    (hdisj : ∀ j < len, ∀ i < count, a + UInt64.ofNat j ≠ buf + UInt64.ofNat i) :
    slice m' a len = slice m a len := by
  apply List.ext_getElem
  · simp [slice]
  · intro j hj _
    simp only [slice, List.getElem_map, List.getElem_range]
    have hj' : j < len := by simpa [slice] using hj
    exact h.2.2 _ (hdisj j hj')

/-- Post-state of a system call that returns after updating memory (e.g. `read(2)`). -/
def returnedWithMem (s : ByteEval.State) (mem : Memory) (result rcx r11 : Word)
    (flags : ByteEval.Flags) : ByteEval.State :=
  { core := { ((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11 with memory := mem }
    rip := s.rip + 2
    flags }

/-- System call events for streaming `ByteArray` I/O executables: the four calls of `Sys`
plus Linux `read(fd, buf, count)` (syscall 0). -/
inductive IoSys where
  | prctl (option arg2 result : Word)
  | seccomp (operation flags args result : Word)
  | read (fd count : Word) (bytes : List UInt8) (result : Word)
  | write (fd : Word) (bytes : List UInt8) (result : Word)
  | exit (status : Word)
  | other (number : Word)
  deriving DecidableEq, Repr

/-- Embed a four-syscall `Sys` event into `IoSys`. -/
def IoSys.ofSys : Sys → IoSys
  | .prctl o a r => .prctl o a r
  | .seccomp op fl a r => .seccomp op fl a r
  | .write fd bs r => .write fd bs r
  | .exit st => .exit st
  | .read fd bs r => .read fd (UInt64.ofNat bs.length) bs r
  | .other n => .other n

/-- Calls documented by `IoSyscall`: `read` (`rax = 0`) plus `Documented`. -/
def IoDocumented (s : ByteEval.State) : Prop :=
  s.core.readReg .rax = 0 ∨ Documented s

/-- **Linux x86-64 streaming I/O system call relation** (unified weak buffer frame, D-P3g):
extends `Syscall` with `read(fd, buf, count)` (`rax = 0`, `read(2)`). Memory permissions and
every byte outside `[buf, buf + count)` are preserved (`WritesWithin`). On a non-negative
result (`< 2^63`), `result ≤ count` and `bytes = slice mem buf result.toNat` (leaving
`[buf + result, buf + count)` unconstrained). On `-errno` (`≥ 2^63`), `bytes = []` and
bytes within `[buf, buf + count)` are unconstrained. -/
inductive IoSyscall : ByteEval.State → IoSys → Option ByteEval.State → Prop
  | prctl {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = 157) (hopt : s.core.readReg .rdi = prSetNoNewPrivs) :
      IoSyscall s (.prctl (s.core.readReg .rdi) (s.core.readReg .rsi) result)
        (some (returned s result rcx r11 flags))
  | seccomp {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = 317) (hop : s.core.readReg .rdi = seccompSetModeFilter)
      (hflags : s.core.readReg .rsi = 0) :
      IoSyscall s (.seccomp (s.core.readReg .rdi) (s.core.readReg .rsi) (s.core.readReg .rdx) result)
        (some (returned s result rcx r11 flags))
  | read {s : ByteEval.State} {mem : Memory} {bytes : List UInt8} {result rcx r11 : Word}
      {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = 0)
      (hframe : WritesWithin s.core.memory mem (s.core.readReg .rsi) (s.core.readReg .rdx).toNat)
      (hcount : result.toNat < 2 ^ 63 →
        result.toNat ≤ (s.core.readReg .rdx).toNat ∧
        bytes = slice mem (s.core.readReg .rsi) result.toNat)
      (herr : 2 ^ 63 ≤ result.toNat → bytes = []) :
      IoSyscall s (.read (s.core.readReg .rdi) (s.core.readReg .rdx) bytes result)
        (some (returnedWithMem s mem result rcx r11 flags))
  | write {s : ByteEval.State} {result rcx r11 : Word} {flags : ByteEval.Flags}
      (h : s.core.readReg .rax = 1)
      (hcount : result.toNat < 2 ^ 63 → result.toNat ≤ (s.core.readReg .rdx).toNat) :
      IoSyscall s (.write (s.core.readReg .rdi)
        (slice s.core.memory (s.core.readReg .rsi) (s.core.readReg .rdx).toNat) result)
        (some (returned s result rcx r11 flags))
  | exit {s : ByteEval.State} (h : s.core.readReg .rax = 60) :
      IoSyscall s (.exit (s.core.readReg .rdi)) none
  | other {s : ByteEval.State} {after : Option ByteEval.State} (h : ¬ IoDocumented s) :
      IoSyscall s (.other (s.core.readReg .rax)) after

/-- Any concrete `writeBytes`-based `read` transition satisfies the unified weak-frame
`IoSyscall.read` relation whenever the buffer does not wrap `2^64`. -/
theorem IoSyscall.read_of_writeBytes {s : ByteEval.State} {bytes : List UInt8}
    {result rcx r11 : Word} {flags : ByteEval.Flags}
    (h : s.core.readReg .rax = 0)
    (hfit : (s.core.readReg .rsi).toNat + bytes.length < 2 ^ 64)
    (hcount : result.toNat < 2 ^ 63 → result.toNat ≤ (s.core.readReg .rdx).toNat ∧ bytes.length = result.toNat)
    (herr : 2 ^ 63 ≤ result.toNat → bytes = []) :
    IoSyscall s (.read (s.core.readReg .rdi) (s.core.readReg .rdx) bytes result)
      (some (returnedWithMem s (writeBytes s.core.memory (s.core.readReg .rsi) bytes) result rcx r11 flags)) := by
  have hle : bytes.length ≤ (s.core.readReg .rdx).toNat := by
    by_cases hlt : result.toNat < 2 ^ 63
    · have ⟨hr, hl⟩ := hcount hlt
      omega
    · have he := herr (Nat.le_of_not_lt hlt)
      simp [he]
  refine .read h (WritesWithin.of_writeBytes s.core.memory (s.core.readReg .rsi) bytes hle) ?_ herr
  intro hlt
  have ⟨hr, hl⟩ := hcount hlt
  refine ⟨hr, ?_⟩
  rw [← hl, slice_writeBytes _ _ _ hfit]

/-- Every documented four-syscall transition lifts to `IoSyscall`. -/
theorem IoSyscall.ofSyscall {s : ByteEval.State} {ev : Sys} {after : Option ByteEval.State}
    (hdoc : Documented s) (h : Syscall s ev after) : IoSyscall s (IoSys.ofSys ev) after := by
  cases h with
  | prctl ha ho => exact .prctl ha ho
  | seccomp ha ho hf => exact .seccomp ha ho hf
  | write ha hc => exact .write ha hc
  | exit ha => exact .exit ha
  | read ha _ _ => exact absurd ha hdoc.rax_ne_zero
  | other hnd _ => exact absurd hdoc hnd

end IxCC.X86.Exe.Process
