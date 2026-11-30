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
- **the four calls every shell makes**, each with only what its manual page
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
- **`read(fd, buf, count)`** (`read(2)`; number 0), which the standard-input
  shell (`X86/Exe/Bytes.lean`) makes and the other shells do not: the bytes
  the platform delivered, recorded, and a result. A result that is
  non-negative as a signed word is the number of bytes delivered, at most
  `count`, and they are at `buf`; a negative one (`-errno`) delivers none.
  What the call leaves in the rest of the buffer, `[buf + result, buf +
  count)`, or in all of it after an error, is not constrained (`read(2)`
  says nothing of it, and a failed call may have copied part of the data
  first); every other byte, the memory's permissions and every register but
  `rax`, `rcx` and `r11` are as they were. The rule does not consult the
  permissions: Linux fails a call whose buffer the process cannot write with
  `EFAULT`, which the rule allows (any bytes in the buffer, an error result);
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
  `read`, `write`, `exit`, `prctl` or `seccomp` do or return* (a filter
  survives `execve`). A filter answering `exit` with an error
  (`SECCOMP_RET_ERRNO`, or `SECCOMP_RET_TRACE` with no tracer) makes it
  return, as above; a user-notification supervisor can answer `write` or
  `read` with more than its count, and the shell would then step past its
  buffer. A filter that kills the process does no harm (the trace ends
  there).
- *No other process writes this process's memory* (`process_vm_writev`,
  `/proc/PID/mem`) *or the file it is mapped from.* Each call here but `read`
  leaves the memory as it was, `read` writes only its buffer, and
  `Process.Step` fetches from the file; a writer outside would change the
  bytes the shell writes or runs.
- *The process has one thread.* `execve` leaves one and the shell creates none
  (its only system calls are the ones above until a call the model shows
  stuck). With another thread, system call 60 would end only the calling
  thread, and the other could change the memory between instructions.

**Not assumed**: that the confinement works (the theorem never relies on the
filter the shell installs), that a write succeeds or writes all its bytes,
that a read delivers anything, that the flags survive a call, or anything of
a call the shell does not make. A signal that ends the process (the filter's
kill, `SIGPIPE`) ends its trace, which the traces of
`IxCC/X86/Exe/Process.lean` already allow: every prefix of a trace is a trace.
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

end IxCC.X86.Exe.Process
