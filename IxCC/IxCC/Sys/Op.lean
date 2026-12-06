/-!
# First-order Linux P0 system-call signature (`IxCC.Sys.Op`)

Kernel-pure vocabulary for the `IxCC.Sys.Prog` interaction monad (Rust parity P3, E0).
Every type and lemma in this module uses only Lean's `Init` prelude with zero `IO`,
zero `partial`, and zero axioms, so `Prog.next` has an exact, interpretation-free meaning
in every model of the kernel.
-/

set_option autoImplicit false

namespace IxCC.Sys

/-! ## Errno and POSIX descriptors -/

/-- A Linux x86-64 error number (positive `errno` value, e.g. `ENOENT = 2`). -/
structure Errno where
  code : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Errno

def eperm : Errno := ⟨1⟩
def enoent : Errno := ⟨2⟩
def eintr : Errno := ⟨4⟩
def eio : Errno := ⟨5⟩
def ebadf : Errno := ⟨9⟩
def eagain : Errno := ⟨11⟩
def enomem : Errno := ⟨12⟩
def eacces : Errno := ⟨13⟩
def efault : Errno := ⟨14⟩
def eexist : Errno := ⟨17⟩
def enotdir : Errno := ⟨20⟩
def eisdir : Errno := ⟨21⟩
def einval : Errno := ⟨22⟩
def emfile : Errno := ⟨24⟩
def enospc : Errno := ⟨28⟩
def espipe : Errno := ⟨29⟩
def epipe : Errno := ⟨32⟩
def erange : Errno := ⟨34⟩
def enosys : Errno := ⟨38⟩

/-- Decode a Linux x86-64 raw syscall return word into `some errno` when it lies in
`[-4095, -1]` (signed negative error range `[2^64 - 4095, 2^64 - 1]`), else `none`. -/
def ofSyscallRet (r : UInt64) : Option Errno :=
  if 2 ^ 64 - 4095 ≤ r.toNat then some ⟨2 ^ 64 - r.toNat⟩ else none

end Errno

/-- A file descriptor. -/
structure Fd where
  raw : UInt32
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Fd

def stdin : Fd := ⟨0⟩
def stdout : Fd := ⟨1⟩
def stderr : Fd := ⟨2⟩

end Fd

/- Linux x86-64 `openat(2)` constants. -/
namespace OpenFlags

def atFdcwd : Int := -100
def rdonly : UInt32 := 0x0
def wronly : UInt32 := 0x1
def rdwr : UInt32 := 0x2
def creat : UInt32 := 0x40
def excl : UInt32 := 0x80
def trunc : UInt32 := 0x200
def append : UInt32 := 0x400
def cloexec : UInt32 := 0x80000

end OpenFlags

/-- Linux `lseek(2)` origin (`SEEK_SET`, `SEEK_CUR`, `SEEK_END`). -/
inductive Whence where
  | seekSet
  | seekCur
  | seekEnd
  deriving BEq, DecidableEq, Repr, Inhabited

def Whence.toNat : Whence → Nat
  | .seekSet => 0
  | .seekCur => 1
  | .seekEnd => 2

/-- Linux `clock_gettime(2)` clock identifier. -/
inductive ClockId where
  | realtime
  | monotonic
  deriving BEq, DecidableEq, Repr, Inhabited

def ClockId.toNat : ClockId → Nat
  | .realtime => 0
  | .monotonic => 1

/-- Linux `struct timespec` (`tv_sec`, `tv_nsec`). -/
structure Timespec where
  sec : UInt64
  nsec : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## P0 operation tags and signature -/

/-- Static tag of each P0 system-call operation, used for reached-operation confinement
(`UsesOnly`) and seccomp BPF filter generation. -/
inductive OpTag where
  | read
  | write
  | openat
  | close
  | lseek
  | clockGettime
  | getrandom
  | exitGroup
  deriving BEq, DecidableEq, Repr, Inhabited

def OpTag.all : List OpTag :=
  [.read, .write, .openat, .close, .lseek, .clockGettime, .getrandom, .exitGroup]

/-- Linux x86-64 system-call number for each P0 operation tag. -/
def OpTag.linuxNr : OpTag → Nat
  | .read => 0
  | .write => 1
  | .close => 3
  | .lseek => 8
  | .clockGettime => 228
  | .exitGroup => 231
  | .openat => 257
  | .getrandom => 318

/-- First-order P0 system-call requests. -/
inductive Op where
  | read (fd : Fd) (maxBytes : Nat)
  | write (fd : Fd) (bytes : ByteArray)
  | openat (dirfd : Int) (path : ByteArray) (flags : UInt32) (mode : UInt32)
  | close (fd : Fd)
  | lseek (fd : Fd) (offset : Int) (whence : Whence)
  | clockGettime (clk : ClockId)
  | getrandom (len : Nat) (flags : UInt32)
  | exitGroup (status : UInt8)
  deriving Inhabited

/-- Static tag of a system-call request. -/
def Op.tag : Op → OpTag
  | .read _ _ => .read
  | .write _ _ => .write
  | .openat _ _ _ _ => .openat
  | .close _ => .close
  | .lseek _ _ _ => .lseek
  | .clockGettime _ => .clockGettime
  | .getrandom _ _ => .getrandom
  | .exitGroup _ => .exitGroup

/-- Structural equality on `Op` (comparing `ByteArray` payloads by byte list). -/
def Op.beq : Op → Op → Bool
  | .read fd₁ n₁, .read fd₂ n₂ => fd₁ == fd₂ && n₁ == n₂
  | .write fd₁ b₁, .write fd₂ b₂ => fd₁ == fd₂ && b₁.data == b₂.data
  | .openat d₁ p₁ f₁ m₁, .openat d₂ p₂ f₂ m₂ =>
      d₁ == d₂ && p₁.data == p₂.data && f₁ == f₂ && m₁ == m₂
  | .close fd₁, .close fd₂ => fd₁ == fd₂
  | .lseek fd₁ o₁ w₁, .lseek fd₂ o₂ w₂ => fd₁ == fd₂ && o₁ == o₂ && w₁ == w₂
  | .clockGettime c₁, .clockGettime c₂ => c₁ == c₂
  | .getrandom n₁ f₁, .getrandom n₂ f₂ => n₁ == n₂ && f₁ == f₂
  | .exitGroup s₁, .exitGroup s₂ => s₁ == s₂
  | _, _ => false

instance : BEq Op where
  beq := Op.beq

/-- Typed result of each P0 system-call operation. Every returning operation yields
`Except Errno …`; `exitGroup` never returns (`Empty`). -/
def Res : Op → Type
  | .read _ _ => Except Errno ByteArray
  | .write _ _ => Except Errno Nat
  | .openat _ _ _ _ => Except Errno Fd
  | .close _ => Except Errno Unit
  | .lseek _ _ _ => Except Errno Nat
  | .clockGettime _ => Except Errno Timespec
  | .getrandom _ _ => Except Errno ByteArray
  | .exitGroup _ => Empty

/-- Postcondition that a platform answer satisfies for operation `op`:
bounded byte counts for `read`, `write`, and `getrandom`. -/
def ValidRes : (op : Op) → Res op → Prop
  | .read _ maxBytes, .ok bs => bs.size ≤ maxBytes
  | .read _ _, .error _ => True
  | .write _ bs, .ok n => n ≤ bs.size
  | .write _ _, .error _ => True
  | .openat _ _ _ _, _ => True
  | .close _, _ => True
  | .lseek _ _ _, _ => True
  | .clockGettime _, _ => True
  | .getrandom len _, .ok bs => bs.size ≤ len
  | .getrandom _ _, .error _ => True
  | .exitGroup _, r => Empty.elim r

/-! ## Untyped platform answers and observable actions -/

/-- First-order answer supplied by the platform environment to a pending `Op`. -/
inductive Answer where
  | readOk (bytes : ByteArray)
  | writeOk (written : Nat)
  | openatOk (fd : Fd)
  | closeOk
  | lseekOk (offset : Nat)
  | clockOk (ts : Timespec)
  | getrandomOk (bytes : ByteArray)
  | err (errno : Errno)
  deriving Inhabited

def Answer.beq : Answer → Answer → Bool
  | .readOk b₁, .readOk b₂ => b₁.data == b₂.data
  | .writeOk n₁, .writeOk n₂ => n₁ == n₂
  | .openatOk f₁, .openatOk f₂ => f₁ == f₂
  | .closeOk, .closeOk => true
  | .lseekOk o₁, .lseekOk o₂ => o₁ == o₂
  | .clockOk t₁, .clockOk t₂ => t₁ == t₂
  | .getrandomOk b₁, .getrandomOk b₂ => b₁.data == b₂.data
  | .err e₁, .err e₂ => e₁ == e₂
  | _, _ => false

instance : BEq Answer where
  beq := Answer.beq

/-- Decode a platform `Answer` into the typed `Res op`, enforcing Linux return-count bounds. -/
def Answer.decode : (op : Op) → Answer → Option (Res op)
  | .read _ maxBytes, .readOk bs => if bs.size ≤ maxBytes then some (.ok bs) else none
  | .read _ _, .err e => some (.error e)
  | .write _ bs, .writeOk n => if n ≤ bs.size then some (.ok n) else none
  | .write _ _, .err e => some (.error e)
  | .openat _ _ _ _, .openatOk fd => some (.ok fd)
  | .openat _ _ _ _, .err e => some (.error e)
  | .close _, .closeOk => some (.ok ())
  | .close _, .err e => some (.error e)
  | .lseek _ _ _, .lseekOk off => some (.ok off)
  | .lseek _ _ _, .err e => some (.error e)
  | .clockGettime _, .clockOk ts => some (.ok ts)
  | .clockGettime _, .err e => some (.error e)
  | .getrandom len _, .getrandomOk bs => if bs.size ≤ len then some (.ok bs) else none
  | .getrandom _ _, .err e => some (.error e)
  | _, _ => none

/-- Encode a typed `Res op` into a platform `Answer`. -/
def Answer.encode : {op : Op} → Res op → Answer
  | .read _ _, .ok bs => .readOk bs
  | .read _ _, .error e => .err e
  | .write _ _, .ok n => .writeOk n
  | .write _ _, .error e => .err e
  | .openat _ _ _ _, .ok fd => .openatOk fd
  | .openat _ _ _ _, .error e => .err e
  | .close _, .ok () => .closeOk
  | .close _, .error e => .err e
  | .lseek _ _ _, .ok off => .lseekOk off
  | .lseek _ _ _, .error e => .err e
  | .clockGettime _, .ok ts => .clockOk ts
  | .clockGettime _, .error e => .err e
  | .getrandom _ _, .ok bs => .getrandomOk bs
  | .getrandom _ _, .error e => .err e
  | .exitGroup _, r => Empty.elim r

/-- Encoding then decoding any valid typed result is the identity. -/
theorem Answer.decode_encode {op : Op} {r : Res op} (hv : ValidRes op r) :
    Answer.decode op (Answer.encode r) = some r := by
  cases op with
  | read fd maxBytes =>
    cases r with
    | ok bs =>
      have hle : bs.size ≤ maxBytes := hv
      simp [Answer.encode, Answer.decode, hle]
    | error e => rfl
  | write fd bs =>
    cases r with
    | ok n =>
      have hle : n ≤ bs.size := hv
      simp [Answer.encode, Answer.decode, hle]
    | error e => rfl
  | openat dirfd path flags mode =>
    cases r with
    | ok fd => rfl
    | error e => rfl
  | close fd =>
    cases r with
    | ok u => cases u; rfl
    | error e => rfl
  | lseek fd off whence =>
    cases r with
    | ok n => rfl
    | error e => rfl
  | clockGettime clk =>
    cases r with
    | ok ts => rfl
    | error e => rfl
  | getrandom len flags =>
    cases r with
    | ok bs =>
      have hle : bs.size ≤ len := hv
      simp [Answer.encode, Answer.decode, hle]
    | error e => rfl
  | exitGroup status =>
    exact Empty.elim r

/-- Every successfully decoded answer satisfies the operation's return postcondition. -/
theorem Answer.decode_valid {op : Op} {a : Answer} {r : Res op}
    (h : Answer.decode op a = some r) : ValidRes op r := by
  cases op <;> cases a <;> simp [Answer.decode] at h
  · obtain ⟨hle, hr⟩ := h; cases hr; exact hle
  · cases h; trivial
  · obtain ⟨hle, hr⟩ := h; cases hr; exact hle
  · cases h; trivial
  · cases h; trivial
  · cases h; trivial
  · cases h; trivial
  · cases h; trivial
  · cases h; trivial
  · cases h; trivial
  · cases h; trivial
  · cases h; trivial
  · obtain ⟨hle, hr⟩ := h; cases hr; exact hle
  · cases h; trivial

/-- Observable next action of a `Prog Unit` after a prefix of platform answers. -/
inductive Action where
  | request (op : Op)
  | done
  | badAnswer (op : Op) (got : Answer)
  deriving Inhabited

def Action.beq : Action → Action → Bool
  | .request o₁, .request o₂ => o₁ == o₂
  | .done, .done => true
  | .badAnswer o₁ a₁, .badAnswer o₂ a₂ => o₁ == o₂ && a₁ == a₂
  | _, _ => false

instance : BEq Action where
  beq := Action.beq

end IxCC.Sys
