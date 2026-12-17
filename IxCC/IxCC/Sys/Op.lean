/-!
# First-order Linux P0 system-call signature (`IxCC.Sys.Op`)

Kernel-pure, universe-0 (`Type 0`) vocabulary for the `IxCC.Sys.Prog` interaction monad
and Stage-1 X4 `StepMachine` roots (Rust parity P3, E0/E3/E4).
Every type and lemma in this module uses only Lean's `Init` prelude with zero `IO`,
zero `partial`, zero `Int`, and zero custom axioms, so `Prog.next` and Stage-1 `StepMachine`
roots have an exact, interpretation-free meaning in every model of the kernel and admit
cleanly through `Src`/`Lam.erase`.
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

/-- Directory descriptor for Linux `*at` system calls (`openat(2)`, `statx(2)`):
either `AT_FDCWD` (current working directory, `-100` in two's complement) or an open `Fd`.
Universe-0 representation with zero `Int` dependency. -/
inductive DirFd where
  | atFdcwd
  | fd (fd : Fd)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Linux x86-64 register word encoding for `DirFd` (`AT_FDCWD = 2^64 - 100`). -/
def DirFd.toWord : DirFd → UInt64
  | .atFdcwd => UInt64.ofNat (2 ^ 64 - 100)
  | .fd f => f.raw.toUInt64

/- Linux x86-64 `openat(2)` constants. -/
namespace OpenFlags

def atFdcwd : DirFd := .atFdcwd
def rdonly : UInt32 := 0x0
def wronly : UInt32 := 0x1
def rdwr : UInt32 := 0x2
def creat : UInt32 := 0x40
def excl : UInt32 := 0x80
def trunc : UInt32 := 0x200
def append : UInt32 := 0x400
def directory : UInt32 := 0x10000
def cloexec : UInt32 := 0x80000

end OpenFlags

/- Linux x86-64 `statx(2)` constants (`<linux/fcntl.h>`, `<linux/stat.h>`). -/
namespace StatxFlags

def atSymlinkNofollow : UInt32 := 0x100
def atEmptyPath : UInt32 := 0x1000
def statxSize : UInt32 := 0x200
def statxBasicStats : UInt32 := 0x7ff
def structSize : Nat := 256

end StatxFlags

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

/-- Two's-complement negative 64-bit seek offset (`-mag` mod `2^64`) for `Op.lseek`. -/
def negSeekOffset (mag : UInt64) : UInt64 :=
  0 - mag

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

/-- Decode an 8-byte little-endian `UInt64` starting at byte offset `off` in `bs`. -/
def readLe64 (bs : ByteArray) (off : Nat) : UInt64 :=
  let b (i : Nat) : UInt64 := (bs.get! (off + i)).toUInt64
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
    (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

/-- Decode a 16-byte Linux x86-64 `struct timespec` (`tv_sec`, `tv_nsec`). -/
def Timespec.ofBytes? (bs : ByteArray) : Option Timespec :=
  if bs.size = 16 then
    some { sec := readLe64 bs 0, nsec := readLe64 bs 8 }
  else
    none

/-- Extract `stx_size` (byte offset `0x28`) from a 256-byte Linux `struct statx`. -/
def statxSizeOf? (bs : ByteArray) : Option UInt64 :=
  if bs.size = StatxFlags.structSize then some (readLe64 bs 0x28) else none

/-- Extract `stx_ino` (byte offset `0x20`) from a 256-byte Linux `struct statx`. -/
def statxInoOf? (bs : ByteArray) : Option UInt64 :=
  if bs.size = StatxFlags.structSize then some (readLe64 bs 0x20) else none

/-! ## P0 operation tags and signature -/

/-- Static tag of each P0 system-call operation, used for reached-operation confinement
(`UsesOnly`) and seccomp BPF filter generation. -/
inductive OpTag where
  | read
  | write
  | openat
  | close
  | lseek
  | pread64
  | pwrite64
  | statx
  | getdents64
  | clockGettime
  | getrandom
  | exitGroup
  deriving BEq, DecidableEq, Repr, Inhabited

def OpTag.all : List OpTag :=
  [.read, .write, .openat, .close, .lseek, .pread64, .pwrite64, .statx, .getdents64,
   .clockGettime, .getrandom, .exitGroup]

/-- Linux x86-64 system-call number for each P0 operation tag. -/
def OpTag.linuxNr : OpTag → Nat
  | .read => 0
  | .write => 1
  | .close => 3
  | .lseek => 8
  | .pread64 => 17
  | .pwrite64 => 18
  | .getdents64 => 217
  | .clockGettime => 228
  | .exitGroup => 231
  | .openat => 257
  | .getrandom => 318
  | .statx => 332

/-- First-order P0 system-call requests (universe-0, zero `Int`).
- `lseek` takes a two's-complement 64-bit `offset : UInt64` (matching x86-64 `rsi`);
- `openat` and `statx` take `DirFd` (`AT_FDCWD` or an open `Fd`);
- `pread64` and `pwrite64` take a non-negative 64-bit `offset : UInt64`. -/
inductive Op where
  | read (fd : Fd) (maxBytes : Nat)
  | write (fd : Fd) (bytes : ByteArray)
  | openat (dirfd : DirFd) (path : ByteArray) (flags : UInt32) (mode : UInt32)
  | close (fd : Fd)
  | lseek (fd : Fd) (offset : UInt64) (whence : Whence)
  | pread64 (fd : Fd) (maxBytes : Nat) (offset : UInt64)
  | pwrite64 (fd : Fd) (bytes : ByteArray) (offset : UInt64)
  | statx (dirfd : DirFd) (path : ByteArray) (flags : UInt32) (mask : UInt32)
  | getdents64 (fd : Fd) (maxBytes : Nat)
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
  | .pread64 _ _ _ => .pread64
  | .pwrite64 _ _ _ => .pwrite64
  | .statx _ _ _ _ => .statx
  | .getdents64 _ _ => .getdents64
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
  | .pread64 fd₁ n₁ o₁, .pread64 fd₂ n₂ o₂ => fd₁ == fd₂ && n₁ == n₂ && o₁ == o₂
  | .pwrite64 fd₁ b₁ o₁, .pwrite64 fd₂ b₂ o₂ => fd₁ == fd₂ && b₁.data == b₂.data && o₁ == o₂
  | .statx d₁ p₁ f₁ m₁, .statx d₂ p₂ f₂ m₂ =>
      d₁ == d₂ && p₁.data == p₂.data && f₁ == f₂ && m₁ == m₂
  | .getdents64 fd₁ n₁, .getdents64 fd₂ n₂ => fd₁ == fd₂ && n₁ == n₂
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
  | .pread64 _ _ _ => Except Errno ByteArray
  | .pwrite64 _ _ _ => Except Errno Nat
  | .statx _ _ _ _ => Except Errno ByteArray
  | .getdents64 _ _ => Except Errno ByteArray
  | .clockGettime _ => Except Errno Timespec
  | .getrandom _ _ => Except Errno ByteArray
  | .exitGroup _ => Empty

/-- Postcondition that a platform answer satisfies for operation `op`:
bounded byte counts for `read`, `write`, `pread64`, `pwrite64`, `getdents64`, `getrandom`,
and exact 256-byte `struct statx` payload for `statx`. -/
def ValidRes : (op : Op) → Res op → Prop
  | .read _ maxBytes, .ok bs => bs.size ≤ maxBytes
  | .read _ _, .error _ => True
  | .write _ bs, .ok n => n ≤ bs.size
  | .write _ _, .error _ => True
  | .openat _ _ _ _, _ => True
  | .close _, _ => True
  | .lseek _ _ _, _ => True
  | .pread64 _ maxBytes _, .ok bs => bs.size ≤ maxBytes
  | .pread64 _ _ _, .error _ => True
  | .pwrite64 _ bs _, .ok n => n ≤ bs.size
  | .pwrite64 _ _ _, .error _ => True
  | .statx _ _ _ _, .ok bs => bs.size = StatxFlags.structSize
  | .statx _ _ _ _, .error _ => True
  | .getdents64 _ maxBytes, .ok bs => bs.size ≤ maxBytes
  | .getdents64 _ _, .error _ => True
  | .clockGettime _, _ => True
  | .getrandom len _, .ok bs => bs.size ≤ len
  | .getrandom _ _, .error _ => True
  | .exitGroup _, r => Empty.elim r

/-! ## Untyped platform answers and observable actions -/

/-- First-order answer supplied by the platform environment to a pending `Op` (universe-0). -/
inductive Answer where
  | readOk (bytes : ByteArray)
  | writeOk (written : Nat)
  | openatOk (fd : Fd)
  | closeOk
  | lseekOk (offset : Nat)
  | preadOk (bytes : ByteArray)
  | pwriteOk (written : Nat)
  | statxOk (raw : ByteArray)
  | getdentsOk (bytes : ByteArray)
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
  | .preadOk b₁, .preadOk b₂ => b₁.data == b₂.data
  | .pwriteOk n₁, .pwriteOk n₂ => n₁ == n₂
  | .statxOk b₁, .statxOk b₂ => b₁.data == b₂.data
  | .getdentsOk b₁, .getdentsOk b₂ => b₁.data == b₂.data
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
  | .pread64 _ maxBytes _, .preadOk bs => if bs.size ≤ maxBytes then some (.ok bs) else none
  | .pread64 _ _ _, .err e => some (.error e)
  | .pwrite64 _ bs _, .pwriteOk n => if n ≤ bs.size then some (.ok n) else none
  | .pwrite64 _ _ _, .err e => some (.error e)
  | .statx _ _ _ _, .statxOk bs => if bs.size = StatxFlags.structSize then some (.ok bs) else none
  | .statx _ _ _ _, .err e => some (.error e)
  | .getdents64 _ maxBytes, .getdentsOk bs => if bs.size ≤ maxBytes then some (.ok bs) else none
  | .getdents64 _ _, .err e => some (.error e)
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
  | .pread64 _ _ _, .ok bs => .preadOk bs
  | .pread64 _ _ _, .error e => .err e
  | .pwrite64 _ _ _, .ok n => .pwriteOk n
  | .pwrite64 _ _ _, .error e => .err e
  | .statx _ _ _ _, .ok bs => .statxOk bs
  | .statx _ _ _ _, .error e => .err e
  | .getdents64 _ _, .ok bs => .getdentsOk bs
  | .getdents64 _ _, .error e => .err e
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
  | pread64 fd maxBytes off =>
    cases r with
    | ok bs =>
      have hle : bs.size ≤ maxBytes := hv
      simp [Answer.encode, Answer.decode, hle]
    | error e => rfl
  | pwrite64 fd bs off =>
    cases r with
    | ok n =>
      have hle : n ≤ bs.size := hv
      simp [Answer.encode, Answer.decode, hle]
    | error e => rfl
  | statx dirfd path flags mask =>
    cases r with
    | ok bs =>
      have heq : bs.size = StatxFlags.structSize := hv
      simp [Answer.encode, Answer.decode, heq]
    | error e => rfl
  | getdents64 fd maxBytes =>
    cases r with
    | ok bs =>
      have hle : bs.size ≤ maxBytes := hv
      simp [Answer.encode, Answer.decode, hle]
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
  · obtain ⟨hle, hr⟩ := h; cases hr; exact hle
  · cases h; trivial
  · obtain ⟨hle, hr⟩ := h; cases hr; exact hle
  · cases h; trivial
  · obtain ⟨heq, hr⟩ := h; cases hr; exact heq
  · cases h; trivial
  · obtain ⟨hle, hr⟩ := h; cases hr; exact hle
  · cases h; trivial
  · cases h; trivial
  · cases h; trivial
  · obtain ⟨hle, hr⟩ := h; cases hr; exact hle
  · cases h; trivial

/-- Observable next action of a `Prog Unit` or `StepMachine` after a prefix of platform answers. -/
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
