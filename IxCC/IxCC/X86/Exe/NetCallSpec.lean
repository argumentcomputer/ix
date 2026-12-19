import IxCC.Sys.Net.Op
import IxCC.X86.Exe.CallSpec

/-!
# Single-Source-of-Truth P1 Networking `CallSpec` Table & Seccomp Filter (`IxCC.X86.Exe.NetCallSpec`)

Implements the Rust parity P3 E5 networking system-call specification table over the 16 Linux
x86-64 P1 networking/event-loop syscalls (`socket`, `bind`, `listen`, `accept4`, `connect`,
`sendto`, `recvfrom`, `setsockopt`, `shutdown`, `epoll_create1`, `epoll_ctl`, `epoll_wait`,
`pipe2`, `eventfd2`, `sendmsg`, `recvmsg`) together with the 7 core P0/confinement syscalls
(`read`, `write`, `close`, `rt_sigaction`, `prctl`, `exit_group`, `seccomp`):

1. **Weak frame specifications & `msghdr`/`iovec` scatter-gather framing (`NetMemEffect`,
   `MsgHdrInMem`, `WritesMsgHdr`, `NetCallSpec.Transition`, `NetSyscall`)**:
   - Exact user-memory write bounds for `read`, `pipe2` (8 bytes), `epoll_wait` (`12 * maxevents`),
     `accept4` (optional peer `sockaddr` + 4-byte `addrlen`), `recvfrom` (payload buffer + optional
     peer `sockaddr` + 4-byte `addrlen`), and `recvmsg` (`struct msghdr`, `msg_name`, `msg_control`,
     and every scatter-gather `struct iovec` buffer).
   - Strict hygiene preconditions (`NetCallSpec.Precond`): `socket(2)` restricted to
     `AF_UNIX`/`AF_INET`/`AF_INET6` and `SOCK_STREAM`/`SOCK_DGRAM`; `prctl(2)` restricted to
     `PR_SET_NO_NEW_PRIVS`; `seccomp(2)` restricted to `SECCOMP_SET_MODE_FILTER` (`flags = 0`);
     `rt_sigaction(2)` restricted to startup `SIGPIPE` ignore guard (`oldact = NULL`).
   - Proves **`NetCallSpec.Transition.frame`** for all 23 syscalls.
2. **Typed x86-64 `Shell.Block` procedure templates (`NetCallSpec.emitBlock`, `emitProc`)**:
   - Handles SysV C-ABI `rcx → r10` for 4+ argument syscalls and `.ud2` after `exit_group`.
   - Proves `netTable_emitProc_valid` and `netTable_emitProc_encodes` for every `c : NetCall`.
3. **Reached-op Classic-BPF seccomp filter generator with `AF_INET`/`AF_INET6`/`AF_UNIX` hygiene
   (`netSeccompBpf`, `netSeccompFilter`)**:
   - Canonically deduplicates both `allowed : List NetCall` (`≤ 23`) and
     `allowedDomains : List AddrFamily` (`≤ 3`), proving `netSeccompBpf_fitsU8`,
     `netSeccompBpf_fitsEnc`, lossless byte-level round-trip `netSeccompFilter_decode`, and
     universal soundness **`netSeccompBpf_sound`** (killing all non-reached syscalls, wrong
     architectures, disallowed socket domains, and nonzero upper-32-bit domain arguments via
     `SECCOMP_RET_KILL_PROCESS`).
4. **Generated ledger metadata (`netLedgerTable`)** for `x86-linux-net-p1`.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.NetCallSpec

open IxCC.Sys
open IxCC.Sys.Net
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.Process

/-! ## P1 Networking + Confinement Syscall Schema and Table -/

/-- The 23 Linux x86-64 system calls in the P1 networking + startup/confinement family. -/
inductive NetCall where
  | read
  | write
  | close
  | rtSigaction
  | socket
  | connect
  | sendto
  | recvfrom
  | sendmsg
  | recvmsg
  | shutdown
  | bind
  | listen
  | setsockopt
  | prctl
  | exitGroup
  | epollWait
  | epollCtl
  | accept4
  | eventfd2
  | epollCreate1
  | pipe2
  | seccomp
  deriving BEq, DecidableEq, Repr, Inhabited

def NetCall.all : List NetCall :=
  [ .read, .write, .close, .rtSigaction,
    .socket, .connect, .sendto, .recvfrom, .sendmsg, .recvmsg,
    .shutdown, .bind, .listen, .setsockopt,
    .prctl, .exitGroup, .epollWait, .epollCtl,
    .accept4, .eventfd2, .epollCreate1, .pipe2, .seccomp ]

theorem NetCall.mem_all (c : NetCall) : c ∈ NetCall.all := by
  cases c <;> simp [NetCall.all]

theorem NetCall.all_nodup : NetCall.all.Nodup := by
  decide

/-- Map a high-level P1 `NetOpTag` to its Linux x86-64 `NetCall`. -/
def NetCall.ofNetOpTag : NetOpTag → NetCall
  | .socket => .socket
  | .bind => .bind
  | .listen => .listen
  | .accept4 => .accept4
  | .connect => .connect
  | .sendto => .sendto
  | .recvfrom => .recvfrom
  | .setsockopt => .setsockopt
  | .shutdown => .shutdown
  | .epollCreate1 => .epollCreate1
  | .epollCtl => .epollCtl
  | .epollWait => .epollWait
  | .pipe2 => .pipe2
  | .eventfd2 => .eventfd2
  | .sendmsg => .sendmsg
  | .recvmsg => .recvmsg

/-- Declared user-memory write footprint of a P1 networking or confinement system call. -/
inductive NetMemEffect where
  /-- Writes zero user-space memory (`mem = s.core.memory`). -/
  | none
  /-- May write within `[readReg ptrReg, readReg ptrReg + (readReg lenReg).toNat)`. -/
  | bufArg (ptrReg lenReg : GPR)
  /-- May write within `[readReg ptrReg, readReg ptrReg + size)`. -/
  | fixedOut (ptrReg : GPR) (size : Nat)
  /-- May write up to `maxEvents` packed 12-byte `struct epoll_event` records at `eventsReg`. -/
  | epollEvents (eventsReg maxReg : GPR)
  /-- When both `addrReg ≠ 0` and `addrLenReg ≠ 0`, may write peer `sockaddr` within
  `[addr, addr + readU32(addrLen))` and updated 4-byte `socklen_t` at `[addrLen, addrLen + 4)`. -/
  | sockAddrOut (addrReg addrLenReg : GPR)
  /-- Payload buffer `[bufReg, bufReg + lenReg)` plus optional peer `sockaddr` + `addrlen`. -/
  | bufAndSockAddr (bufReg lenReg addrReg addrLenReg : GPR)
  /-- Scatter/gather `recvmsg` framing via `struct msghdr` at `msgReg`: writes only within
  `msghdr` (56B), optional `msg_name`, optional `msg_control`, and each `iovec` buffer. -/
  | msgHdrOut (msgReg : GPR)
  /-- Terminates the process (`after = none`). -/
  | terminates
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Declared return-value bound in `rax`. -/
inductive NetRetBound where
  /-- Any 64-bit return word (non-negative value or `-errno`). -/
  | any
  /-- When non-negative (`< 2^63`), bounded above by `(readReg lenReg).toNat`. -/
  | leArg (lenReg : GPR)
  /-- When non-negative (`< 2^63`), bounded above by the total `iov_len` sum of `msghdr`. -/
  | leMsgIov (msgReg : GPR)
  /-- Never returns. -/
  | neverReturns
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One row of the single-source-of-truth P1 networking `CallSpec` table. -/
structure NetCallSpec where
  call : NetCall
  name : String
  nr : Nat
  arity : Nat
  argRegs : List GPR
  memEffect : NetMemEffect
  retBound : NetRetBound
  manPage : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Canonical Linux x86-64 specification row for each `NetCall`. -/
def netSpec : NetCall → NetCallSpec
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
  | .rtSigaction =>
      { call := .rtSigaction, name := "rt_sigaction", nr := 13, arity := 4
        argRegs := [.rdi, .rsi, .rdx, .r10]
        memEffect := .none, retBound := .any, manPage := "rt_sigaction(2)" }
  | .socket =>
      { call := .socket, name := "socket", nr := 41, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .none, retBound := .any, manPage := "socket(2)" }
  | .connect =>
      { call := .connect, name := "connect", nr := 42, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .none, retBound := .any, manPage := "connect(2)" }
  | .sendto =>
      { call := .sendto, name := "sendto", nr := 44, arity := 6
        argRegs := [.rdi, .rsi, .rdx, .r10, .r8, .r9]
        memEffect := .none, retBound := .leArg .rdx, manPage := "sendto(2)" }
  | .recvfrom =>
      { call := .recvfrom, name := "recvfrom", nr := 45, arity := 6
        argRegs := [.rdi, .rsi, .rdx, .r10, .r8, .r9]
        memEffect := .bufAndSockAddr .rsi .rdx .r8 .r9, retBound := .leArg .rdx
        manPage := "recvfrom(2)" }
  | .sendmsg =>
      { call := .sendmsg, name := "sendmsg", nr := 46, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .none, retBound := .leMsgIov .rsi, manPage := "sendmsg(2)" }
  | .recvmsg =>
      { call := .recvmsg, name := "recvmsg", nr := 47, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .msgHdrOut .rsi, retBound := .leMsgIov .rsi, manPage := "recvmsg(2)" }
  | .shutdown =>
      { call := .shutdown, name := "shutdown", nr := 48, arity := 2
        argRegs := [.rdi, .rsi]
        memEffect := .none, retBound := .any, manPage := "shutdown(2)" }
  | .bind =>
      { call := .bind, name := "bind", nr := 49, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .none, retBound := .any, manPage := "bind(2)" }
  | .listen =>
      { call := .listen, name := "listen", nr := 50, arity := 2
        argRegs := [.rdi, .rsi]
        memEffect := .none, retBound := .any, manPage := "listen(2)" }
  | .setsockopt =>
      { call := .setsockopt, name := "setsockopt", nr := 54, arity := 5
        argRegs := [.rdi, .rsi, .rdx, .r10, .r8]
        memEffect := .none, retBound := .any, manPage := "setsockopt(2)" }
  | .prctl =>
      { call := .prctl, name := "prctl", nr := 157, arity := 5
        argRegs := [.rdi, .rsi, .rdx, .r10, .r8]
        memEffect := .none, retBound := .any, manPage := "prctl(2)" }
  | .exitGroup =>
      { call := .exitGroup, name := "exit_group", nr := 231, arity := 1
        argRegs := [.rdi]
        memEffect := .terminates, retBound := .neverReturns, manPage := "exit_group(2)" }
  | .epollWait =>
      { call := .epollWait, name := "epoll_wait", nr := 232, arity := 4
        argRegs := [.rdi, .rsi, .rdx, .r10]
        memEffect := .epollEvents .rsi .rdx, retBound := .leArg .rdx, manPage := "epoll_wait(2)" }
  | .epollCtl =>
      { call := .epollCtl, name := "epoll_ctl", nr := 233, arity := 4
        argRegs := [.rdi, .rsi, .rdx, .r10]
        memEffect := .none, retBound := .any, manPage := "epoll_ctl(2)" }
  | .accept4 =>
      { call := .accept4, name := "accept4", nr := 288, arity := 4
        argRegs := [.rdi, .rsi, .rdx, .r10]
        memEffect := .sockAddrOut .rsi .rdx, retBound := .any, manPage := "accept4(2)" }
  | .eventfd2 =>
      { call := .eventfd2, name := "eventfd2", nr := 290, arity := 2
        argRegs := [.rdi, .rsi]
        memEffect := .none, retBound := .any, manPage := "eventfd2(2)" }
  | .epollCreate1 =>
      { call := .epollCreate1, name := "epoll_create1", nr := 291, arity := 1
        argRegs := [.rdi]
        memEffect := .none, retBound := .any, manPage := "epoll_create1(2)" }
  | .pipe2 =>
      { call := .pipe2, name := "pipe2", nr := 293, arity := 2
        argRegs := [.rdi, .rsi]
        memEffect := .fixedOut .rdi EventPipeFlags.pipeFdsSize, retBound := .any
        manPage := "pipe2(2)" }
  | .seccomp =>
      { call := .seccomp, name := "seccomp", nr := 317, arity := 3
        argRegs := [.rdi, .rsi, .rdx]
        memEffect := .none, retBound := .any, manPage := "seccomp(2)" }

/-- The complete P1 networking + startup/confinement specification table. -/
def netTable : List NetCallSpec :=
  NetCall.all.map netSpec

theorem netSpec_nr_ofNetOpTag (t : NetOpTag) :
    (netSpec (NetCall.ofNetOpTag t)).nr = t.linuxNr := by
  cases t <;> rfl

theorem netSpec_nr_injective {c₁ c₂ : NetCall}
    (h : (netSpec c₁).nr = (netSpec c₂).nr) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> first | rfl | cases h

theorem netSpec_nr_fitsU32 (c : NetCall) : (netSpec c).nr < 2 ^ 32 := by
  cases c <;> decide

theorem netSpec_arity_eq_argRegs (c : NetCall) :
    (netSpec c).arity = (netSpec c).argRegs.length := by
  cases c <;> rfl

/-! ## 1. Weak Frame Specifications & `msghdr`/`iovec` Scatter-Gather Framing -/

/-- Address `x` lies inside the byte window `[base, base + len)`. -/
def InRange (base : Word) (len : Nat) (x : Word) : Prop :=
  ∃ i < len, x = base + UInt64.ofNat i

/-- Read a 32-bit little-endian `socklen_t` from memory at `a`. -/
def readU32Mem (m : Memory) (a : Word) : Nat :=
  (u32OfLeBytes (m.bytes a) (m.bytes (a + 1)) (m.bytes (a + 2)) (m.bytes (a + 3))).toNat

/-- Linux kernel `UIO_MAXIOV` limit (`1024` scatter-gather `iovec` entries). -/
def uioMaxIov : Nat := 1024

/-- Decode a 56-byte `struct msghdr` from memory at `msgPtr`. -/
def readMsgHdrMem (m : Memory) (msgPtr : Word) : Option MsgHdr :=
  MsgHdr.ofBytes? (slice m msgPtr msghdrSize)

/-- Decode a 16-byte `struct iovec` at `iovBase + idx * 16`. -/
def readIovecAt (m : Memory) (iovBase : Word) (idx : Nat) : Option Iovec :=
  Iovec.ofBytes? (slice m (iovBase + UInt64.ofNat (idx * iovecSize)) iovecSize)

/-- Decode `n` consecutive `struct iovec` entries starting at `iovBase + start * 16`. -/
def readIovecsMemAux (m : Memory) (iovBase : Word) (start : Nat) : Nat → Option (List Iovec)
  | 0 => some []
  | k + 1 =>
      match readIovecAt m iovBase start, readIovecsMemAux m iovBase (start + 1) k with
      | some v, some rest => some (v :: rest)
      | _, _ => none

/-- Decode `n` consecutive `struct iovec` entries starting at `iovBase`. -/
def readIovecsMem (m : Memory) (iovBase : Word) (n : Nat) : Option (List Iovec) :=
  readIovecsMemAux m iovBase 0 n

/-- `m` holds a well-formed `struct msghdr` at `msgPtr` referencing `iovs` (`≤ UIO_MAXIOV`). -/
def MsgHdrInMem (m : Memory) (msgPtr : Word) (hdr : MsgHdr) (iovs : List Iovec) : Prop :=
  readMsgHdrMem m msgPtr = some hdr ∧
  hdr.msgIovLen.toNat ≤ uioMaxIov ∧
  readIovecsMem m hdr.msgIov hdr.msgIovLen.toNat = some iovs

theorem MsgHdrInMem.unique {m : Memory} {msgPtr : Word} {h₁ h₂ : MsgHdr}
    {iovs₁ iovs₂ : List Iovec}
    (hm₁ : MsgHdrInMem m msgPtr h₁ iovs₁) (hm₂ : MsgHdrInMem m msgPtr h₂ iovs₂) :
    h₁ = h₂ ∧ iovs₁ = iovs₂ := by
  obtain ⟨hr₁, _, hi₁⟩ := hm₁
  obtain ⟨hr₂, _, hi₂⟩ := hm₂
  have hh : h₁ = h₂ := Option.some.inj (hr₁.symm.trans hr₂)
  subst hh
  have hi : iovs₁ = iovs₂ := Option.some.inj (hi₁.symm.trans hi₂)
  exact ⟨rfl, hi⟩

/-- Address `x` lies inside the optional peer `sockaddr` + `socklen_t` write window. -/
def InSockAddrOut (m : Memory) (addrPtr addrLenPtr x : Word) : Prop :=
  addrPtr ≠ 0 ∧ addrLenPtr ≠ 0 ∧
  (InRange addrPtr (readU32Mem m addrLenPtr) x ∨ InRange addrLenPtr 4 x)

/-- Address `x` lies inside the scatter/gather `recvmsg` write footprint described by
`(msgPtr, hdr, iovs)`:
- the 56-byte `struct msghdr` itself (`msg_namelen`, `msg_controllen`, `msg_flags`);
- optional `msg_name` buffer `[msgName, msgName + msgNameLen)`;
- optional `msg_control` ancillary buffer `[msgControl, msgControl + msgControlLen)`;
- any scatter/gather `iovec` buffer `[v.base, v.base + v.len)` for `v ∈ iovs`. -/
def InMsgHdrOut (msgPtr : Word) (hdr : MsgHdr) (iovs : List Iovec) (x : Word) : Prop :=
  InRange msgPtr msghdrSize x ∨
  (hdr.msgName ≠ 0 ∧ InRange hdr.msgName hdr.msgNameLen.toNat x) ∨
  (hdr.msgControl ≠ 0 ∧ InRange hdr.msgControl hdr.msgControlLen.toNat x) ∨
  (∃ v ∈ iovs, InRange v.base v.len.toNat x)

/-- Weak memory-frame postcondition for `accept4` (optional peer `sockaddr` + 4B `addrlen`). -/
def WritesSockAddr (m m' : Memory) (addrPtr addrLenPtr : Word) : Prop :=
  m'.readable = m.readable ∧
  m'.writable = m.writable ∧
  ∀ x, ¬ InSockAddrOut m addrPtr addrLenPtr x → m'.bytes x = m.bytes x

/-- Weak memory-frame postcondition for `recvfrom` (payload buffer + optional peer `sockaddr`). -/
def WritesBufAndSockAddr (m m' : Memory) (bufPtr : Word) (bufLen : Nat)
    (addrPtr addrLenPtr : Word) : Prop :=
  m'.readable = m.readable ∧
  m'.writable = m.writable ∧
  ∀ x, ¬ InRange bufPtr bufLen x → ¬ InSockAddrOut m addrPtr addrLenPtr x →
    m'.bytes x = m.bytes x

/-- Weak memory-frame postcondition for `recvmsg` (`struct msghdr` + scatter/gather `iovec`s). -/
def WritesMsgHdr (m m' : Memory) (msgPtr : Word) : Prop :=
  ∃ hdr iovs, MsgHdrInMem m msgPtr hdr iovs ∧
    m'.readable = m.readable ∧
    m'.writable = m.writable ∧
    ∀ x, ¬ InMsgHdrOut msgPtr hdr iovs x → m'.bytes x = m.bytes x

/-- Memory postcondition generated from a `NetCallSpec`'s `memEffect`. -/
def NetCallSpec.MemOk (spec : NetCallSpec) (s : ByteEval.State) (mem : Memory) : Prop :=
  match spec.memEffect with
  | .none => mem = s.core.memory
  | .bufArg ptr len =>
      WritesWithin s.core.memory mem (s.core.readReg ptr) (s.core.readReg len).toNat
  | .fixedOut ptr sz =>
      WritesWithin s.core.memory mem (s.core.readReg ptr) sz
  | .epollEvents evs maxEv =>
      WritesWithin s.core.memory mem (s.core.readReg evs)
        (EpollConst.eventSize * (s.core.readReg maxEv).toNat)
  | .sockAddrOut addr addrLen =>
      WritesSockAddr s.core.memory mem (s.core.readReg addr) (s.core.readReg addrLen)
  | .bufAndSockAddr buf len addr addrLen =>
      WritesBufAndSockAddr s.core.memory mem (s.core.readReg buf) (s.core.readReg len).toNat
        (s.core.readReg addr) (s.core.readReg addrLen)
  | .msgHdrOut msgReg =>
      WritesMsgHdr s.core.memory mem (s.core.readReg msgReg)
  | .terminates => False

/-- Return-value postcondition generated from a `NetCallSpec`'s `retBound`. -/
def NetCallSpec.RetOk (spec : NetCallSpec) (s : ByteEval.State) (result : Word) : Prop :=
  match spec.retBound with
  | .any => True
  | .leArg len => result.toNat < 2 ^ 63 → result.toNat ≤ (s.core.readReg len).toNat
  | .leMsgIov msgReg =>
      result.toNat < 2 ^ 63 →
        ∀ hdr iovs, MsgHdrInMem s.core.memory (s.core.readReg msgReg) hdr iovs →
          result.toNat ≤ iovecTotalLen iovs
  | .neverReturns => False

/-- Address `x` lies strictly outside `spec`'s declared user-memory write footprint at `s`. -/
def NetCallSpec.OutsideMem (spec : NetCallSpec) (s : ByteEval.State) (x : Word) : Prop :=
  match spec.memEffect with
  | .none => True
  | .bufArg ptr len => ¬ InRange (s.core.readReg ptr) (s.core.readReg len).toNat x
  | .fixedOut ptr sz => ¬ InRange (s.core.readReg ptr) sz x
  | .epollEvents evs maxEv =>
      ¬ InRange (s.core.readReg evs) (EpollConst.eventSize * (s.core.readReg maxEv).toNat) x
  | .sockAddrOut addr addrLen =>
      ¬ InSockAddrOut s.core.memory (s.core.readReg addr) (s.core.readReg addrLen) x
  | .bufAndSockAddr buf len addr addrLen =>
      ¬ InRange (s.core.readReg buf) (s.core.readReg len).toNat x ∧
      ¬ InSockAddrOut s.core.memory (s.core.readReg addr) (s.core.readReg addrLen) x
  | .msgHdrOut msgReg =>
      ∀ hdr iovs, MsgHdrInMem s.core.memory (s.core.readReg msgReg) hdr iovs →
        ¬ InMsgHdrOut (s.core.readReg msgReg) hdr iovs x
  | .terminates => True

/-- 32-bit mask clearing Linux `SOCK_NONBLOCK | SOCK_CLOEXEC` (`0x80800`) from `socket(2)` `arg1`
low 32 bits (`0xfff7f7ff`), isolating the base socket type (`SOCK_STREAM = 1`, `SOCK_DGRAM = 2`). -/
def sockTypeMask : Nat := 0xfff7f7ff

/-- Permitted `socket(2)` type predicate: `arg1Hi = 0` and `(arg1Lo &&& sockTypeMask)` is
either `SOCK_STREAM` (`1`) or `SOCK_DGRAM` (`2`), rejecting `SOCK_RAW` (`3`),
`SOCK_SEQPACKET` (`5`), `SOCK_PACKET` (`10`), `0`, any unknown flag bits, and any high-word
spoofing. -/
def validSockType (arg1Lo arg1Hi : Nat) : Prop :=
  arg1Hi = 0 ∧
    (arg1Lo &&& sockTypeMask = SockType.stream.toNat ∨
     arg1Lo &&& sockTypeMask = SockType.dgram.toNat)

instance (arg1Lo arg1Hi : Nat) : Decidable (validSockType arg1Lo arg1Hi) := by
  unfold validSockType
  infer_instance

/-- Hygiene calling preconditions for multiplexed and networking system calls:
- `socket(2)`: domain `rdi` must be `AF_UNIX (1)`, `AF_INET (2)`, or `AF_INET6 (10)` (excluding
  `AF_PACKET`, `AF_NETLINK`, etc.), `rsi` must satisfy `validSockType` (exact match with the
  cBPF seccomp filter: high 32 bits `0` and low 32 bits masked by `sockTypeMask` equal to
  `SOCK_STREAM (1)` or `SOCK_DGRAM (2)`), and `rdx` (`protocol`) must be `0`.
- `sendmsg(2)` / `recvmsg(2)`: `rsi` must reference a valid `struct msghdr` + `iovec` table
  (`≤ UIO_MAXIOV`).
- `prctl(2)`: restricted to `PR_SET_NO_NEW_PRIVS` (38).
- `seccomp(2)`: restricted to `SECCOMP_SET_MODE_FILTER` (1) with `flags = 0`.
- `rt_sigaction(2)`: restricted to startup `SIGPIPE` (13) ignore guard (`oldact = NULL`). -/
def NetCallSpec.Precond (spec : NetCallSpec) (s : ByteEval.State) : Prop :=
  match spec.call with
  | .socket =>
      (∃ d : AddrFamily, s.core.readReg .rdi = UInt64.ofNat d.toNat) ∧
      validSockType ((s.core.readReg .rsi).toNat % 2 ^ 32) ((s.core.readReg .rsi).toNat / 2 ^ 32) ∧
      s.core.readReg .rdx = 0
  | .sendmsg | .recvmsg =>
      ∃ hdr iovs, MsgHdrInMem s.core.memory (s.core.readReg .rsi) hdr iovs
  | .prctl => s.core.readReg .rdi = prSetNoNewPrivs
  | .seccomp => s.core.readReg .rdi = seccompSetModeFilter ∧ s.core.readReg .rsi = 0
  | .rtSigaction =>
      s.core.readReg .rdi = sigPipe ∧
      s.core.readReg .rdx = 0 ∧
      s.core.readReg .r10 = rtSigsetSize ∧
      slice s.core.memory (s.core.readReg .rsi) 8 = sigIgnBytes
  | _ => True

/-- Input payload byte slice passed from caller memory to the kernel. -/
def NetCallSpec.inBytes (spec : NetCallSpec) (s : ByteEval.State) : List UInt8 :=
  match spec.call with
  | .write | .sendto =>
      slice s.core.memory (s.core.readReg .rsi) (s.core.readReg .rdx).toNat
  | .bind | .connect =>
      slice s.core.memory (s.core.readReg .rsi) (s.core.readReg .rdx).toNat
  | _ => []

/-- Output payload byte slice written by the kernel into caller memory on success. -/
def NetCallSpec.outBytes (spec : NetCallSpec) (s : ByteEval.State) (mem : Memory)
    (result : Word) : List UInt8 :=
  match spec.memEffect with
  | .bufArg ptr _ | .bufAndSockAddr ptr _ _ _ =>
      if result.toNat < 2 ^ 63 then slice mem (s.core.readReg ptr) result.toNat else []
  | .fixedOut ptr sz =>
      if result = 0 then slice mem (s.core.readReg ptr) sz else []
  | .epollEvents evs _ =>
      if result.toNat < 2 ^ 63 then
        slice mem (s.core.readReg evs) (EpollConst.eventSize * result.toNat)
      else []
  | .none | .sockAddrOut _ _ | .msgHdrOut _ | .terminates => []

/-- System-call trace event for `NetSyscall`. -/
inductive NetEvent where
  | call (c : NetCall) (args : List Word)
      (inBytes : List UInt8) (outBytes : List UInt8) (result : Option Word)
  | other (nr : Word)
  deriving DecidableEq, Repr

/-- Weak-frame operational step generated from a single `NetCallSpec` row. -/
def NetCallSpec.Transition (spec : NetCallSpec) (s : ByteEval.State)
    (ev : NetEvent) (after : Option ByteEval.State) : Prop :=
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

/-- Whether state `s` invokes a documented P1 networking/confinement syscall satisfying its
hygiene precondition. -/
def NetDocumented (s : ByteEval.State) : Prop :=
  ∃ c : NetCall, s.core.readReg .rax = UInt64.ofNat (netSpec c).nr ∧ (netSpec c).Precond s

/-- Generated P1 Linux x86-64 networking system-call transition relation. -/
inductive NetSyscall : ByteEval.State → NetEvent → Option ByteEval.State → Prop
  | spec (c : NetCall) {s : ByteEval.State} {ev : NetEvent} {after : Option ByteEval.State}
      (h : (netSpec c).Transition s ev after) : NetSyscall s ev after
  | other {s : ByteEval.State} {after : Option ByteEval.State}
      (h : ¬ NetDocumented s) :
      NetSyscall s (.other (s.core.readReg .rax)) after

private theorem setReg_ne (c : Core) (r₁ r₂ : GPR) (v : Word) (hne : r₂ ≠ r₁) :
    (c.setReg r₁ v).readReg r₂ = c.readReg r₂ := by
  simp [Core.setReg, Core.readReg, hne]

private theorem not_inRange_forall {base : Word} {len : Nat} {x : Word}
    (h : ¬ InRange base len x) : ∀ i < len, x ≠ base + UInt64.ofNat i := by
  intro i hi heq
  exact h ⟨i, hi, heq⟩

/-- **Weak-frame preservation theorem (`NetCallSpec.Transition.frame`)**:
every returning `NetCallSpec.Transition` advances `rip` by 2, preserves all memory permissions,
preserves every memory byte outside `spec.OutsideMem s` (including `recvfrom`, `accept4`,
`epoll_wait`, `pipe2`, and scatter/gather `recvmsg`), and preserves every register other than
`rax`, `rcx`, `r11` (all SysV callee-saved registers). -/
theorem NetCallSpec.Transition.frame {spec : NetCallSpec} {s s' : ByteEval.State} {ev : NetEvent}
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
      simp only [NetCallSpec.MemOk, hme] at hmem
      subst hmem
      refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun r hrax hrcx hr11 => ?_⟩
      show (((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11).readReg r = s.core.readReg r
      rw [setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]
  | bufArg ptr len =>
      rw [hme] at hbody
      obtain ⟨mem, result, rcx, r11, flags, hmem, _, _, hsome⟩ := hbody
      cases hsome
      simp only [NetCallSpec.MemOk, hme] at hmem
      refine ⟨rfl, hmem.1, hmem.2.1, fun x hout => ?_, fun r hrax hrcx hr11 => ?_⟩
      · simp only [NetCallSpec.OutsideMem, hme] at hout
        exact hmem.2.2 x (not_inRange_forall hout)
      · show (((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11).readReg r = s.core.readReg r
        rw [setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]
  | fixedOut ptr sz =>
      rw [hme] at hbody
      obtain ⟨mem, result, rcx, r11, flags, hmem, _, _, hsome⟩ := hbody
      cases hsome
      simp only [NetCallSpec.MemOk, hme] at hmem
      refine ⟨rfl, hmem.1, hmem.2.1, fun x hout => ?_, fun r hrax hrcx hr11 => ?_⟩
      · simp only [NetCallSpec.OutsideMem, hme] at hout
        exact hmem.2.2 x (not_inRange_forall hout)
      · show (((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11).readReg r = s.core.readReg r
        rw [setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]
  | epollEvents evs maxEv =>
      rw [hme] at hbody
      obtain ⟨mem, result, rcx, r11, flags, hmem, _, _, hsome⟩ := hbody
      cases hsome
      simp only [NetCallSpec.MemOk, hme] at hmem
      refine ⟨rfl, hmem.1, hmem.2.1, fun x hout => ?_, fun r hrax hrcx hr11 => ?_⟩
      · simp only [NetCallSpec.OutsideMem, hme] at hout
        exact hmem.2.2 x (not_inRange_forall hout)
      · show (((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11).readReg r = s.core.readReg r
        rw [setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]
  | sockAddrOut addr addrLen =>
      rw [hme] at hbody
      obtain ⟨mem, result, rcx, r11, flags, hmem, _, _, hsome⟩ := hbody
      cases hsome
      simp only [NetCallSpec.MemOk, hme] at hmem
      refine ⟨rfl, hmem.1, hmem.2.1, fun x hout => ?_, fun r hrax hrcx hr11 => ?_⟩
      · simp only [NetCallSpec.OutsideMem, hme] at hout
        exact hmem.2.2 x hout
      · show (((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11).readReg r = s.core.readReg r
        rw [setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]
  | bufAndSockAddr buf len addr addrLen =>
      rw [hme] at hbody
      obtain ⟨mem, result, rcx, r11, flags, hmem, _, _, hsome⟩ := hbody
      cases hsome
      simp only [NetCallSpec.MemOk, hme] at hmem
      refine ⟨rfl, hmem.1, hmem.2.1, fun x hout => ?_, fun r hrax hrcx hr11 => ?_⟩
      · simp only [NetCallSpec.OutsideMem, hme] at hout
        exact hmem.2.2 x hout.1 hout.2
      · show (((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11).readReg r = s.core.readReg r
        rw [setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]
  | msgHdrOut msgReg =>
      rw [hme] at hbody
      obtain ⟨mem, result, rcx, r11, flags, hmem, _, _, hsome⟩ := hbody
      cases hsome
      simp only [NetCallSpec.MemOk, hme] at hmem
      obtain ⟨hdr, iovs, hIn, hR, hW, hPres⟩ := hmem
      refine ⟨rfl, hR, hW, fun x hout => ?_, fun r hrax hrcx hr11 => ?_⟩
      · simp only [NetCallSpec.OutsideMem, hme] at hout
        exact hPres x (hout hdr iovs hIn)
      · show (((s.core.setReg .rax result).setReg .rcx rcx).setReg .r11 r11).readReg r = s.core.readReg r
        rw [setReg_ne _ _ _ _ hr11, setReg_ne _ _ _ _ hrcx, setReg_ne _ _ _ _ hrax]

/-- Disallowed socket domains (e.g. `AF_PACKET = 17`, `AF_NETLINK = 16`) are excluded from
`NetDocumented`. -/
theorem socket_bad_domain_not_documented {s : ByteEval.State}
    (hax : s.core.readReg .rax = 41)
    (hbad : ∀ d : AddrFamily, s.core.readReg .rdi ≠ UInt64.ofNat d.toNat) :
    ¬ NetDocumented s := by
  rintro ⟨c, hnr, hpre⟩
  rw [hax] at hnr
  cases c with
  | socket =>
      obtain ⟨⟨d, hd⟩, _⟩ := hpre
      exact hbad d hd
  | read | write | close | rtSigaction | connect | sendto | recvfrom | sendmsg | recvmsg
  | shutdown | bind | listen | setsockopt | prctl | exitGroup | epollWait | epollCtl
  | accept4 | eventfd2 | epollCreate1 | pipe2 | seccomp =>
      exact absurd hnr (by decide)

/-- Disallowed `socket(2)` types (violating `validSockType`) are excluded from `NetDocumented`. -/
theorem socket_bad_type_not_documented {s : ByteEval.State}
    (hax : s.core.readReg .rax = 41)
    (hbad : ¬ validSockType ((s.core.readReg .rsi).toNat % 2 ^ 32) ((s.core.readReg .rsi).toNat / 2 ^ 32)) :
    ¬ NetDocumented s := by
  rintro ⟨c, hnr, hpre⟩
  rw [hax] at hnr
  cases c with
  | socket => exact hbad hpre.2.1
  | read | write | close | rtSigaction | connect | sendto | recvfrom | sendmsg | recvmsg
  | shutdown | bind | listen | setsockopt | prctl | exitGroup | epollWait | epollCtl
  | accept4 | eventfd2 | epollCreate1 | pipe2 | seccomp =>
      exact absurd hnr (by decide)

/-- Nonzero `socket(2)` protocol (`rdx ≠ 0`) is excluded from `NetDocumented`. -/
theorem socket_bad_protocol_not_documented {s : ByteEval.State}
    (hax : s.core.readReg .rax = 41)
    (hbad : s.core.readReg .rdx ≠ 0) :
    ¬ NetDocumented s := by
  rintro ⟨c, hnr, hpre⟩
  rw [hax] at hnr
  cases c with
  | socket => exact hbad hpre.2.2
  | read | write | close | rtSigaction | connect | sendto | recvfrom | sendmsg | recvmsg
  | shutdown | bind | listen | setsockopt | prctl | exitGroup | epollWait | epollCtl
  | accept4 | eventfd2 | epollCreate1 | pipe2 | seccomp =>
      exact absurd hnr (by decide)

/-! ## 2. Generated Typed x86-64 `Shell.Block` Procedure Templates -/

private def movI (r : GPR) (v : Nat) : Shell.Instr :=
  .instr (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))

private def movR (d s : GPR) : Shell.Instr :=
  .instr (X86.Instr.mov .w64 d (.reg s))

/-- Generate the raw Linux x86-64 shell block for `spec`:
- moves `rcx → r10` when `4 ≤ spec.arity` (SysV C-ABI arg 4 → Linux syscall ABI arg 4);
- loads `rax := spec.nr`;
- executes `.syscall` (`0F 05`);
- terminates with `.ud2` + self-loop when `spec.memEffect = .terminates`, else `.ret`. -/
def NetCallSpec.emitBlock (spec : NetCallSpec) (selfBlock : Nat := 0) : Shell.Block :=
  let prep : Array Shell.Instr :=
    if 4 ≤ spec.arity then #[movR .r10 .rcx, movI .rax spec.nr, .syscall]
    else #[movI .rax spec.nr, .syscall]
  match spec.memEffect with
  | .terminates => { instructions := prep.push .ud2, terminator := .jump (UInt32.ofNat selfBlock) }
  | _ => { instructions := prep, terminator := .ret }

/-- Standalone one-block `Shell.Program` template for `spec`. -/
def NetCallSpec.emitProc (spec : NetCallSpec) : Shell.Program :=
  { blocks := #[spec.emitBlock] }

/-- Every P1 networking procedure template is accepted by `Shell.Program.valid`. -/
theorem netTable_emitProc_valid (c : NetCall) :
    (NetCallSpec.emitProc (netSpec c)).valid = true := by
  cases c <;> decide +kernel

/-- Every P1 networking procedure template encodes cleanly with `Shell.encode`. -/
theorem netTable_emitProc_encodes (c : NetCall) :
    (Shell.encode (NetCallSpec.emitProc (netSpec c))).isOk = true := by
  cases c <;> decide +kernel

/-! ## 3. Reached-Op Classic-BPF Seccomp Filter with `AF_INET`/`AF_INET6`/`AF_UNIX` & `SOCK_STREAM`/`SOCK_DGRAM` Hygiene -/

/-- Classic-BPF ALU AND-immediate opcode (`BPF_ALU | BPF_AND | BPF_K = 0x54`). -/
def bpfAluAndK : Nat := 0x54

/-- `struct seccomp_data` fields inspected by `netSeccompBpf`:
- offset `0`: `nr` (u32)
- offset `4`: `arch` (u32)
- offset `16`: `args[0]` low 32 bits (`socket` domain low word)
- offset `20`: `args[0]` high 32 bits (`socket` domain high word)
- offset `24`: `args[1]` low 32 bits (`socket` type low word)
- offset `28`: `args[1]` high 32 bits (`socket` type high word)
- offset `32`: `args[2]` low 32 bits (`socket` protocol low word)
- offset `36`: `args[2]` high 32 bits (`socket` protocol high word). -/
structure NetSeccompInput where
  arch : Nat
  nr : Nat
  arg0Lo : Nat := 0
  arg0Hi : Nat := 0
  arg1Lo : Nat := 0
  arg1Hi : Nat := 0
  arg2Lo : Nat := 0
  arg2Hi : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pure operational evaluator for classic-BPF seccomp filters inspecting `arch`, `nr`,
`args[0]` (`socket` domain), `args[1]` (`socket` type), and `args[2]` (`socket` protocol) in
`struct seccomp_data`. -/
def evalNetBpfAt (prog : BpfProgram) (inp : NetSeccompInput) : Nat → Nat → Nat → Option Nat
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
            evalNetBpfAt prog inp fuel (pc + 1) v
          else if ins.code == bpfAluAndK then
            evalNetBpfAt prog inp fuel (pc + 1) (acc &&& ins.k)
          else if ins.code == bpfJmpJeqK then
            let nextPc := if acc == ins.k then pc + 1 + ins.jt else pc + 1 + ins.jf
            evalNetBpfAt prog inp fuel nextPc acc
          else if ins.code == bpfRetK then
            some ins.k
          else
            none

/-- Evaluate a classic-BPF program on `inp` from `pc = 0`, `A = 0` with budget `prog.length + 1`. -/
def evalNetSeccomp (prog : BpfProgram) (inp : NetSeccompInput) : Option Nat :=
  evalNetBpfAt prog inp (prog.length + 1) 0 0

/-- Canonical deduplication of `allowed : List NetCall` against `NetCall.all` (`length ≤ 23`). -/
private def memNetCallBool (c : NetCall) : List NetCall → Bool
  | [] => false
  | x :: xs => decide (c = x) || memNetCallBool c xs

private theorem memNetCallBool_iff (c : NetCall) (l : List NetCall) :
    memNetCallBool c l = true ↔ c ∈ l := by
  induction l with
  | nil => simp [memNetCallBool]
  | cons x xs ih => simp [memNetCallBool, ih]

def dedupNetCalls (allowed : List NetCall) : List NetCall :=
  NetCall.all.filter (fun c => memNetCallBool c allowed)

theorem dedupNetCalls_length_le (allowed : List NetCall) :
    (dedupNetCalls allowed).length ≤ NetCall.all.length :=
  List.length_filter_le _ _

theorem dedupNetCalls_nodup (allowed : List NetCall) :
    (dedupNetCalls allowed).Nodup :=
  NetCall.all_nodup.filter _

theorem mem_dedupNetCalls {allowed : List NetCall} {c : NetCall} :
    c ∈ dedupNetCalls allowed ↔ c ∈ allowed := by
  simp [dedupNetCalls, NetCall.mem_all, memNetCallBool_iff]

/-- Canonical deduplication of `domains : List AddrFamily` against `AddrFamily.all` (`length ≤ 3`). -/
private def memDomainBool (d : AddrFamily) : List AddrFamily → Bool
  | [] => false
  | x :: xs => decide (d = x) || memDomainBool d xs

private theorem memDomainBool_iff (d : AddrFamily) (l : List AddrFamily) :
    memDomainBool d l = true ↔ d ∈ l := by
  induction l with
  | nil => simp [memDomainBool]
  | cons x xs ih => simp [memDomainBool, ih]

def dedupDomains (domains : List AddrFamily) : List AddrFamily :=
  AddrFamily.all.filter (fun d => memDomainBool d domains)

theorem dedupDomains_length_le (domains : List AddrFamily) :
    (dedupDomains domains).length ≤ AddrFamily.all.length :=
  List.length_filter_le _ _

theorem dedupDomains_nodup (domains : List AddrFamily) :
    (dedupDomains domains).Nodup :=
  AddrFamily.all_nodup.filter _

theorem mem_dedupDomains {domains : List AddrFamily} {d : AddrFamily} :
    d ∈ dedupDomains domains ↔ d ∈ domains := by
  simp [dedupDomains, AddrFamily.mem_all, memDomainBool_iff]

/-- Comparison chain checking `vals` against accumulator `A`, jumping `rest.length + tailGap`
instructions forward on match (landing at `ALLOW`), or falling through on mismatch. -/
def checkChainGap (tailGap : Nat) : List Nat → BpfProgram
  | [] => []
  | v :: rest => ⟨bpfJmpJeqK, rest.length + tailGap, 0, v⟩ :: checkChainGap tailGap rest

theorem checkChainGap_length (tailGap : Nat) (vals : List Nat) :
    (checkChainGap tailGap vals).length = vals.length := by
  induction vals with
  | nil => rfl
  | cons _ rest ih => simp [checkChainGap, ih]

private def killIns : BpfInstr := ⟨bpfRetK, 0, 0, seccompRetKillProcess⟩
private def allowIns : BpfInstr := ⟨bpfRetK, 0, 0, seccompRetAllow⟩

/-- Core cBPF generator parameterized by non-socket syscall numbers `nonSockNrs` and
optional permitted `socket(2)` domain numbers `domNrs`:
- Always verifies `arch = AUDIT_ARCH_X86_64`, else jumps to `SECCOMP_RET_KILL_PROCESS`.
- Allows every `nr ∈ nonSockNrs`.
- When `domNrs` is non-empty, allows `nr = 41` (`socket`) ONLY when `arg0Hi = 0`,
  `arg0Lo ∈ domNrs`, `arg1Hi = 0`, `(arg1Lo &&& sockTypeMask)` is `SOCK_STREAM` (`1`) or
  `SOCK_DGRAM` (`2`), and `arg2Hi = 0 ∧ arg2Lo = 0` (`protocol == 0`).
- Kills the process (`SECCOMP_RET_KILL_PROCESS`) on everything else. -/
def netSeccompBpfCore (nonSockNrs : List Nat) (domNrs : List Nat) : BpfProgram :=
  if domNrs.isEmpty then
    [ ⟨bpfLdW, 0, 0, 4⟩,
      ⟨bpfJmpJeqK, 0, nonSockNrs.length + 1, auditArchX8664⟩,
      ⟨bpfLdW, 0, 0, 0⟩ ] ++
    checkChainGap 1 nonSockNrs ++
    [ killIns, allowIns ]
  else
    let m := domNrs.length
    [ ⟨bpfLdW, 0, 0, 4⟩,
      ⟨bpfJmpJeqK, 0, nonSockNrs.length + m + 16, auditArchX8664⟩,
      ⟨bpfLdW, 0, 0, 0⟩ ] ++
    checkChainGap (m + 16) nonSockNrs ++
    [ ⟨bpfJmpJeqK, 0, m + 14, (netSpec .socket).nr⟩,
      ⟨bpfLdW, 0, 0, 20⟩,
      ⟨bpfJmpJeqK, 0, m + 12, 0⟩,
      ⟨bpfLdW, 0, 0, 16⟩ ] ++
    checkChainGap 1 domNrs ++
    [ killIns,
      ⟨bpfLdW, 0, 0, 28⟩,
      ⟨bpfJmpJeqK, 0, 8, 0⟩,
      ⟨bpfLdW, 0, 0, 24⟩,
      ⟨bpfAluAndK, 0, 0, sockTypeMask⟩,
      ⟨bpfJmpJeqK, 1, 0, SockType.stream.toNat⟩,
      ⟨bpfJmpJeqK, 0, 4, SockType.dgram.toNat⟩,
      ⟨bpfLdW, 0, 0, 36⟩,
      ⟨bpfJmpJeqK, 0, 2, 0⟩,
      ⟨bpfLdW, 0, 0, 32⟩,
      ⟨bpfJmpJeqK, 1, 0, 0⟩,
      killIns, allowIns ]

/-- Generate the reached-op classic-BPF seccomp filter for `allowed : List NetCall` with
strict `socket(2)` address-family restriction to `allowedDomains`, `SOCK_STREAM`/`SOCK_DGRAM`
type restriction, and `protocol == 0` pinning (default: all three safe families
`[.unix, .inet, .inet6]`; pass `[.inet]` to restrict strictly to IPv4!). -/
def netSeccompBpf (allowed : List NetCall)
    (allowedDomains : List AddrFamily := AddrFamily.all) : BpfProgram :=
  let dedup := dedupNetCalls allowed
  let nonSockNrs := (dedup.filter (fun c => decide (c ≠ .socket))).map fun c => (netSpec c).nr
  let domNrs :=
    if memNetCallBool .socket allowed then
      (dedupDomains allowedDomains).map AddrFamily.toNat
    else
      []
  netSeccompBpfCore nonSockNrs domNrs

/-- Encoded bytes of `netSeccompBpf allowed allowedDomains` (`8 * length` bytes). -/
def netSeccompFilter (allowed : List NetCall)
    (allowedDomains : List AddrFamily := AddrFamily.all) : List UInt8 :=
  (netSeccompBpf allowed allowedDomains).encode

theorem netSeccompBpfCore_length (nonSockNrs domNrs : List Nat) :
    (netSeccompBpfCore nonSockNrs domNrs).length =
      if domNrs.isEmpty then nonSockNrs.length + 5
      else nonSockNrs.length + domNrs.length + 20 := by
  unfold netSeccompBpfCore
  cases h : domNrs.isEmpty <;>
    simp [checkChainGap_length] <;> omega

private theorem checkChainGap_fitsEnc {tailGap : Nat} {vals : List Nat}
    (hlen : vals.length + tailGap ≤ 256)
    (hu32 : ∀ v ∈ vals, v < 2 ^ 32) :
    ∀ ins ∈ checkChainGap tailGap vals, ins.fitsEnc := by
  induction vals with
  | nil => intro _ h; cases h
  | cons x xs ih =>
      intro ins hmem
      simp only [checkChainGap, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · simp only [BpfInstr.fitsEnc]
        refine ⟨by decide, ?_, by decide, hu32 x (List.mem_cons_self ..)⟩
        simp only [List.length_cons] at hlen; omega
      · exact ih (by simp only [List.length_cons] at hlen; omega)
          (fun v hm => hu32 v (List.mem_cons_of_mem _ hm)) ins hrest

theorem netSeccompBpfCore_fitsEnc {nonSockNrs domNrs : List Nat}
    (hlen : nonSockNrs.length + domNrs.length ≤ 236)
    (hn32 : ∀ nr ∈ nonSockNrs, nr < 2 ^ 32)
    (hd32 : ∀ d ∈ domNrs, d < 2 ^ 32) :
    ∀ ins ∈ netSeccompBpfCore nonSockNrs domNrs, ins.fitsEnc := by
  unfold netSeccompBpfCore
  cases hEmpty : domNrs.isEmpty with
  | true =>
      intro ins hmem
      simp only [↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ((rfl | rfl | rfl) | hc) | (rfl | rfl)
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · simp only [BpfInstr.fitsEnc]
        exact ⟨by decide, by decide, by omega, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact checkChainGap_fitsEnc (by omega) hn32 ins hc
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
  | false =>
      intro ins hmem
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with ((((rfl | rfl | rfl) | hc1) | (rfl | rfl | rfl | rfl)) | hc2) |
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · simp only [BpfInstr.fitsEnc]
        exact ⟨by decide, by decide, by omega, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact checkChainGap_fitsEnc (by omega) hn32 ins hc1
      · simp only [BpfInstr.fitsEnc]
        exact ⟨by decide, by decide, by omega, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · simp only [BpfInstr.fitsEnc]
        exact ⟨by decide, by decide, by omega, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact checkChainGap_fitsEnc (by omega) hd32 ins hc2
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide, by decide⟩

/-- Every instruction in `netSeccompBpf allowed allowedDomains` fits all `struct sock_filter`
field widths (`u16` code, `u8` `jt`/`jf`, `u32` `k`) with zero truncation or jump wraparound. -/
theorem netSeccompBpf_fitsEnc (allowed : List NetCall)
    (allowedDomains : List AddrFamily := AddrFamily.all) :
    ∀ ins ∈ netSeccompBpf allowed allowedDomains, ins.fitsEnc := by
  unfold netSeccompBpf
  apply netSeccompBpfCore_fitsEnc
  · have h1 : ((dedupNetCalls allowed).filter (fun c => decide (c ≠ .socket))).length ≤
        (dedupNetCalls allowed).length := List.length_filter_le _ _
    have h2 := dedupNetCalls_length_le allowed
    have h3 := dedupDomains_length_le allowedDomains
    have hallC : NetCall.all.length = 23 := rfl
    have hallD : AddrFamily.all.length = 3 := rfl
    cases memNetCallBool .socket allowed <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_map, List.length_nil] <;> omega
  · intro nr hnr
    rcases List.mem_map.1 hnr with ⟨c, _, rfl⟩
    exact netSpec_nr_fitsU32 c
  · intro d hd
    cases hsock : memNetCallBool .socket allowed with
    | false => simp [hsock] at hd
    | true =>
        simp only [hsock, ↓reduceIte, List.mem_map] at hd
        rcases hd with ⟨dom, _, rfl⟩
        exact dom.toNat_fitsU32

/-- Every instruction in `netSeccompBpf` fits 8-bit `jt`/`jf` jump fields. -/
theorem netSeccompBpf_fitsU8 (allowed : List NetCall)
    (allowedDomains : List AddrFamily := AddrFamily.all) :
    ∀ ins ∈ netSeccompBpf allowed allowedDomains, ins.fitsU8 := by
  intro ins hmem
  have h := netSeccompBpf_fitsEnc allowed allowedDomains ins hmem
  exact ⟨h.2.1, h.2.2.1⟩

/-- **Byte-level `sock_filter` encoding soundness**: decoding `netSeccompFilter` recovers
`netSeccompBpf` losslessly for ANY `allowed` and `allowedDomains`. -/
theorem netSeccompFilter_decode (allowed : List NetCall)
    (allowedDomains : List AddrFamily := AddrFamily.all) :
    BpfProgram.decode (netSeccompFilter allowed allowedDomains) =
      some (netSeccompBpf allowed allowedDomains) :=
  BpfProgram.decode_encode (netSeccompBpf_fitsEnc allowed allowedDomains)

/-! ### Universal Operational Soundness Proof (`netSeccompBpf_sound`) -/

private theorem getElem?_append_right_eq {α : Type} (l₁ l₂ : List α) (k : Nat) :
    (l₁ ++ l₂)[l₁.length + k]? = l₂[k]? := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
      simp only [List.cons_append, List.length_cons]
      have h : xs.length + 1 + k = (xs.length + k) + 1 := by omega
      rw [h, List.getElem?_cons_succ]
      exact ih

/-- Evaluating `checkChainGap (tail.length + 1) vals` inside `pre ++ checkChainGap … vals ++ tail ++ [killIns, allowIns]`:
- if `acc ∈ vals`, jumps directly to `allowIns` and returns `some seccompRetAllow`;
- otherwise falls through to `pre.length + vals.length` with remaining budget `fuel - vals.length`. -/
private theorem evalNetBpfAt_checkChainGap (pre tail : BpfProgram) (inp : NetSeccompInput)
    (acc : Nat) :
    ∀ (vals : List Nat) (fuel : Nat),
      vals.length + 2 ≤ fuel →
      let prog := pre ++ checkChainGap (tail.length + 1) vals ++ tail ++ [killIns, allowIns]
      evalNetBpfAt prog inp fuel pre.length acc =
        if acc ∈ vals then some seccompRetAllow
        else evalNetBpfAt prog inp (fuel - vals.length) (pre.length + vals.length) acc
  | [], fuel, _ => by
      intro prog
      simp [Nat.sub_zero, Nat.add_zero]
  | x :: xs, fuel, hfuel => by
      intro prog
      cases fuel with
      | zero => omega
      | succ f =>
          let stepIns : BpfInstr := ⟨bpfJmpJeqK, xs.length + (tail.length + 1), 0, x⟩
          have hprog : prog = pre ++ (stepIns :: (checkChainGap (tail.length + 1) xs ++ tail ++ [killIns, allowIns])) := by
            simp [prog, stepIns, checkChainGap, List.append_assoc]
          have hget : prog[pre.length]? = some stepIns := by
            rw [hprog]
            have h := getElem?_append_right_eq pre (stepIns :: (checkChainGap (tail.length + 1) xs ++ tail ++ [killIns, allowIns])) 0
            rw [Nat.add_zero] at h
            exact h
          simp only [evalNetBpfAt, hget, stepIns, bpfJmpJeqK, bpfLdW, bpfAluAndK, beq_iff_eq,
            show ¬ (0x15 = 0x20) from by decide, show ¬ (0x15 = 0x54) from by decide, ↓reduceIte]
          by_cases hEq : acc = x
          · simp only [hEq, ↓reduceIte, List.mem_cons, true_or]
            cases f with
            | zero => simp only [List.length_cons] at hfuel; omega
            | succ f' =>
                have hallow : prog[pre.length + 1 + (xs.length + (tail.length + 1))]? = some allowIns := by
                  have hsplit : prog = (pre ++ [stepIns] ++ checkChainGap (tail.length + 1) xs ++ tail) ++ [killIns, allowIns] := by
                    simp [prog, stepIns, checkChainGap, List.append_assoc]
                  rw [hsplit]
                  have hlen : (pre ++ [stepIns] ++ checkChainGap (tail.length + 1) xs ++ tail).length =
                      pre.length + 1 + xs.length + tail.length := by
                    simp [checkChainGap_length]; omega
                  have hidx : pre.length + 1 + (xs.length + (tail.length + 1)) =
                      (pre ++ [stepIns] ++ checkChainGap (tail.length + 1) xs ++ tail).length + 1 := by
                    rw [hlen]; omega
                  rw [hidx, getElem?_append_right_eq]
                  rfl
                simp [evalNetBpfAt, hallow, allowIns, bpfRetK, bpfLdW, bpfAluAndK, bpfJmpJeqK]
          · simp only [hEq, ↓reduceIte, Nat.add_zero, List.mem_cons, false_or]
            have hpre' : pre.length + 1 = (pre ++ [stepIns]).length := by simp
            have hprog' : prog = (pre ++ [stepIns]) ++ checkChainGap (tail.length + 1) xs ++ tail ++ [killIns, allowIns] := by
              simp [prog, stepIns, checkChainGap, List.append_assoc]
            rw [hpre', hprog']
            have ih := evalNetBpfAt_checkChainGap (pre ++ [stepIns]) tail inp acc xs f
              (by simp only [List.length_cons] at hfuel; omega)
            rw [ih]
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
            have hpc : pre.length + 1 + xs.length = pre.length + (xs.length + 1) := by omega
            have hfl : f - xs.length = f + 1 - (xs.length + 1) := by omega
            rw [hpc, hfl, ← hprog']

/-- Evaluating `checkChainGap 1 vals` followed by `killIns :: rest`:
- if `acc ∈ vals`, jumps over `killIns` to `pre.length + vals.length + 1` and returns `res`;
- otherwise falls through to `killIns` and returns `some seccompRetKillProcess`. -/
private theorem evalNetBpfAt_checkChainGap_cont (pre rest : BpfProgram) (inp : NetSeccompInput)
    (acc : Nat) (res : Option Nat) :
    ∀ (vals : List Nat) (fuel : Nat),
      vals.length + 1 ≤ fuel →
      (∀ f, fuel - vals.length ≤ f →
        evalNetBpfAt (pre ++ checkChainGap 1 vals ++ killIns :: rest) inp f
          (pre.length + vals.length + 1) acc = res) →
      let prog := pre ++ checkChainGap 1 vals ++ killIns :: rest
      evalNetBpfAt prog inp fuel pre.length acc =
        if acc ∈ vals then res else some seccompRetKillProcess
  | [], fuel, hfuel, _ => by
      intro prog
      cases fuel with
      | zero => omega
      | succ f =>
          have hkill : prog[pre.length]? = some killIns := by
            have hsplit : prog = pre ++ (killIns :: rest) := by simp [prog, checkChainGap]
            rw [hsplit]
            have h := getElem?_append_right_eq pre (killIns :: rest) 0
            rw [Nat.add_zero] at h
            exact h
          simp [evalNetBpfAt, hkill, killIns, bpfRetK, bpfLdW, bpfAluAndK, bpfJmpJeqK]
  | x :: xs, fuel, hfuel, hcont => by
      intro prog
      cases fuel with
      | zero => omega
      | succ f =>
          let stepIns : BpfInstr := ⟨bpfJmpJeqK, xs.length + 1, 0, x⟩
          have hprog : prog = pre ++ (stepIns :: (checkChainGap 1 xs ++ killIns :: rest)) := by
            simp [prog, stepIns, checkChainGap, List.append_assoc]
          have hget : prog[pre.length]? = some stepIns := by
            rw [hprog]
            have h := getElem?_append_right_eq pre (stepIns :: (checkChainGap 1 xs ++ killIns :: rest)) 0
            rw [Nat.add_zero] at h
            exact h
          simp only [evalNetBpfAt, hget, stepIns, bpfJmpJeqK, bpfLdW, bpfAluAndK, beq_iff_eq,
            show ¬ (0x15 = 0x20) from by decide, show ¬ (0x15 = 0x54) from by decide, ↓reduceIte]
          by_cases hEq : acc = x
          · simp only [hEq, ↓reduceIte, List.mem_cons, true_or]
            have hpc : pre.length + 1 + (xs.length + 1) = pre.length + (x :: xs).length + 1 := by
              simp only [List.length_cons]; omega
            rw [hpc, ← hEq]
            exact hcont f (by simp only [List.length_cons]; omega)
          · simp only [hEq, ↓reduceIte, Nat.add_zero, List.mem_cons, false_or]
            have hpre' : pre.length + 1 = (pre ++ [stepIns]).length := by simp
            have hprog' : prog = (pre ++ [stepIns]) ++ checkChainGap 1 xs ++ killIns :: rest := by
              simp [prog, stepIns, checkChainGap, List.append_assoc]
            rw [hpre', hprog']
            refine evalNetBpfAt_checkChainGap_cont (pre ++ [stepIns]) rest inp acc res xs f
              (by simp only [List.length_cons] at hfuel; omega) ?_
            intro f' hf'
            have hlen' : (pre ++ [stepIns]).length + xs.length + 1 = pre.length + (x :: xs).length + 1 := by
              simp only [List.length_append, List.length_cons, List.length_nil]; omega
            rw [hlen', ← hprog']
            exact hcont f' (by simp only [List.length_cons]; omega)

private theorem evalNetBpfAt_ldW (prog : BpfProgram) (inp : NetSeccompInput)
    {fuel pc acc k : Nat} (hget : prog[pc]? = some ⟨bpfLdW, 0, 0, k⟩) :
    evalNetBpfAt prog inp (fuel + 1) pc acc =
      evalNetBpfAt prog inp fuel (pc + 1)
        (if k == 0 then inp.nr
         else if k == 4 then inp.arch
         else if k == 16 then inp.arg0Lo
         else if k == 20 then inp.arg0Hi
         else if k == 24 then inp.arg1Lo
         else if k == 28 then inp.arg1Hi
         else if k == 32 then inp.arg2Lo
         else if k == 36 then inp.arg2Hi
         else 0) := by
  simp [evalNetBpfAt, hget]

private theorem evalNetBpfAt_aluAnd (prog : BpfProgram) (inp : NetSeccompInput)
    {fuel pc acc k : Nat} (hget : prog[pc]? = some ⟨bpfAluAndK, 0, 0, k⟩) :
    evalNetBpfAt prog inp (fuel + 1) pc acc =
      evalNetBpfAt prog inp fuel (pc + 1) (acc &&& k) := by
  simp [evalNetBpfAt, hget, bpfAluAndK, bpfLdW]

private theorem evalNetBpfAt_jeq_eq (prog : BpfProgram) (inp : NetSeccompInput)
    {fuel pc acc jt jf k : Nat} (hget : prog[pc]? = some ⟨bpfJmpJeqK, jt, jf, k⟩)
    (heq : acc = k) :
    evalNetBpfAt prog inp (fuel + 1) pc acc =
      evalNetBpfAt prog inp fuel (pc + 1 + jt) acc := by
  simp [evalNetBpfAt, hget, bpfJmpJeqK, bpfLdW, bpfAluAndK, heq]

private theorem evalNetBpfAt_jeq_ne (prog : BpfProgram) (inp : NetSeccompInput)
    {fuel pc acc jt jf k : Nat} (hget : prog[pc]? = some ⟨bpfJmpJeqK, jt, jf, k⟩)
    (hne : acc ≠ k) :
    evalNetBpfAt prog inp (fuel + 1) pc acc =
      evalNetBpfAt prog inp fuel (pc + 1 + jf) acc := by
  simp [evalNetBpfAt, hget, bpfJmpJeqK, bpfLdW, bpfAluAndK, hne]

private theorem evalNetBpfAt_ret (prog : BpfProgram) (inp : NetSeccompInput)
    {fuel pc acc k : Nat} (hget : prog[pc]? = some ⟨bpfRetK, 0, 0, k⟩) :
    evalNetBpfAt prog inp (fuel + 1) pc acc = some k := by
  simp [evalNetBpfAt, hget, bpfRetK, bpfLdW, bpfAluAndK, bpfJmpJeqK]

/-- Soundness of `netSeccompBpfCore`: allows iff `arch = x86-64` and either `nr ∈ nonSockNrs`
or (`domNrs ≠ [] ∧ nr = 41 ∧ arg0Hi = 0 ∧ arg0Lo ∈ domNrs ∧ validSockType arg1Lo arg1Hi ∧ arg2Lo = 0 ∧ arg2Hi = 0`);
kills otherwise. -/
theorem netSeccompBpfCore_sound (nonSockNrs domNrs : List Nat) (inp : NetSeccompInput) :
    evalNetSeccomp (netSeccompBpfCore nonSockNrs domNrs) inp =
      if inp.arch = auditArchX8664 ∧
          (inp.nr ∈ nonSockNrs ∨
            (!domNrs.isEmpty ∧ inp.nr = (netSpec .socket).nr ∧
              inp.arg0Hi = 0 ∧ inp.arg0Lo ∈ domNrs ∧
              validSockType inp.arg1Lo inp.arg1Hi ∧
              inp.arg2Lo = 0 ∧ inp.arg2Hi = 0)) then
        some seccompRetAllow
      else
        some seccompRetKillProcess := by
  unfold evalNetSeccomp
  rw [netSeccompBpfCore_length]
  cases hEmpty : domNrs.isEmpty with
  | true =>
      have hnil : domNrs = [] := List.isEmpty_iff.mp hEmpty
      subst hnil
      simp only [Bool.not_true, Bool.false_eq_true, false_and, or_false, ↓reduceIte]
      let prog := netSeccompBpfCore nonSockNrs []
      let hdr : BpfProgram :=
        [ ⟨bpfLdW, 0, 0, 4⟩,
          ⟨bpfJmpJeqK, 0, nonSockNrs.length + 1, auditArchX8664⟩,
          ⟨bpfLdW, 0, 0, 0⟩ ]
      have hp : prog = hdr ++ checkChainGap 1 nonSockNrs ++ [] ++ [killIns, allowIns] := by
        simp [prog, netSeccompBpfCore, hdr]
      have h0 : prog[0]? = some ⟨bpfLdW, 0, 0, 4⟩ := by simp [prog, netSeccompBpfCore]
      have h1 : prog[1]? = some ⟨bpfJmpJeqK, 0, nonSockNrs.length + 1, auditArchX8664⟩ := by
        simp [prog, netSeccompBpfCore]
      have h2 : prog[2]? = some ⟨bpfLdW, 0, 0, 0⟩ := by simp [prog, netSeccompBpfCore]
      have hkill : prog[nonSockNrs.length + 3]? = some killIns := by
        rw [hp]
        have hsplit : hdr ++ checkChainGap 1 nonSockNrs ++ [] ++ [killIns, allowIns] =
            (hdr ++ checkChainGap 1 nonSockNrs) ++ [killIns, allowIns] := by simp
        rw [hsplit]
        have hlen : (hdr ++ checkChainGap 1 nonSockNrs).length = nonSockNrs.length + 3 := by
          simp only [List.length_append, checkChainGap_length, hdr, List.length_cons, List.length_nil]
          omega
        rw [← hlen]
        have h := getElem?_append_right_eq (hdr ++ checkChainGap 1 nonSockNrs) [killIns, allowIns] 0
        rw [Nat.add_zero] at h
        exact h
      change evalNetBpfAt prog inp (nonSockNrs.length + 5 + 1) 0 0 = _
      rw [evalNetBpfAt_ldW prog inp h0]
      simp only [show (4 == 0) = false from rfl, show (4 == 4) = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      by_cases harch : inp.arch = auditArchX8664
      · rw [evalNetBpfAt_jeq_eq prog inp h1 harch]
        rw [evalNetBpfAt_ldW prog inp h2]
        simp only [show (0 == 0) = true from rfl, ↓reduceIte]
        have hc := evalNetBpfAt_checkChainGap hdr [] inp inp.nr nonSockNrs (nonSockNrs.length + 3) (by omega)
        simp only [List.length_nil, Nat.zero_add] at hc
        rw [← hp] at hc
        change evalNetBpfAt prog inp (nonSockNrs.length + 3) hdr.length inp.nr = _
        rw [hc]
        by_cases hmem : inp.nr ∈ nonSockNrs
        · simp [harch, hmem]
        · simp only [harch, hmem, true_and, ↓reduceIte]
          have hf3 : nonSockNrs.length + 3 - nonSockNrs.length = 3 := by omega
          have hpcK : hdr.length + nonSockNrs.length = nonSockNrs.length + 3 := by
            simp [hdr]; omega
          rw [hf3, hpcK]
          exact evalNetBpfAt_ret prog inp hkill
      · rw [evalNetBpfAt_jeq_ne prog inp h1 harch]
        have hpcK : 1 + 1 + (nonSockNrs.length + 1) = nonSockNrs.length + 3 := by omega
        rw [hpcK]
        rw [show nonSockNrs.length + 4 = (nonSockNrs.length + 3) + 1 by omega]
        rw [evalNetBpfAt_ret prog inp hkill]
        simp [harch]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and]
      let m := domNrs.length
      let prog := netSeccompBpfCore nonSockNrs domNrs
      let hdr : BpfProgram :=
        [ ⟨bpfLdW, 0, 0, 4⟩,
          ⟨bpfJmpJeqK, 0, nonSockNrs.length + m + 16, auditArchX8664⟩,
          ⟨bpfLdW, 0, 0, 0⟩ ]
      let arg1Tail : BpfProgram :=
        [ ⟨bpfLdW, 0, 0, 28⟩,
          ⟨bpfJmpJeqK, 0, 8, 0⟩,
          ⟨bpfLdW, 0, 0, 24⟩,
          ⟨bpfAluAndK, 0, 0, sockTypeMask⟩,
          ⟨bpfJmpJeqK, 1, 0, SockType.stream.toNat⟩,
          ⟨bpfJmpJeqK, 0, 4, SockType.dgram.toNat⟩,
          ⟨bpfLdW, 0, 0, 36⟩,
          ⟨bpfJmpJeqK, 0, 2, 0⟩,
          ⟨bpfLdW, 0, 0, 32⟩,
          ⟨bpfJmpJeqK, 1, 0, 0⟩ ]
      let sockTail : BpfProgram :=
        [ ⟨bpfJmpJeqK, 0, m + 14, (netSpec .socket).nr⟩,
          ⟨bpfLdW, 0, 0, 20⟩,
          ⟨bpfJmpJeqK, 0, m + 12, 0⟩,
          ⟨bpfLdW, 0, 0, 16⟩ ] ++ checkChainGap 1 domNrs ++ (killIns :: arg1Tail)
      have hstLen : sockTail.length = m + 15 := by
        simp only [sockTail, arg1Tail, List.length_append, List.length_cons, List.length_nil,
          checkChainGap_length, m]
        omega
      have hp : prog = hdr ++ checkChainGap (sockTail.length + 1) nonSockNrs ++ sockTail ++ [killIns, allowIns] := by
        rw [hstLen]
        simp only [prog, netSeccompBpfCore, hEmpty, Bool.false_eq_true, ↓reduceIte, hdr, sockTail,
          arg1Tail, List.append_assoc, List.cons_append, List.nil_append, m]
      have h0 : prog[0]? = some ⟨bpfLdW, 0, 0, 4⟩ := by simp [prog, netSeccompBpfCore, hEmpty]
      have h1 : prog[1]? = some ⟨bpfJmpJeqK, 0, nonSockNrs.length + m + 16, auditArchX8664⟩ := by
        simp [prog, netSeccompBpfCore, hEmpty, m]
      have h2 : prog[2]? = some ⟨bpfLdW, 0, 0, 0⟩ := by simp [prog, netSeccompBpfCore, hEmpty]
      have htailLen : (hdr ++ checkChainGap (sockTail.length + 1) nonSockNrs ++ sockTail).length =
          nonSockNrs.length + m + 18 := by
        simp only [List.length_append, checkChainGap_length, hstLen, hdr, List.length_cons,
          List.length_nil]
        omega
      have hkillAt : prog[nonSockNrs.length + m + 18]? = some killIns := by
        rw [hp, ← htailLen]
        have h := getElem?_append_right_eq
          (hdr ++ checkChainGap (sockTail.length + 1) nonSockNrs ++ sockTail) [killIns, allowIns] 0
        rw [Nat.add_zero] at h
        exact h
      have hallowAt : prog[nonSockNrs.length + m + 19]? = some allowIns := by
        rw [hp]
        have hidx : nonSockNrs.length + m + 19 =
            (hdr ++ checkChainGap (sockTail.length + 1) nonSockNrs ++ sockTail).length + 1 := by
          rw [htailLen]
        rw [hidx]
        exact getElem?_append_right_eq
          (hdr ++ checkChainGap (sockTail.length + 1) nonSockNrs ++ sockTail) [killIns, allowIns] 1
      change evalNetBpfAt prog inp (nonSockNrs.length + m + 20 + 1) 0 0 = _
      rw [evalNetBpfAt_ldW prog inp h0]
      simp only [show (4 == 0) = false from rfl, show (4 == 4) = true from rfl,
        Bool.false_eq_true, ↓reduceIte]
      by_cases harch : inp.arch = auditArchX8664
      · rw [evalNetBpfAt_jeq_eq prog inp h1 harch]
        rw [evalNetBpfAt_ldW prog inp h2]
        simp only [show (0 == 0) = true from rfl, ↓reduceIte]
        have hc := evalNetBpfAt_checkChainGap hdr sockTail inp inp.nr nonSockNrs
          (nonSockNrs.length + m + 18) (by omega)
        rw [← hp] at hc
        change evalNetBpfAt prog inp (nonSockNrs.length + m + 18) hdr.length inp.nr = _
        rw [hc]
        by_cases hmem : inp.nr ∈ nonSockNrs
        · simp [harch, hmem]
        · simp only [harch, hmem, false_or, true_and, ↓reduceIte]
          have hfRem : nonSockNrs.length + m + 18 - nonSockNrs.length = m + 18 := by omega
          have hpc0 : hdr.length + nonSockNrs.length = nonSockNrs.length + 3 := by
            simp only [hdr, List.length_cons, List.length_nil]; omega
          rw [hfRem, hpc0]
          let midPre : BpfProgram := hdr ++ checkChainGap (sockTail.length + 1) nonSockNrs
          have hmpLen : midPre.length = nonSockNrs.length + 3 := by
            simp only [midPre, List.length_append, hdr, List.length_cons, List.length_nil,
              checkChainGap_length]
            omega
          have hsplitMid : prog = midPre ++ (sockTail ++ [killIns, allowIns]) := by
            rw [hp]; simp [midPre, List.append_assoc]
          have hgetSock : ∀ idx, prog[nonSockNrs.length + 3 + idx]? =
              (sockTail ++ [killIns, allowIns])[idx]? := by
            intro idx
            rw [hsplitMid, ← hmpLen]
            exact getElem?_append_right_eq midPre (sockTail ++ [killIns, allowIns]) idx
          have hs0 : prog[nonSockNrs.length + 3]? =
              some ⟨bpfJmpJeqK, 0, m + 14, (netSpec .socket).nr⟩ := by
            have h := hgetSock 0; rw [Nat.add_zero] at h; rw [h]; rfl
          have hs1 : prog[nonSockNrs.length + 4]? = some ⟨bpfLdW, 0, 0, 20⟩ := by
            have h := hgetSock 1
            rw [show nonSockNrs.length + 3 + 1 = nonSockNrs.length + 4 by omega] at h
            rw [h]; rfl
          have hs2 : prog[nonSockNrs.length + 5]? = some ⟨bpfJmpJeqK, 0, m + 12, 0⟩ := by
            have h := hgetSock 2
            rw [show nonSockNrs.length + 3 + 2 = nonSockNrs.length + 5 by omega] at h
            rw [h]; rfl
          have hs3 : prog[nonSockNrs.length + 6]? = some ⟨bpfLdW, 0, 0, 16⟩ := by
            have h := hgetSock 3
            rw [show nonSockNrs.length + 3 + 3 = nonSockNrs.length + 6 by omega] at h
            rw [h]; rfl
          by_cases hsock : inp.nr = (netSpec .socket).nr
          · rw [show m + 18 = (m + 17) + 1 by omega]
            rw [evalNetBpfAt_jeq_eq prog inp hs0 hsock]
            rw [show nonSockNrs.length + 3 + 1 + 0 = nonSockNrs.length + 4 by omega]
            rw [show m + 17 = (m + 16) + 1 by omega]
            rw [evalNetBpfAt_ldW prog inp hs1]
            simp only [show (20 == 0) = false from rfl, show (20 == 4) = false from rfl,
              show (20 == 16) = false from rfl, show (20 == 20) = true from rfl,
              Bool.false_eq_true, ↓reduceIte]
            rw [show nonSockNrs.length + 4 + 1 = nonSockNrs.length + 5 by omega]
            by_cases hhi : inp.arg0Hi = 0
            · rw [show m + 16 = (m + 15) + 1 by omega]
              rw [evalNetBpfAt_jeq_eq prog inp hs2 hhi]
              rw [show nonSockNrs.length + 5 + 1 + 0 = nonSockNrs.length + 6 by omega]
              rw [show m + 15 = (m + 14) + 1 by omega]
              rw [evalNetBpfAt_ldW prog inp hs3]
              simp only [show (16 == 0) = false from rfl, show (16 == 4) = false from rfl,
                show (16 == 16) = true from rfl, Bool.false_eq_true, ↓reduceIte]
              rw [show nonSockNrs.length + 6 + 1 = nonSockNrs.length + 7 by omega]
              let domPre : BpfProgram := midPre ++
                [ ⟨bpfJmpJeqK, 0, m + 14, (netSpec .socket).nr⟩,
                  ⟨bpfLdW, 0, 0, 20⟩,
                  ⟨bpfJmpJeqK, 0, m + 12, 0⟩,
                  ⟨bpfLdW, 0, 0, 16⟩ ]
              have hdpLen : domPre.length = nonSockNrs.length + 7 := by
                simp only [domPre, List.length_append, hmpLen, List.length_cons, List.length_nil]
              let arg1Pre : BpfProgram := domPre ++ checkChainGap 1 domNrs ++ [killIns]
              have ha1PreLen : arg1Pre.length = nonSockNrs.length + m + 8 := by
                simp only [arg1Pre, List.length_append, hdpLen, checkChainGap_length,
                  List.length_cons, List.length_nil, m]
                omega
              have hdpEq : prog = domPre ++ checkChainGap 1 domNrs ++
                  killIns :: (arg1Tail ++ [killIns, allowIns]) := by
                rw [hsplitMid]; simp [domPre, sockTail, List.append_assoc]
              have hsplitArg1 : prog = arg1Pre ++ (arg1Tail ++ [killIns, allowIns]) := by
                rw [hdpEq]; simp [arg1Pre, List.append_assoc]
              have hgetArg1 : ∀ idx, prog[nonSockNrs.length + m + 8 + idx]? =
                  (arg1Tail ++ [killIns, allowIns])[idx]? := by
                intro idx
                rw [hsplitArg1, ← ha1PreLen]
                exact getElem?_append_right_eq arg1Pre (arg1Tail ++ [killIns, allowIns]) idx
              have ha0 : prog[nonSockNrs.length + m + 8]? = some ⟨bpfLdW, 0, 0, 28⟩ := by
                have h := hgetArg1 0; rw [Nat.add_zero] at h; rw [h]; rfl
              have ha1 : prog[nonSockNrs.length + m + 9]? = some ⟨bpfJmpJeqK, 0, 8, 0⟩ := by
                have h := hgetArg1 1
                rw [show nonSockNrs.length + m + 8 + 1 = nonSockNrs.length + m + 9 by omega] at h
                rw [h]; rfl
              have ha2 : prog[nonSockNrs.length + m + 10]? = some ⟨bpfLdW, 0, 0, 24⟩ := by
                have h := hgetArg1 2
                rw [show nonSockNrs.length + m + 8 + 2 = nonSockNrs.length + m + 10 by omega] at h
                rw [h]; rfl
              have ha3 : prog[nonSockNrs.length + m + 11]? = some ⟨bpfAluAndK, 0, 0, sockTypeMask⟩ := by
                have h := hgetArg1 3
                rw [show nonSockNrs.length + m + 8 + 3 = nonSockNrs.length + m + 11 by omega] at h
                rw [h]; rfl
              have ha4 : prog[nonSockNrs.length + m + 12]? =
                  some ⟨bpfJmpJeqK, 1, 0, SockType.stream.toNat⟩ := by
                have h := hgetArg1 4
                rw [show nonSockNrs.length + m + 8 + 4 = nonSockNrs.length + m + 12 by omega] at h
                rw [h]; rfl
              have ha5 : prog[nonSockNrs.length + m + 13]? =
                  some ⟨bpfJmpJeqK, 0, 4, SockType.dgram.toNat⟩ := by
                have h := hgetArg1 5
                rw [show nonSockNrs.length + m + 8 + 5 = nonSockNrs.length + m + 13 by omega] at h
                rw [h]; rfl
              have ha6 : prog[nonSockNrs.length + m + 14]? = some ⟨bpfLdW, 0, 0, 36⟩ := by
                have h := hgetArg1 6
                rw [show nonSockNrs.length + m + 8 + 6 = nonSockNrs.length + m + 14 by omega] at h
                rw [h]; rfl
              have ha7 : prog[nonSockNrs.length + m + 15]? = some ⟨bpfJmpJeqK, 0, 2, 0⟩ := by
                have h := hgetArg1 7
                rw [show nonSockNrs.length + m + 8 + 7 = nonSockNrs.length + m + 15 by omega] at h
                rw [h]; rfl
              have ha8 : prog[nonSockNrs.length + m + 16]? = some ⟨bpfLdW, 0, 0, 32⟩ := by
                have h := hgetArg1 8
                rw [show nonSockNrs.length + m + 8 + 8 = nonSockNrs.length + m + 16 by omega] at h
                rw [h]; rfl
              have ha9 : prog[nonSockNrs.length + m + 17]? = some ⟨bpfJmpJeqK, 1, 0, 0⟩ := by
                have h := hgetArg1 9
                rw [show nonSockNrs.length + m + 8 + 9 = nonSockNrs.length + m + 17 by omega] at h
                rw [h]; rfl
              let arg2Res : Option Nat :=
                if inp.arg2Lo = 0 ∧ inp.arg2Hi = 0 then some seccompRetAllow
                else some seccompRetKillProcess
              have harg2 : ∀ f acc, 6 ≤ f →
                  evalNetBpfAt prog inp f (nonSockNrs.length + m + 14) acc = arg2Res := by
                intro f acc hf
                obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, by omega⟩
                rw [evalNetBpfAt_ldW prog inp ha6]
                simp only [show (36 == 0) = false from rfl, show (36 == 4) = false from rfl,
                  show (36 == 16) = false from rfl, show (36 == 20) = false from rfl,
                  show (36 == 24) = false from rfl, show (36 == 28) = false from rfl,
                  show (36 == 32) = false from rfl, show (36 == 36) = true from rfl,
                  Bool.false_eq_true, ↓reduceIte]
                rw [show nonSockNrs.length + m + 14 + 1 = nonSockNrs.length + m + 15 by omega]
                obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
                by_cases h2hi : inp.arg2Hi = 0
                · rw [evalNetBpfAt_jeq_eq prog inp ha7 h2hi]
                  rw [show nonSockNrs.length + m + 15 + 1 + 0 = nonSockNrs.length + m + 16 by omega]
                  obtain ⟨f3, rfl⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
                  rw [evalNetBpfAt_ldW prog inp ha8]
                  simp only [show (32 == 0) = false from rfl, show (32 == 4) = false from rfl,
                    show (32 == 16) = false from rfl, show (32 == 20) = false from rfl,
                    show (32 == 24) = false from rfl, show (32 == 28) = false from rfl,
                    show (32 == 32) = true from rfl, Bool.false_eq_true, ↓reduceIte]
                  rw [show nonSockNrs.length + m + 16 + 1 = nonSockNrs.length + m + 17 by omega]
                  obtain ⟨f4, rfl⟩ : ∃ f4, f3 = f4 + 1 := ⟨f3 - 1, by omega⟩
                  by_cases h2lo : inp.arg2Lo = 0
                  · rw [evalNetBpfAt_jeq_eq prog inp ha9 h2lo]
                    rw [show nonSockNrs.length + m + 17 + 1 + 1 = nonSockNrs.length + m + 19 by omega]
                    obtain ⟨f5, rfl⟩ : ∃ f5, f4 = f5 + 1 := ⟨f4 - 1, by omega⟩
                    rw [evalNetBpfAt_ret prog inp hallowAt]
                    simp [arg2Res, h2lo, h2hi]
                  · rw [evalNetBpfAt_jeq_ne prog inp ha9 h2lo]
                    rw [show nonSockNrs.length + m + 17 + 1 + 0 = nonSockNrs.length + m + 18 by omega]
                    obtain ⟨f5, rfl⟩ : ∃ f5, f4 = f5 + 1 := ⟨f4 - 1, by omega⟩
                    rw [evalNetBpfAt_ret prog inp hkillAt]
                    simp [arg2Res, h2lo, h2hi]
                · rw [evalNetBpfAt_jeq_ne prog inp ha7 h2hi]
                  rw [show nonSockNrs.length + m + 15 + 1 + 2 = nonSockNrs.length + m + 18 by omega]
                  obtain ⟨f3, rfl⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
                  rw [evalNetBpfAt_ret prog inp hkillAt]
                  simp [arg2Res, h2hi]
              let arg1Res : Option Nat :=
                if validSockType inp.arg1Lo inp.arg1Hi ∧ inp.arg2Lo = 0 ∧ inp.arg2Hi = 0 then
                  some seccompRetAllow
                else some seccompRetKillProcess
              have hcont : ∀ f, m + 14 - domNrs.length ≤ f →
                  evalNetBpfAt (domPre ++ checkChainGap 1 domNrs ++
                    killIns :: (arg1Tail ++ [killIns, allowIns])) inp f
                    (domPre.length + domNrs.length + 1) inp.arg0Lo = arg1Res := by
                intro f hf
                rw [← hdpEq]
                have hf12 : 12 ≤ f := by omega
                have hpc8 : domPre.length + domNrs.length + 1 = nonSockNrs.length + m + 8 := by
                  rw [hdpLen]; omega
                rw [hpc8]
                obtain ⟨f1, rfl⟩ : ∃ f1, f = f1 + 1 := ⟨f - 1, by omega⟩
                rw [evalNetBpfAt_ldW prog inp ha0]
                simp only [show (28 == 0) = false from rfl, show (28 == 4) = false from rfl,
                  show (28 == 16) = false from rfl, show (28 == 20) = false from rfl,
                  show (28 == 24) = false from rfl, show (28 == 28) = true from rfl,
                  Bool.false_eq_true, ↓reduceIte]
                rw [show nonSockNrs.length + m + 8 + 1 = nonSockNrs.length + m + 9 by omega]
                obtain ⟨f2, rfl⟩ : ∃ f2, f1 = f2 + 1 := ⟨f1 - 1, by omega⟩
                by_cases h1hi : inp.arg1Hi = 0
                · rw [evalNetBpfAt_jeq_eq prog inp ha1 h1hi]
                  rw [show nonSockNrs.length + m + 9 + 1 + 0 = nonSockNrs.length + m + 10 by omega]
                  obtain ⟨f3, rfl⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
                  rw [evalNetBpfAt_ldW prog inp ha2]
                  simp only [show (24 == 0) = false from rfl, show (24 == 4) = false from rfl,
                    show (24 == 16) = false from rfl, show (24 == 20) = false from rfl,
                    show (24 == 24) = true from rfl, Bool.false_eq_true, ↓reduceIte]
                  rw [show nonSockNrs.length + m + 10 + 1 = nonSockNrs.length + m + 11 by omega]
                  obtain ⟨f4, rfl⟩ : ∃ f4, f3 = f4 + 1 := ⟨f3 - 1, by omega⟩
                  rw [evalNetBpfAt_aluAnd prog inp ha3]
                  rw [show nonSockNrs.length + m + 11 + 1 = nonSockNrs.length + m + 12 by omega]
                  obtain ⟨f5, rfl⟩ : ∃ f5, f4 = f5 + 1 := ⟨f4 - 1, by omega⟩
                  by_cases hstream : inp.arg1Lo &&& sockTypeMask = SockType.stream.toNat
                  · rw [evalNetBpfAt_jeq_eq prog inp ha4 hstream]
                    rw [show nonSockNrs.length + m + 12 + 1 + 1 = nonSockNrs.length + m + 14 by omega]
                    rw [harg2 f5 _ (by omega)]
                    simp [arg1Res, arg2Res, validSockType, h1hi, hstream]
                  · rw [evalNetBpfAt_jeq_ne prog inp ha4 hstream]
                    rw [show nonSockNrs.length + m + 12 + 1 + 0 = nonSockNrs.length + m + 13 by omega]
                    obtain ⟨f6, rfl⟩ : ∃ f6, f5 = f6 + 1 := ⟨f5 - 1, by omega⟩
                    by_cases hdgram : inp.arg1Lo &&& sockTypeMask = SockType.dgram.toNat
                    · rw [evalNetBpfAt_jeq_eq prog inp ha5 hdgram]
                      rw [show nonSockNrs.length + m + 13 + 1 + 0 = nonSockNrs.length + m + 14 by omega]
                      rw [harg2 f6 _ (by omega)]
                      simp [arg1Res, arg2Res, validSockType, h1hi, hdgram]
                    · rw [evalNetBpfAt_jeq_ne prog inp ha5 hdgram]
                      rw [show nonSockNrs.length + m + 13 + 1 + 4 = nonSockNrs.length + m + 18 by omega]
                      obtain ⟨f7, rfl⟩ : ∃ f7, f6 = f7 + 1 := ⟨f6 - 1, by omega⟩
                      rw [evalNetBpfAt_ret prog inp hkillAt]
                      simp [arg1Res, validSockType, h1hi, hstream, hdgram]
                · rw [evalNetBpfAt_jeq_ne prog inp ha1 h1hi]
                  rw [show nonSockNrs.length + m + 9 + 1 + 8 = nonSockNrs.length + m + 18 by omega]
                  obtain ⟨f3, rfl⟩ : ∃ f3, f2 = f3 + 1 := ⟨f2 - 1, by omega⟩
                  rw [evalNetBpfAt_ret prog inp hkillAt]
                  simp [arg1Res, validSockType, h1hi]
              have hcd := evalNetBpfAt_checkChainGap_cont domPre (arg1Tail ++ [killIns, allowIns])
                inp inp.arg0Lo arg1Res domNrs (m + 14) (by omega) hcont
              rw [← hdpEq] at hcd
              rw [← hdpLen, hcd]
              by_cases hdom : inp.arg0Lo ∈ domNrs
              · simp [arg1Res, hsock, hhi, hdom]
              · simp [hsock, hhi, hdom]
            · rw [show m + 16 = (m + 15) + 1 by omega]
              rw [evalNetBpfAt_jeq_ne prog inp hs2 hhi]
              rw [show nonSockNrs.length + 5 + 1 + (m + 12) = nonSockNrs.length + m + 18 by omega]
              rw [show m + 15 = (m + 14) + 1 by omega]
              rw [evalNetBpfAt_ret prog inp hkillAt]
              simp [hhi]
          · rw [show m + 18 = (m + 17) + 1 by omega]
            rw [evalNetBpfAt_jeq_ne prog inp hs0 hsock]
            rw [show nonSockNrs.length + 3 + 1 + (m + 14) = nonSockNrs.length + m + 18 by omega]
            rw [show m + 17 = (m + 16) + 1 by omega]
            rw [evalNetBpfAt_ret prog inp hkillAt]
            simp [hsock]
      · rw [evalNetBpfAt_jeq_ne prog inp h1 harch]
        rw [show 1 + 1 + (nonSockNrs.length + m + 16) = nonSockNrs.length + m + 18 by omega]
        rw [show nonSockNrs.length + m + 19 = (nonSockNrs.length + m + 18) + 1 by omega]
        rw [evalNetBpfAt_ret prog inp hkillAt]
        simp [harch]

/-- Exact specification predicate permitted by `netSeccompBpf allowed allowedDomains`. -/
def NetSeccompAllowed (allowed : List NetCall) (allowedDomains : List AddrFamily)
    (inp : NetSeccompInput) : Prop :=
  inp.arch = auditArchX8664 ∧
  ((∃ c ∈ allowed, c ≠ .socket ∧ (netSpec c).nr = inp.nr) ∨
   (.socket ∈ allowed ∧ inp.nr = (netSpec .socket).nr ∧ inp.arg0Hi = 0 ∧
     (∃ d ∈ allowedDomains, d.toNat = inp.arg0Lo) ∧
     validSockType inp.arg1Lo inp.arg1Hi ∧
     inp.arg2Lo = 0 ∧ inp.arg2Hi = 0))

instance (allowed : List NetCall) (allowedDomains : List AddrFamily) (inp : NetSeccompInput) :
    Decidable (NetSeccompAllowed allowed allowedDomains inp) :=
  decidable_of_iff
    (inp.arch = auditArchX8664 ∧
      (allowed.any (fun c => decide (c ≠ .socket ∧ (netSpec c).nr = inp.nr)) = true ∨
       (memNetCallBool .socket allowed = true ∧ inp.nr = (netSpec .socket).nr ∧ inp.arg0Hi = 0 ∧
         allowedDomains.any (fun d => decide (d.toNat = inp.arg0Lo)) = true ∧
         validSockType inp.arg1Lo inp.arg1Hi ∧
         inp.arg2Lo = 0 ∧ inp.arg2Hi = 0)))
    (by
      unfold NetSeccompAllowed
      simp only [List.any_eq_true, decide_eq_true_eq, memNetCallBool_iff])

/-- **Universal Soundness of `netSeccompBpf`**:
for ANY `allowed : List NetCall`, ANY `allowedDomains : List AddrFamily`, and ANY
`inp : NetSeccompInput`, evaluating `netSeccompBpf allowed allowedDomains` returns
`some SECCOMP_RET_ALLOW` iff `NetSeccompAllowed allowed allowedDomains inp`, and
`some SECCOMP_RET_KILL_PROCESS` otherwise. -/
theorem netSeccompBpf_sound (allowed : List NetCall) (allowedDomains : List AddrFamily)
    (inp : NetSeccompInput) :
    evalNetSeccomp (netSeccompBpf allowed allowedDomains) inp =
      if NetSeccompAllowed allowed allowedDomains inp then some seccompRetAllow
      else some seccompRetKillProcess := by
  unfold netSeccompBpf
  rw [netSeccompBpfCore_sound]
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  apply propext
  unfold NetSeccompAllowed
  constructor
  · rintro ⟨harch, hnon | ⟨hne, hnr, hhi, hdom, hvt, h2lo, h2hi⟩⟩
    · refine ⟨harch, .inl ?_⟩
      rcases List.mem_map.1 hnon with ⟨c, hc, hnr⟩
      simp only [List.mem_filter, mem_dedupNetCalls, decide_eq_true_eq] at hc
      exact ⟨c, hc.1, hc.2, hnr⟩
    · refine ⟨harch, .inr ?_⟩
      cases hsock : memNetCallBool .socket allowed with
      | false => simp [hsock] at hne
      | true =>
          simp only [hsock, ↓reduceIte, List.mem_map] at hdom
          rcases hdom with ⟨d, hd, hdn⟩
          rw [mem_dedupDomains] at hd
          exact ⟨(memNetCallBool_iff .socket allowed).1 hsock, hnr, hhi, ⟨d, hd, hdn⟩, hvt, h2lo, h2hi⟩
  · rintro ⟨harch, ⟨c, hc, hns, hnr⟩ | ⟨hsock, hnr, hhi, ⟨d, hd, hdn⟩, hvt, h2lo, h2hi⟩⟩
    · refine ⟨harch, .inl ?_⟩
      refine List.mem_map.2 ⟨c, ?_, hnr⟩
      simp only [List.mem_filter, mem_dedupNetCalls, decide_eq_true_eq]
      exact ⟨hc, hns⟩
    · refine ⟨harch, .inr ?_⟩
      have hsb : memNetCallBool .socket allowed = true :=
        (memNetCallBool_iff .socket allowed).2 hsock
      have hd' : d ∈ dedupDomains allowedDomains := mem_dedupDomains.2 hd
      have hne : !((dedupDomains allowedDomains).map AddrFamily.toNat).isEmpty = true := by
        cases hmap : (dedupDomains allowedDomains).map AddrFamily.toNat with
        | nil =>
            have hmem : d.toNat ∈ (dedupDomains allowedDomains).map AddrFamily.toNat :=
              List.mem_map.2 ⟨d, hd', rfl⟩
            rw [hmap] at hmem
            cases hmem
        | cons _ _ => rfl
      refine ⟨by simpa [hsb] using hne, hnr, hhi, ?_, hvt, h2lo, h2hi⟩
      simp only [hsb, ↓reduceIte]
      exact List.mem_map.2 ⟨d, hd', hdn⟩

/-- Non-reached syscalls (or wrong architectures) are killed with `SECCOMP_RET_KILL_PROCESS`. -/
theorem netSeccompBpf_kills_disallowed (allowed : List NetCall)
    (allowedDomains : List AddrFamily) (inp : NetSeccompInput)
    (hdis : inp.arch ≠ auditArchX8664 ∨ ∀ c ∈ allowed, (netSpec c).nr ≠ inp.nr) :
    evalNetSeccomp (netSeccompBpf allowed allowedDomains) inp = some seccompRetKillProcess := by
  rw [netSeccompBpf_sound]
  apply ite_eq_right_iff.mpr
  rintro ⟨harch, ⟨c, hc, _, hnr⟩ | ⟨hsock, hnr, _⟩⟩
  · rcases hdis with hna | hno
    · exact False.elim (hna harch)
    · exact False.elim (hno c hc hnr)
  · rcases hdis with hna | hno
    · exact False.elim (hna harch)
    · exact False.elim (hno .socket hsock hnr.symm)

/-- Disallowed socket domains (e.g. `AF_PACKET`, `AF_NETLINK`, or `AF_UNIX` when restricted to
`[.inet]`) or nonzero `arg0Hi` are strictly killed with `SECCOMP_RET_KILL_PROCESS`, regardless of
`arg1` and `arg2`. -/
theorem netSeccompBpf_kills_bad_domain (allowed : List NetCall)
    (allowedDomains : List AddrFamily) (domLo domHi : Nat)
    (hbad : domHi ≠ 0 ∨ ∀ d ∈ allowedDomains, d.toNat ≠ domLo)
    (typeLo typeHi protoLo protoHi : Nat := 0) :
    evalNetSeccomp (netSeccompBpf allowed allowedDomains)
      { arch := auditArchX8664, nr := (netSpec .socket).nr,
        arg0Lo := domLo, arg0Hi := domHi, arg1Lo := typeLo, arg1Hi := typeHi,
        arg2Lo := protoLo, arg2Hi := protoHi } =
      some seccompRetKillProcess := by
  rw [netSeccompBpf_sound]
  apply ite_eq_right_iff.mpr
  rintro ⟨_, ⟨c, _, hns, hnr⟩ | ⟨_, _, hhi, ⟨d, hd, hdn⟩, _⟩⟩
  · exact False.elim (hns (netSpec_nr_injective hnr))
  · rcases hbad with hne | hno
    · exact False.elim (hne hhi)
    · exact False.elim (hno d hd hdn)

/-- Disallowed `socket(2)` types (e.g. `SOCK_RAW`, `SOCK_RAW | SOCK_CLOEXEC`, `SOCK_SEQPACKET`,
`SOCK_PACKET`, `0`) or nonzero `arg1Hi` are strictly killed with `SECCOMP_RET_KILL_PROCESS`
even when the socket domain is allowed (`AF_INET`). -/
theorem netSeccompBpf_kills_bad_socktype (allowed : List NetCall)
    (allowedDomains : List AddrFamily) (domLo domHi typeLo typeHi : Nat)
    (hbad : ¬ validSockType typeLo typeHi)
    (protoLo protoHi : Nat := 0) :
    evalNetSeccomp (netSeccompBpf allowed allowedDomains)
      { arch := auditArchX8664, nr := (netSpec .socket).nr,
        arg0Lo := domLo, arg0Hi := domHi, arg1Lo := typeLo, arg1Hi := typeHi,
        arg2Lo := protoLo, arg2Hi := protoHi } =
      some seccompRetKillProcess := by
  rw [netSeccompBpf_sound]
  apply ite_eq_right_iff.mpr
  rintro ⟨_, ⟨c, _, hns, hnr⟩ | ⟨_, _, _, _, hvt, _⟩⟩
  · exact False.elim (hns (netSpec_nr_injective hnr))
  · exact False.elim (hbad hvt)

/-- Any nonzero `socket(2)` protocol (`arg2Lo ≠ 0` or `arg2Hi ≠ 0`) is strictly killed with
`SECCOMP_RET_KILL_PROCESS` even when domain (`AF_INET`) and type (`SOCK_STREAM`) are allowed. -/
theorem netSeccompBpf_kills_bad_protocol (allowed : List NetCall)
    (allowedDomains : List AddrFamily) (domLo domHi typeLo typeHi protoLo protoHi : Nat)
    (hbad : protoLo ≠ 0 ∨ protoHi ≠ 0) :
    evalNetSeccomp (netSeccompBpf allowed allowedDomains)
      { arch := auditArchX8664, nr := (netSpec .socket).nr,
        arg0Lo := domLo, arg0Hi := domHi, arg1Lo := typeLo, arg1Hi := typeHi,
        arg2Lo := protoLo, arg2Hi := protoHi } =
      some seccompRetKillProcess := by
  rw [netSeccompBpf_sound]
  apply ite_eq_right_iff.mpr
  rintro ⟨_, ⟨c, _, hns, hnr⟩ | ⟨_, _, _, _, _, h2lo, h2hi⟩⟩
  · exact False.elim (hns (netSpec_nr_injective hnr))
  · rcases hbad with hlo | hhi
    · exact False.elim (hlo h2lo)
    · exact False.elim (hhi h2hi)

/-! ## 4. Generated Ledger Metadata (`x86-linux-net-p1`) -/

private def renderGpr : GPR → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx"
  | .rsp => "rsp" | .rbp => "rbp" | .rsi => "rsi" | .rdi => "rdi"
  | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11"
  | .r12 => "r12" | .r13 => "r13" | .r14 => "r14" | .r15 => "r15"

private def renderNetMemEffect : NetMemEffect → String
  | .none => "read-only"
  | .bufArg p l => s!"WritesWithin([{renderGpr p}, {renderGpr p} + {renderGpr l}))"
  | .fixedOut p sz => s!"WritesWithin([{renderGpr p}, {renderGpr p} + {sz}))"
  | .epollEvents e m => s!"WritesWithin([{renderGpr e}, {renderGpr e} + 12*{renderGpr m}))"
  | .sockAddrOut a al => s!"WritesSockAddr({renderGpr a}, {renderGpr al})"
  | .bufAndSockAddr b l a al =>
      s!"WritesBufAndSockAddr({renderGpr b}, {renderGpr l}, {renderGpr a}, {renderGpr al})"
  | .msgHdrOut m => s!"WritesMsgHdr({renderGpr m})"
  | .terminates => "terminates"

private def renderNetRetBound : NetRetBound → String
  | .any => "word/-errno"
  | .leArg l => s!"0..{renderGpr l} or -errno"
  | .leMsgIov m => s!"0..iovecTotalLen({renderGpr m}) or -errno"
  | .neverReturns => "never returns"

def NetCallSpec.ledgerRow (spec : NetCallSpec) : String :=
  let regs := String.intercalate "," (spec.argRegs.map renderGpr)
  s!"| `{spec.name}` | `{spec.nr}` | `{regs}` | `{renderNetMemEffect spec.memEffect}` | `{renderNetRetBound spec.retBound}` | `{spec.manPage}` |"

def netLedgerTable : String :=
  let hdr := "| syscall | nr | args | memory frame | return bound | man page |\n|---|---:|---|---|---|---|"
  String.intercalate "\n" (hdr :: netTable.map NetCallSpec.ledgerRow)

end IxCC.X86.Exe.NetCallSpec
