import IxCC.Sys.Net.Types

/-!
# First-Order Linux P1 Networking Operation Signature (`IxCC.Sys.Net.Op`)

Kernel-pure, universe-0 (`Type 0`, zero `IO`, zero `Int`, zero `partial`) signature for
P1 networking operations:
- `socket`, `bind`, `listen`, `accept4`, `connect`, `sendto`, `recvfrom`, `setsockopt`,
  `shutdown`, `epoll_create1`, `epoll_ctl`, `epoll_wait`, `pipe2`, `eventfd2`,
  `sendmsg`, `recvmsg`.

Provides static `NetOpTag` (with exact Linux x86-64 syscall numbers `NetOpTag.linuxNr`,
proved injective and `< 2^32`), first-order request type `NetOp`, typed responses `NetRes`,
and response postcondition `NetValidRes` (bounding returned byte/event counts).
-/

set_option autoImplicit false

namespace IxCC.Sys.Net

open IxCC.Sys

/-! ## P1 Networking Operation Tags -/

/-- Static tag for each Linux x86-64 P1 networking and event-loop operation. -/
inductive NetOpTag where
  | socket
  | bind
  | listen
  | accept4
  | connect
  | sendto
  | recvfrom
  | setsockopt
  | shutdown
  | epollCreate1
  | epollCtl
  | epollWait
  | pipe2
  | eventfd2
  | sendmsg
  | recvmsg
  deriving BEq, DecidableEq, Repr, Inhabited

def NetOpTag.all : List NetOpTag :=
  [ .socket, .bind, .listen, .accept4, .connect, .sendto, .recvfrom, .setsockopt,
    .shutdown, .epollCreate1, .epollCtl, .epollWait, .pipe2, .eventfd2,
    .sendmsg, .recvmsg ]

theorem NetOpTag.mem_all (t : NetOpTag) : t ∈ NetOpTag.all := by
  cases t <;> simp [NetOpTag.all]

theorem NetOpTag.all_nodup : NetOpTag.all.Nodup := by
  decide

/-- Canonical Linux x86-64 syscall number (`arch/x86/entry/syscalls/syscall_64.tbl`). -/
def NetOpTag.linuxNr : NetOpTag → Nat
  | .socket => 41
  | .connect => 42
  | .sendto => 44
  | .recvfrom => 45
  | .sendmsg => 46
  | .recvmsg => 47
  | .shutdown => 48
  | .bind => 49
  | .listen => 50
  | .setsockopt => 54
  | .epollWait => 232
  | .epollCtl => 233
  | .accept4 => 288
  | .eventfd2 => 290
  | .epollCreate1 => 291
  | .pipe2 => 293

theorem NetOpTag.linuxNr_injective {t₁ t₂ : NetOpTag} (h : t₁.linuxNr = t₂.linuxNr) :
    t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;> first | rfl | cases h

theorem NetOpTag.linuxNr_fitsU32 (t : NetOpTag) : t.linuxNr < 2 ^ 32 := by
  cases t <;> decide

/-! ## First-Order P1 Networking Requests & Typed Responses -/

/-- First-order P1 networking system-call requests (universe-0). -/
inductive NetOp where
  | socket (domain : AddrFamily) (sockType : SockType) (flags : UInt32) (protocol : UInt32)
  | bind (fd : Fd) (addr : ByteArray)
  | listen (fd : Fd) (backlog : UInt32)
  | accept4 (fd : Fd) (flags : UInt32)
  | connect (fd : Fd) (addr : ByteArray)
  | sendto (fd : Fd) (payload : ByteArray) (flags : UInt32) (destAddr : Option ByteArray)
  | recvfrom (fd : Fd) (maxBytes : Nat) (flags : UInt32) (wantPeer : Bool)
  | setsockopt (fd : Fd) (level : UInt32) (optname : UInt32) (optval : ByteArray)
  | shutdown (fd : Fd) (how : ShutdownHow)
  | epollCreate1 (flags : UInt32)
  | epollCtl (epfd : Fd) (op : UInt32) (fd : Fd) (event : Option EpollEvent)
  | epollWait (epfd : Fd) (maxEvents : Nat) (timeoutMs : UInt32)
  | pipe2 (flags : UInt32)
  | eventfd2 (initval : UInt32) (flags : UInt32)
  | sendmsg (fd : Fd) (hdr : MsgHdr) (chunks : List ByteArray) (flags : UInt32)
  | recvmsg (fd : Fd) (hdr : MsgHdr) (maxBytes : Nat) (flags : UInt32)
  deriving Inhabited

def NetOp.tag : NetOp → NetOpTag
  | .socket _ _ _ _ => .socket
  | .bind _ _ => .bind
  | .listen _ _ => .listen
  | .accept4 _ _ => .accept4
  | .connect _ _ => .connect
  | .sendto _ _ _ _ => .sendto
  | .recvfrom _ _ _ _ => .recvfrom
  | .setsockopt _ _ _ _ => .setsockopt
  | .shutdown _ _ => .shutdown
  | .epollCreate1 _ => .epollCreate1
  | .epollCtl _ _ _ _ => .epollCtl
  | .epollWait _ _ _ => .epollWait
  | .pipe2 _ => .pipe2
  | .eventfd2 _ _ => .eventfd2
  | .sendmsg _ _ _ _ => .sendmsg
  | .recvmsg _ _ _ _ => .recvmsg

/-- Typed result of each P1 networking operation. -/
def NetRes : NetOp → Type
  | .socket _ _ _ _ => Except Errno Fd
  | .bind _ _ => Except Errno Unit
  | .listen _ _ => Except Errno Unit
  | .accept4 _ _ => Except Errno (Fd × Option ByteArray)
  | .connect _ _ => Except Errno Unit
  | .sendto _ _ _ _ => Except Errno Nat
  | .recvfrom _ _ _ _ => Except Errno (ByteArray × Option ByteArray)
  | .setsockopt _ _ _ _ => Except Errno Unit
  | .shutdown _ _ => Except Errno Unit
  | .epollCreate1 _ => Except Errno Fd
  | .epollCtl _ _ _ _ => Except Errno Unit
  | .epollWait _ _ _ => Except Errno (List EpollEvent)
  | .pipe2 _ => Except Errno (Fd × Fd)
  | .eventfd2 _ _ => Except Errno Fd
  | .sendmsg _ _ _ _ => Except Errno Nat
  | .recvmsg _ _ _ _ => Except Errno (ByteArray × UInt32)

/-- Postcondition satisfied by a valid platform response to `op`. -/
def NetValidRes : (op : NetOp) → NetRes op → Prop
  | .socket _ _ _ _, _ => True
  | .bind _ _, _ => True
  | .listen _ _, _ => True
  | .accept4 _ _, _ => True
  | .connect _ _, _ => True
  | .sendto _ payload _ _, .ok n => n ≤ payload.size
  | .sendto _ _ _ _, .error _ => True
  | .recvfrom _ maxBytes _ _, .ok (bs, _) => bs.size ≤ maxBytes
  | .recvfrom _ _ _ _, .error _ => True
  | .setsockopt _ _ _ _, _ => True
  | .shutdown _ _, _ => True
  | .epollCreate1 _, _ => True
  | .epollCtl _ _ _ _, _ => True
  | .epollWait _ maxEvents _, .ok evs => evs.length ≤ maxEvents
  | .epollWait _ _ _, .error _ => True
  | .pipe2 _, _ => True
  | .eventfd2 _ _, _ => True
  | .sendmsg _ _ chunks _, .ok n => n ≤ (chunks.map ByteArray.size).sum
  | .sendmsg _ _ _ _, .error _ => True
  | .recvmsg _ _ maxBytes _, .ok (bs, _) => bs.size ≤ maxBytes
  | .recvmsg _ _ _ _, .error _ => True

end IxCC.Sys.Net
