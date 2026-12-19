import IxCC.Sys.Op

/-!
# Linux x86-64 Networking ABI Types, Constants & Lossless Wire Codecs (`IxCC.Sys.Net.Types`)

Kernel-pure, universe-0 (`Type 0`, zero `IO`, zero `Int`, zero `partial`) definitions of
Linux x86-64 P1 networking constants and exact binary structures:

1. **Address families & socket hygiene (`AddrFamily`, `SockType`, `SockFlags`, `ShutdownHow`,
   `SockOptLevel`, `SockOptName`)**:
   - Strictly enumerates safe families `AF_UNIX (1)`, `AF_INET (2)`, `AF_INET6 (10)`.
2. **Socket addresses (`SockAddrIn`, `SockAddrIn6`, `SockAddrUn`)**:
   - Exact 16-byte Linux `struct sockaddr_in` (`sin_family` LE, `sin_port` BE, `sin_addr` BE,
     8 zero pad bytes) with proved lossless round-trip `SockAddrIn.ofBytes_toBytes`.
3. **Epoll ABI (`EpollFlags`, `EpollCtlOp`, `EpollEvents`, `EpollEvent`)**:
   - Exact **12-byte packed** Linux x86-64 `struct epoll_event` (`events : u32` at `+0`,
     `data : u64` at `+4`) with proved lossless round-trip `EpollEvent.ofBytes_toBytes`.
4. **Scatter/gather framing (`Iovec`, `MsgHdr`, `MsgFlags`)**:
   - Exact 16-byte `struct iovec` (`iov_base`, `iov_len`) and 56-byte x86-64 `struct msghdr`
     with proved lossless round-trips `Iovec.ofBytes_toBytes` and `MsgHdr.ofBytes_toBytes`.
5. **Networking `Errno` constants** (`EADDRINUSE`, `ECONNREFUSED`, `ECONNRESET`, etc.).
-/

set_option autoImplicit false

namespace IxCC.Sys.Net

open IxCC.Sys

/-! ## Networking Errno Constants (`<asm-generic/errno.h>`) -/

namespace NetErrno

def ewouldblock : Errno := ⟨11⟩
def emsgsize : Errno := ⟨90⟩
def eprototype : Errno := ⟨91⟩
def enoprotoopt : Errno := ⟨92⟩
def eafnosupport : Errno := ⟨97⟩
def eaddrinuse : Errno := ⟨98⟩
def eaddrnotavail : Errno := ⟨99⟩
def enetunreach : Errno := ⟨101⟩
def econnaborted : Errno := ⟨103⟩
def econnreset : Errno := ⟨104⟩
def enobufs : Errno := ⟨105⟩
def eisconn : Errno := ⟨106⟩
def enotconn : Errno := ⟨107⟩
def etimedout : Errno := ⟨110⟩
def econnrefused : Errno := ⟨111⟩
def einprogress : Errno := ⟨115⟩

end NetErrno

/-! ## Address Families, Socket Types, Options & Shutdown -/

/-- Permitted Linux socket address families for P1 networking hygiene:
excludes raw/packet (`AF_PACKET = 17`), netlink (`AF_NETLINK = 16`), vsock, alg, etc. -/
inductive AddrFamily where
  | unix
  | inet
  | inet6
  deriving BEq, DecidableEq, Repr, Inhabited

def AddrFamily.all : List AddrFamily :=
  [.unix, .inet, .inet6]

theorem AddrFamily.mem_all (d : AddrFamily) : d ∈ AddrFamily.all := by
  cases d <;> simp [AddrFamily.all]

theorem AddrFamily.all_nodup : AddrFamily.all.Nodup := by
  decide

/-- Linux `<linux/socket.h>` numeric identifier (`AF_UNIX = 1`, `AF_INET = 2`, `AF_INET6 = 10`). -/
def AddrFamily.toNat : AddrFamily → Nat
  | .unix => 1
  | .inet => 2
  | .inet6 => 10

def AddrFamily.toUInt16 (d : AddrFamily) : UInt16 :=
  UInt16.ofNat d.toNat

def AddrFamily.ofNat? : Nat → Option AddrFamily
  | 1 => some .unix
  | 2 => some .inet
  | 10 => some .inet6
  | _ => none

theorem AddrFamily.ofNat_toNat (d : AddrFamily) : AddrFamily.ofNat? d.toNat = some d := by
  cases d <;> rfl

theorem AddrFamily.toNat_injective {d₁ d₂ : AddrFamily} (h : d₁.toNat = d₂.toNat) : d₁ = d₂ := by
  cases d₁ <;> cases d₂ <;> first | rfl | cases h

theorem AddrFamily.toNat_fitsU32 (d : AddrFamily) : d.toNat < 2 ^ 32 := by
  cases d <;> decide

/-- Disallowed address families referenced in negative-control proofs/tests. -/
def afNetlink : Nat := 16
def afPacket : Nat := 17

/-- Linux socket communication semantics (`SOCK_STREAM`, `SOCK_DGRAM`). -/
inductive SockType where
  | stream
  | dgram
  deriving BEq, DecidableEq, Repr, Inhabited

def SockType.toNat : SockType → Nat
  | .stream => 1
  | .dgram => 2

/- Linux `socket(2)` / `accept4(2)` / `pipe2(2)` / `eventfd2(2)` descriptor flags. -/
namespace SockFlags

def nonblock : Nat := 0x800
def cloexec : Nat := 0x80000
def streamCloexec : Nat := 1 + cloexec
def dgramCloexec : Nat := 2 + cloexec

end SockFlags

/-- Linux `shutdown(2)` direction (`SHUT_RD = 0`, `SHUT_WR = 1`, `SHUT_RDWR = 2`). -/
inductive ShutdownHow where
  | rd
  | wr
  | rdwr
  deriving BEq, DecidableEq, Repr, Inhabited

def ShutdownHow.toNat : ShutdownHow → Nat
  | .rd => 0
  | .wr => 1
  | .rdwr => 2

/- Linux `setsockopt(2)` levels and option names (`<asm-generic/socket.h>`, `<linux/tcp.h>`). -/
namespace SockOpt

def solSocket : Nat := 1
def ipprotoTcp : Nat := 6
def soReuseAddr : Nat := 2
def soKeepAlive : Nat := 9
def soReusePort : Nat := 15
def tcpNodelay : Nat := 1

end SockOpt

/- Linux `epoll_create1(2)`, `epoll_ctl(2)`, and `epoll_wait(2)` constants (`<linux/eventpoll.h>`). -/
namespace EpollConst

def cloexec : Nat := 0x80000
def ctlAdd : Nat := 1
def ctlDel : Nat := 2
def ctlMod : Nat := 3
def evIn : UInt32 := 0x00000001
def evOut : UInt32 := 0x00000004
def evErr : UInt32 := 0x00000008
def evHup : UInt32 := 0x00000010
def evRdhup : UInt32 := 0x00002000
def evEt : UInt32 := 0x80000000
/-- Exact packed size of `struct epoll_event` on Linux x86-64 (`__attribute__((__packed__))`). -/
def eventSize : Nat := 12

end EpollConst

/- Linux `eventfd2(2)` & `pipe2(2)` flags (`<linux/eventfd.h>`, `<asm-generic/fcntl.h>`). -/
namespace EventPipeFlags

def efdSemaphore : Nat := 1
def efdNonblock : Nat := 0x800
def efdCloexec : Nat := 0x80000
def pipeNonblock : Nat := 0x800
def pipeCloexec : Nat := 0x80000
def pipeFdsSize : Nat := 8

end EventPipeFlags

/- Linux `sendmsg(2)` / `recvmsg(2)` / `sendto(2)` / `recvfrom(2)` flags (`<linux/socket.h>`). -/
namespace MsgFlags

def peek : UInt32 := 0x2
def dontwait : UInt32 := 0x40
def waitall : UInt32 := 0x100
def nosignal : UInt32 := 0x4000
def cmsgCloexec : UInt32 := 0x40000000

end MsgFlags

/-! ## Fixed-Width Byte Codecs (Little-Endian & Network Big-Endian) -/

def u16ToLeBytes (v : UInt16) : List UInt8 :=
  [UInt8.ofNat v.toNat, UInt8.ofNat (v.toNat / 256)]

def u16OfLeBytes (b0 b1 : UInt8) : UInt16 :=
  UInt16.ofNat (b0.toNat + 256 * b1.toNat)

def u16ToBeBytes (v : UInt16) : List UInt8 :=
  [UInt8.ofNat (v.toNat / 256), UInt8.ofNat v.toNat]

def u16OfBeBytes (b0 b1 : UInt8) : UInt16 :=
  UInt16.ofNat (256 * b0.toNat + b1.toNat)

def u32ToLeBytes (v : UInt32) : List UInt8 :=
  [ UInt8.ofNat v.toNat,
    UInt8.ofNat (v.toNat / 256),
    UInt8.ofNat (v.toNat / 65536),
    UInt8.ofNat (v.toNat / 16777216) ]

def u32OfLeBytes (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))

def u32ToBeBytes (v : UInt32) : List UInt8 :=
  [ UInt8.ofNat (v.toNat / 16777216),
    UInt8.ofNat (v.toNat / 65536),
    UInt8.ofNat (v.toNat / 256),
    UInt8.ofNat v.toNat ]

def u32OfBeBytes (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b3.toNat + 256 * (b2.toNat + 256 * (b1.toNat + 256 * b0.toNat)))

def u64ToLeBytes (v : UInt64) : List UInt8 :=
  [ UInt8.ofNat v.toNat,
    UInt8.ofNat (v.toNat / 256),
    UInt8.ofNat (v.toNat / 65536),
    UInt8.ofNat (v.toNat / 16777216),
    UInt8.ofNat (v.toNat / 4294967296),
    UInt8.ofNat (v.toNat / 1099511627776),
    UInt8.ofNat (v.toNat / 281474976710656),
    UInt8.ofNat (v.toNat / 72057594037927936) ]

def u64OfLeBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofNat
    (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat +
      256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))))))

theorem u16OfLeBytes_toLeBytes (v : UInt16) :
    u16OfLeBytes (UInt8.ofNat v.toNat) (UInt8.ofNat (v.toNat / 256)) = v := by
  apply UInt16.toNat_inj.mp
  have hv : v.toNat < 65536 := v.toBitVec.isLt
  simp only [u16OfLeBytes, UInt16.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem u16OfBeBytes_toBeBytes (v : UInt16) :
    u16OfBeBytes (UInt8.ofNat (v.toNat / 256)) (UInt8.ofNat v.toNat) = v := by
  apply UInt16.toNat_inj.mp
  have hv : v.toNat < 65536 := v.toBitVec.isLt
  simp only [u16OfBeBytes, UInt16.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem u32OfLeBytes_toLeBytes (v : UInt32) :
    u32OfLeBytes (UInt8.ofNat v.toNat) (UInt8.ofNat (v.toNat / 256))
      (UInt8.ofNat (v.toNat / 65536)) (UInt8.ofNat (v.toNat / 16777216)) = v := by
  apply UInt32.toNat_inj.mp
  have hv : v.toNat < 4294967296 := v.toBitVec.isLt
  simp only [u32OfLeBytes, UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem u32OfBeBytes_toBeBytes (v : UInt32) :
    u32OfBeBytes (UInt8.ofNat (v.toNat / 16777216)) (UInt8.ofNat (v.toNat / 65536))
      (UInt8.ofNat (v.toNat / 256)) (UInt8.ofNat v.toNat) = v := by
  apply UInt32.toNat_inj.mp
  have hv : v.toNat < 4294967296 := v.toBitVec.isLt
  simp only [u32OfBeBytes, UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  omega

theorem u64OfLeBytes_toLeBytes (v : UInt64) :
    u64OfLeBytes (UInt8.ofNat v.toNat) (UInt8.ofNat (v.toNat / 256))
      (UInt8.ofNat (v.toNat / 65536)) (UInt8.ofNat (v.toNat / 16777216))
      (UInt8.ofNat (v.toNat / 4294967296)) (UInt8.ofNat (v.toNat / 1099511627776))
      (UInt8.ofNat (v.toNat / 281474976710656)) (UInt8.ofNat (v.toNat / 72057594037927936)) = v := by
  apply UInt64.toNat_inj.mp
  have hv : v.toNat < 18446744073709551616 := v.toBitVec.isLt
  simp only [u64OfLeBytes, UInt64.toNat_ofNat', UInt8.toNat_ofNat']
  omega

/-! ## `struct sockaddr_in` (16 bytes, Linux x86-64) -/

def sockaddrInSize : Nat := 16
def sockaddrIn6Size : Nat := 28
def sockaddrUnSize : Nat := 110
def sockaddrStorageSize : Nat := 128

/-- IPv4 socket address (`struct sockaddr_in`): host-order `port` and IPv4 octets `a.b.c.d`
packed as big-endian `addr = (a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d`. -/
structure SockAddrIn where
  port : UInt16
  addr : UInt32
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Construct an IPv4 address from its four octets `a.b.c.d`. -/
def ipv4 (a b c d : UInt8) : UInt32 :=
  UInt32.ofNat (d.toNat + 256 * (c.toNat + 256 * (b.toNat + 256 * a.toNat)))

/-- Loopback IPv4 address `127.0.0.1` (`0x7F000001`). -/
def ipv4Loopback : UInt32 := ipv4 127 0 0 1

/-- Wildcard IPv4 address `0.0.0.0` (`INADDR_ANY`). -/
def ipv4Any : UInt32 := ipv4 0 0 0 0

/-- Loopback `sockaddr_in` for `127.0.0.1:port`. -/
def SockAddrIn.loopback (port : UInt16) : SockAddrIn :=
  { port, addr := ipv4Loopback }

/-- Encode `SockAddrIn` as the exact 16-byte Linux `struct sockaddr_in`:
`sin_family = AF_INET (2)` LE (2B), `sin_port` BE (2B), `sin_addr` BE (4B), zero pad (8B). -/
def SockAddrIn.toBytes (sa : SockAddrIn) : List UInt8 :=
  u16ToLeBytes AddrFamily.inet.toUInt16 ++
  u16ToBeBytes sa.port ++
  u32ToBeBytes sa.addr ++
  [0, 0, 0, 0, 0, 0, 0, 0]

/-- Decode a 16-byte Linux `struct sockaddr_in` (requiring `sin_family == AF_INET`). -/
def SockAddrIn.ofBytes? : List UInt8 → Option SockAddrIn
  | [f0, f1, p0, p1, a0, a1, a2, a3, _, _, _, _, _, _, _, _] =>
      if u16OfLeBytes f0 f1 == AddrFamily.inet.toUInt16 then
        some { port := u16OfBeBytes p0 p1, addr := u32OfBeBytes a0 a1 a2 a3 }
      else
        none
  | _ => none

theorem SockAddrIn.toBytes_length (sa : SockAddrIn) :
    sa.toBytes.length = sockaddrInSize := by
  rfl

theorem SockAddrIn.ofBytes_toBytes (sa : SockAddrIn) :
    SockAddrIn.ofBytes? sa.toBytes = some sa := by
  cases sa with
  | mk port addr =>
      simp only [SockAddrIn.toBytes, SockAddrIn.ofBytes?, u16ToLeBytes, u16ToBeBytes, u32ToBeBytes,
        List.cons_append, List.nil_append]
      have hfam : (u16OfLeBytes (UInt8.ofNat AddrFamily.inet.toUInt16.toNat)
          (UInt8.ofNat (AddrFamily.inet.toUInt16.toNat / 256)) == AddrFamily.inet.toUInt16) = true := by
        decide
      rw [hfam]
      simp only [↓reduceIte, Option.some.injEq, SockAddrIn.mk.injEq]
      exact ⟨u16OfBeBytes_toBeBytes port, u32OfBeBytes_toBeBytes addr⟩

/-! ## `struct epoll_event` (12 bytes packed, Linux x86-64) -/

/-- Linux x86-64 packed 12-byte `struct epoll_event` (`u32 events` at `+0`, `u64 data` at `+4`). -/
structure EpollEvent where
  events : UInt32
  data : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

def EpollEvent.toBytes (ev : EpollEvent) : List UInt8 :=
  u32ToLeBytes ev.events ++ u64ToLeBytes ev.data

def EpollEvent.ofBytes? : List UInt8 → Option EpollEvent
  | [e0, e1, e2, e3, d0, d1, d2, d3, d4, d5, d6, d7] =>
      some { events := u32OfLeBytes e0 e1 e2 e3, data := u64OfLeBytes d0 d1 d2 d3 d4 d5 d6 d7 }
  | _ => none

theorem EpollEvent.toBytes_length (ev : EpollEvent) :
    ev.toBytes.length = EpollConst.eventSize := by
  rfl

theorem EpollEvent.ofBytes_toBytes (ev : EpollEvent) :
    EpollEvent.ofBytes? ev.toBytes = some ev := by
  cases ev with
  | mk events data =>
      simp only [EpollEvent.toBytes, EpollEvent.ofBytes?, u32ToLeBytes, u64ToLeBytes,
        List.cons_append, List.nil_append, Option.some.injEq, EpollEvent.mk.injEq]
      exact ⟨u32OfLeBytes_toLeBytes events, u64OfLeBytes_toLeBytes data⟩

/-! ## Scatter/Gather Framing: `struct iovec` (16B) and `struct msghdr` (56B) -/

def iovecSize : Nat := 16
def msghdrSize : Nat := 56

/-- Linux x86-64 `struct iovec` (`void *iov_base; size_t iov_len;`, 16 bytes). -/
structure Iovec where
  base : UInt64
  len : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

def Iovec.toBytes (v : Iovec) : List UInt8 :=
  u64ToLeBytes v.base ++ u64ToLeBytes v.len

def Iovec.ofBytes? : List UInt8 → Option Iovec
  | [b0, b1, b2, b3, b4, b5, b6, b7, l0, l1, l2, l3, l4, l5, l6, l7] =>
      some { base := u64OfLeBytes b0 b1 b2 b3 b4 b5 b6 b7
             len := u64OfLeBytes l0 l1 l2 l3 l4 l5 l6 l7 }
  | _ => none

theorem Iovec.toBytes_length (v : Iovec) : v.toBytes.length = iovecSize := by
  rfl

theorem Iovec.ofBytes_toBytes (v : Iovec) : Iovec.ofBytes? v.toBytes = some v := by
  cases v with
  | mk base len =>
      simp only [Iovec.toBytes, Iovec.ofBytes?, u64ToLeBytes, List.cons_append, List.nil_append,
        Option.some.injEq, Iovec.mk.injEq]
      exact ⟨u64OfLeBytes_toLeBytes base, u64OfLeBytes_toLeBytes len⟩

/-- Sum of `iov_len` across a scatter/gather `iovec` vector. -/
def iovecTotalLen (iovs : List Iovec) : Nat :=
  (iovs.map fun v => v.len.toNat).sum

/-- Linux x86-64 `struct msghdr` (56 bytes, System V x86-64 alignment):
- `+0`  (8B): `void *msg_name`
- `+8`  (4B): `socklen_t msg_namelen`
- `+12` (4B): padding
- `+16` (8B): `struct iovec *msg_iov`
- `+24` (8B): `size_t msg_iovlen`
- `+32` (8B): `void *msg_control`
- `+40` (8B): `size_t msg_controllen`
- `+48` (4B): `int msg_flags`
- `+52` (4B): trailing padding. -/
structure MsgHdr where
  msgName : UInt64
  msgNameLen : UInt32
  msgIov : UInt64
  msgIovLen : UInt64
  msgControl : UInt64
  msgControlLen : UInt64
  msgFlags : UInt32
  deriving BEq, DecidableEq, Repr, Inhabited

def MsgHdr.toBytes (h : MsgHdr) : List UInt8 :=
  u64ToLeBytes h.msgName ++
  u32ToLeBytes h.msgNameLen ++
  [0, 0, 0, 0] ++
  u64ToLeBytes h.msgIov ++
  u64ToLeBytes h.msgIovLen ++
  u64ToLeBytes h.msgControl ++
  u64ToLeBytes h.msgControlLen ++
  u32ToLeBytes h.msgFlags ++
  [0, 0, 0, 0]

private def u32LeHead? : List UInt8 → Option UInt32
  | b0 :: b1 :: b2 :: b3 :: _ => some (u32OfLeBytes b0 b1 b2 b3)
  | _ => none

private def u64LeHead? : List UInt8 → Option UInt64
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
      some (u64OfLeBytes b0 b1 b2 b3 b4 b5 b6 b7)
  | _ => none

def MsgHdr.ofBytes? (bs : List UInt8) : Option MsgHdr :=
  if bs.length == msghdrSize then
    match u64LeHead? bs, u32LeHead? (bs.drop 8),
          u64LeHead? (bs.drop 16), u64LeHead? (bs.drop 24),
          u64LeHead? (bs.drop 32), u64LeHead? (bs.drop 40),
          u32LeHead? (bs.drop 48) with
    | some msgName, some msgNameLen, some msgIov, some msgIovLen,
      some msgControl, some msgControlLen, some msgFlags =>
        some { msgName, msgNameLen, msgIov, msgIovLen, msgControl, msgControlLen, msgFlags }
    | _, _, _, _, _, _, _ => none
  else
    none

theorem MsgHdr.toBytes_length (h : MsgHdr) : h.toBytes.length = msghdrSize := by
  rfl

theorem MsgHdr.ofBytes_toBytes (h : MsgHdr) : MsgHdr.ofBytes? h.toBytes = some h := by
  cases h with
  | mk msgName msgNameLen msgIov msgIovLen msgControl msgControlLen msgFlags =>
      simp only [MsgHdr.ofBytes?, MsgHdr.toBytes, msghdrSize, u64ToLeBytes, u32ToLeBytes,
        List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        beq_self_eq_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
        u64LeHead?, u32LeHead?, Option.some.injEq, MsgHdr.mk.injEq]
      exact ⟨u64OfLeBytes_toLeBytes msgName, u32OfLeBytes_toLeBytes msgNameLen,
        u64OfLeBytes_toLeBytes msgIov, u64OfLeBytes_toLeBytes msgIovLen,
        u64OfLeBytes_toLeBytes msgControl, u64OfLeBytes_toLeBytes msgControlLen,
        u32OfLeBytes_toLeBytes msgFlags⟩

end IxCC.Sys.Net
