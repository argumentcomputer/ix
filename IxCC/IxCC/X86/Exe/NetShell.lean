import IxCC.X86.Exe.NetCallSpec
import IxCC.X86.Exe.Startup
import IxCC.X86.Exe.Validate
import IxCC.X86.ELF

/-!
# Certified Zero-Libc Seccomp-Confined `NetShell` TCP & UDP Echo Servers (`IxCC.X86.Exe.NetShell`)

Builds standalone, zero-libc Linux x86-64 ELF64 executables for:
1. **Certified TCP Echo Server (`NetKind.tcpEcho`)** using `epoll_create1` / `epoll_ctl` /
   `epoll_wait` + `accept4` + streaming `read`/`write` echo + `shutdown`/`close`.
2. **Certified UDP Echo Server (`NetKind.udpEcho`)** using `epoll_create1` / `epoll_ctl` /
   `epoll_wait` + `recvfrom`/`sendto` datagram echo.

Both executables enforce:
- **Exact startup confinement** before creating any socket:
  `rt_sigaction(SIGPIPE, SIG_IGN, NULL, 8)` → `prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)` →
  `seccomp(SECCOMP_SET_MODE_FILTER, 0, &fprog)` with the **reached-op** classic-BPF filter
  `netSeccompFilter (allowedNetCalls kind) [.inet]` (strictly restricting `socket(2)` to
  `AF_INET` and killing all non-reached syscalls via `SECCOMP_RET_KILL_PROCESS` — e.g., UDP
  echo server strictly denies `listen`, `accept4`, `connect`, `read`, `shutdown`, `openat`).
- **Two RW `PT_LOAD` segments separated by an unmapped 4 KiB MMU guard page (`NetLayout`)**:
  stack + control scratch (`epoll_event` array, peer `sockaddr_in`, `peerLen`) at `dataBase`,
  4 KiB unmapped `guardGap`, then a dedicated 64 KiB I/O buffer segment at `ioBufStart`.
- **Machine-checked static guarantees**:
  - `NetLayout.segmentsOk_of_check`, `NetLayout.default_check`;
  - `netShell_valid_default` (`Shell.Program.valid = true` for both TCP and UDP);
  - `tcpEchoShell_syscall_blocks_confined`, `udpEchoShell_syscall_blocks_confined` (zero stray
    `.syscall` instructions anywhere in the emitted shell);
  - `netShell_syscalls_confined` (every post-confinement syscall is allowed by `netSeccompBpf`);
  - `writeCheckedWith` certifying ELF64 layout (`X86.Exe.writeFor`) and independent x86-64
    instruction decoding (`Shell.check_sound` → `Shell.Valid`).
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.NetShell

open IxCC.Sys
open IxCC.Sys.Net
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.NetCallSpec

/-! ## Server Kinds, Configuration, and Reached-Op Confinement Envelopes -/

/-- Which certified zero-libc network echo server to emit. -/
inductive NetKind where
  | tcpEcho
  | udpEcho
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Configuration for a standalone loopback echo server ELF:
- `port`: IPv4 TCP/UDP port on `127.0.0.1` to bind;
- `maxRequests`: `0` = serve indefinitely; `k > 0` = exit cleanly with status `0` after
  completing `k` echoed TCP connections / UDP datagrams. -/
structure NetServerConfig where
  port : UInt16 := 18080
  maxRequests : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Startup syscalls embedded prior to seccomp confinement. -/
def embeddedStartupNetCalls : List NetCall :=
  [.rtSigaction, .prctl, .seccomp]

/-- Exact minimal reached post-confinement syscalls for each server kind:
- `.tcpEcho`: `socket`, `setsockopt`, `bind`, `listen`, `epoll_create1`, `epoll_ctl`,
  `epoll_wait`, `accept4`, `read`, `write`, `shutdown`, `close`, `exit_group`.
- `.udpEcho`: `socket`, `setsockopt`, `bind`, `epoll_create1`, `epoll_ctl`,
  `epoll_wait`, `recvfrom`, `sendto`, `write`, `close`, `exit_group`
  (strictly excludes `listen`, `accept4`, `connect`, `read`, `shutdown`). -/
def allowedNetCalls : NetKind → List NetCall
  | .tcpEcho =>
      [ .socket, .setsockopt, .bind, .listen,
        .epollCreate1, .epollCtl, .epollWait, .accept4,
        .read, .write, .shutdown, .close, .exitGroup ]
  | .udpEcho =>
      [ .socket, .setsockopt, .bind,
        .epollCreate1, .epollCtl, .epollWait,
        .recvfrom, .sendto, .write, .close, .exitGroup ]

/-- Permitted socket address families for standalone loopback echo servers (`AF_INET` only). -/
def allowedNetDomains : List AddrFamily :=
  [.inet]

/-- All `NetCall` procedures embedded in `netShell kind` (startup + post-confinement). -/
def embeddedAllNetCalls (kind : NetKind) : List NetCall :=
  embeddedStartupNetCalls ++ allowedNetCalls kind

/-- Every post-confinement syscall in `allowedNetCalls kind` (with `AF_INET` and the server's
`SOCK_STREAM | SOCK_CLOEXEC` or `SOCK_DGRAM | SOCK_CLOEXEC` type for `socket`) is permitted by
`netSeccompBpf (allowedNetCalls kind) allowedNetDomains`. -/
theorem netShell_syscalls_confined (kind : NetKind) {c : NetCall}
    (hc : c ∈ allowedNetCalls kind) :
    evalNetSeccomp (netSeccompBpf (allowedNetCalls kind) allowedNetDomains)
      { arch := auditArchX8664
        nr := (netSpec c).nr
        arg0Lo := if c == .socket then AddrFamily.inet.toNat else 0
        arg0Hi := 0
        arg1Lo := if c == .socket then
          (match kind with
           | .tcpEcho => SockFlags.streamCloexec
           | .udpEcho => SockFlags.dgramCloexec)
          else 0
        arg1Hi := 0 } = some seccompRetAllow := by
  rw [netSeccompBpf_sound]
  apply ite_eq_left_iff.mpr
  intro hneg
  apply False.elim
  apply hneg
  by_cases hs : c = .socket
  · subst hs
    cases kind with
    | tcpEcho =>
        exact ⟨rfl, .inr ⟨hc, rfl, rfl, ⟨.inet, by simp [allowedNetDomains], by dsimp; decide⟩,
          ⟨rfl, .inl (by dsimp; decide)⟩, rfl, rfl⟩⟩
    | udpEcho =>
        exact ⟨rfl, .inr ⟨hc, rfl, rfl, ⟨.inet, by simp [allowedNetDomains], by dsimp; decide⟩,
          ⟨rfl, .inr (by dsimp; decide)⟩, rfl, rfl⟩⟩
  · exact ⟨rfl, .inl ⟨c, hc, hs, rfl⟩⟩

/-! ## Memory Layout with Unmapped 4 KiB Guard Page -/

/-- Maximum number of `struct epoll_event` entries per `epoll_wait` batch. -/
def maxEpollBatch : Nat := 16

/-- Memory layout for a certified standalone network echo server:
- RW stack + control scratch segment at `dataBase` (`stackSize`, default 64 KiB);
- Unmapped 4 KiB MMU guard page (`guardGap`);
- Dedicated RW network payload I/O buffer segment (`ioBufSize`, default 64 KiB). -/
structure NetLayout where
  stackSize : Nat := 65536
  ioBufSize : Nat := 65536
  deriving BEq, DecidableEq, Repr, Inhabited

namespace NetLayout

/-- Top 512 bytes of the stack segment reserved for control structures:
- `+0..12`:   `struct epoll_event` registration record
- `+16..208`: `struct epoll_event events[16]` wait array (`16 * 12 = 192` bytes)
- `+208..224`: `struct sockaddr_in peerAddr` (16 bytes)
- `+224..228`: `u32 peerLen` (4 bytes). -/
def scratchReserve : Nat := 512

def stackArea (L : NetLayout) : Nat := pageAlign L.stackSize
def ioBufArea (L : NetLayout) : Nat := pageAlign L.ioBufSize

def scratchBase (L : NetLayout) : Nat := dataBase + L.stackArea - scratchReserve
def shellTop (L : NetLayout) : Nat := L.scratchBase
def epollRegAddr (L : NetLayout) : Nat := L.scratchBase
def epollWaitBufAddr (L : NetLayout) : Nat := L.scratchBase + 16
def peerAddrAddr (L : NetLayout) : Nat := L.scratchBase + 208
def peerLenAddr (L : NetLayout) : Nat := L.scratchBase + 224

/-- Start address of the dedicated network payload I/O buffer (separated by `guardGap`). -/
def ioBufStart (L : NetLayout) : Nat := dataBase + L.stackArea + guardGap

/-- The two zero-filled RW `PT_LOAD` segments separated by an unmapped 4 KiB guard page. -/
def segments (L : NetLayout) : List (Nat × Nat) :=
  [(dataBase, L.stackArea), (L.ioBufStart, L.ioBufArea)]

/-- Accepted layouts: stack ≥ 8 KiB (16-aligned), I/O buffer ≥ 4 KiB and ≤ 16 MiB,
total footprint ≤ `maxDataBytes`. -/
def check (L : NetLayout) : Bool :=
  L.stackSize % 16 == 0 && decide (8192 ≤ L.stackSize) &&
    decide (4096 ≤ L.ioBufSize) && decide (L.ioBufSize ≤ 16 * 2 ^ 20) &&
    decide (L.stackArea + guardGap + L.ioBufArea ≤ maxDataBytes)

theorem segmentsOk_of_check (L : NetLayout) (hL : L.check = true) :
    segmentsOk L.segments = true := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hL
  obtain ⟨⟨⟨⟨_, hs⟩, hb⟩, _⟩, hmax⟩ := hL
  have hd : dataBase = 268435456 := rfl
  have hg : guardGap = 4096 := rfl
  have hmd : maxDataBytes = 2 ^ 40 := rfl
  have hsa_pos : 0 < L.stackArea := by simp only [stackArea, pageAlign]; omega
  have hba_pos : 0 < L.ioBufArea := by simp only [ioBufArea, pageAlign]; omega
  have hsa_mod : L.stackArea % 0x1000 = 0 := by simp only [stackArea, pageAlign]; omega
  simp only [segments, segmentsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ioBufStart]
  refine ⟨⟨⟨by omega, hsa_pos⟩, by omega⟩, ⟨by omega, hba_pos⟩, by omega⟩

theorem default_check : ({} : NetLayout).check = true := by decide

end NetLayout

/-! ## Read-Only Data (Seccomp Filter, `sock_fprog`, `sockaddr_in`, Diagnostics) -/

def readyText : String := "READY\n"

def netErrorText : NetKind → String
  | .tcpEcho => "ixcc-net-tcp: network error\n"
  | .udpEcho => "ixcc-net-udp: network error\n"

def netConfineErrorText : String :=
  "ixcc-net: seccomp confinement failed\n"

/-- Read-only shell data placed at absolute virtual address `addr`:
1. Generated classic-BPF seccomp filter (`netSeccompFilter (allowedNetCalls kind) [.inet]`);
2. `struct sock_fprog` (16 bytes);
3. 32-byte `Startup.sigIgnActionBytes` (`SIGPIPE` → `SIG_IGN`);
4. 16-byte `struct sockaddr_in` for `127.0.0.1:cfg.port`;
5. 8-byte `setsockopt` integer option value (`le32 1 ++ 4 zero pad bytes`);
6. `"READY\n"` readiness line (6 bytes);
7. `netErrorText kind`;
8. `netConfineErrorText`. -/
def netDataBytes (kind : NetKind) (cfg : NetServerConfig) (addr : Nat) : ByteArray :=
  let filt := netSeccompFilter (allowedNetCalls kind) allowedNetDomains
  let filtLen := (netSeccompBpf (allowedNetCalls kind) allowedNetDomains).length
  let saBytes := (SockAddrIn.loopback cfg.port).toBytes
  let one32Bytes := le32 1 ++ [0, 0, 0, 0]
  let readyBytes := readyText.toUTF8.data.toList
  let errMsg := (netErrorText kind).toUTF8.data.toList
  let confMsg := netConfineErrorText.toUTF8.data.toList
  ⟨(filt ++ le16 filtLen ++ List.replicate 6 (0 : UInt8) ++ le64 addr ++
    Startup.sigIgnActionBytes ++ saBytes ++ one32Bytes ++
    readyBytes ++ errMsg ++ confMsg).toArray⟩

def netFprogAddr (kind : NetKind) (addr : Nat) : Nat :=
  addr + 8 * (netSeccompBpf (allowedNetCalls kind) allowedNetDomains).length

def netSigIgnAddr (kind : NetKind) (addr : Nat) : Nat :=
  netFprogAddr kind addr + 16

def netSockAddrAt (kind : NetKind) (addr : Nat) : Nat :=
  netSigIgnAddr kind addr + Startup.sigIgnActionBytes.length

def netOne32Addr (kind : NetKind) (addr : Nat) : Nat :=
  netSockAddrAt kind addr + sockaddrInSize

def netReadyAt (kind : NetKind) (addr : Nat) : Nat × Nat :=
  (netOne32Addr kind addr + 8, readyText.utf8ByteSize)

def netErrorAt (kind : NetKind) (addr : Nat) : Nat × Nat :=
  let (rAddr, rLen) := netReadyAt kind addr
  (rAddr + rLen, (netErrorText kind).utf8ByteSize)

def netConfineErrorAt (kind : NetKind) (addr : Nat) : Nat × Nat :=
  let (eAddr, eLen) := netErrorAt kind addr
  (eAddr + eLen, netConfineErrorText.utf8ByteSize)

/-! ## Typed x86-64 Builders & Public Core Stub Sequences (for `ByteEval` Verification) -/

section Builders

private def ins (i : X86.Instr) : Shell.Instr := .instr i
private def movI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def movR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.mov .w64 d (.reg s))
private def at_ (b : GPR) (disp : Nat := 0) : MemAddr :=
  { base := some b, index := none, scale := .one, displacement := UInt32.ofNat disp }
private def ld32 (d : GPR) (a : MemAddr) : Shell.Instr := ins (X86.Instr.load .w32 d a)
private def st (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w64 a s)
private def st32 (a : MemAddr) (s : GPR) : Shell.Instr := ins (X86.Instr.store .w32 a s)
private def subI (r : GPR) (v : Nat) : Shell.Instr :=
  ins (X86.Instr.alu .sub .w64 r (.imm (UInt32.ofNat v)))
private def addR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.alu .add .w64 d (.reg s))
private def subR (d s : GPR) : Shell.Instr :=
  ins (X86.Instr.alu .sub .w64 d (.reg s))
private def callBlk (b : Nat) : Shell.Instr := ins (.call (UInt32.ofNat b))
private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def cmpR (r s : GPR) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .reg s }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def ifNonzero (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne
    (UInt32.ofNat t) (UInt32.ofNat f)
private def jump (b : Nat) : Terminator := .jump (UInt32.ofNat b)
private def blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block :=
  { instructions := is, terminator := t }

/-- Linux x86-64 `-EINTR` (`-4`) as a 64-bit unsigned word. -/
private def negEintr : Nat := 2 ^ 64 - 4
/-- Linux x86-64 `-1` (infinite timeout for `epoll_wait`) as a 64-bit unsigned word. -/
private def negOneWord : Nat := 2 ^ 64 - 1

end Builders

/-- Public instruction array populating Linux x86-64's packed 12-byte `struct epoll_event`
at `[r10 + 0..12)` with `events := EPOLLIN (1)` (`u32` at `+0`) and `data := r12` (`u64` at `+4`).
Verified at the real x86-64 `ByteEval` machine-code level in `IxCC.X86.Exe.Net.Proof`. -/
def epollEventInitInstrs : Array Shell.Instr :=
  #[movI .rax 1, st32 (at_ .r10 0) .rax, st (at_ .r10 4) .r12]

/-- Public instruction array advancing the TCP echo write cursor (`rbp += rax; rbx -= rax`).
Verified at the real x86-64 `ByteEval` machine-code level in `IxCC.X86.Exe.Net.Proof`. -/
def writeAdvInstrs : Array Shell.Instr :=
  #[addR .rbp .rax, subR .rbx .rax]

/-- Public instruction array resetting `*(u32*)r10 := 16` (`sizeof(struct sockaddr_in)`) before
UDP `recvfrom(2)`. Verified at the real x86-64 `ByteEval` machine-code level in
`IxCC.X86.Exe.Net.Proof`. -/
def peerLenResetInstrs : Array Shell.Instr :=
  #[movI .rax sockaddrInSize, st32 (at_ .r10 0) .rax]

/-! ## Certified TCP Echo Server Shell (`tcpEchoShell`) -/

namespace TcpB
def start := 0
def prctl := 1
def seccomp := 2
def mkSocket := 3
def setReuse := 4
def doBind := 5
def doListen := 6
def mkEpoll := 7
def epollPrep := 8
def epollAdd := 9
def writeReadyInit := 10
def writeReadyLoop := 11
def writeReadySys := 12
def writeReadyNeg := 13
def writeReadyZero := 14
def writeReadyCheck := 15
def writeReadyAdv := 16
def waitLoop := 17
def waitNeg := 18
def doAccept := 19
def acceptNeg := 20
def acceptOk := 21
def readLoop := 22
def readNeg := 23
def readZero := 24
def readCheck := 25
def writeInit := 26
def writeLoop := 27
def writeSys := 28
def writeNeg := 29
def writeZero := 30
def writeCheck := 31
def writeAdv := 32
def closeConn := 33
def checkLimit := 34
def decLimit := 35
def cleanExit := 36
def failNet := 37
def failConfine := 38
def reportLoop := 39
def reportSys := 40
def reportNeg := 41
def reportZero := 42
def reportCheck := 43
def reportAdv := 44
def reportExit := 45
-- CallSpec-generated syscall procedure blocks (46..61)
def sysRtSigaction := 46
def sysPrctl := 47
def sysSeccomp := 48
def sysSocket := 49
def sysSetsockopt := 50
def sysBind := 51
def sysListen := 52
def sysEpollCreate1 := 53
def sysEpollCtl := 54
def sysEpollWait := 55
def sysAccept4 := 56
def sysRead := 57
def sysWrite := 58
def sysShutdown := 59
def sysClose := 60
def sysExit := 61
end TcpB

/-- **Certified Zero-Libc TCP Echo Server Shell (`tcpEchoShell`)**:
1. Switches stack to `L.shellTop`, installs `SIGPIPE = SIG_IGN`, `PR_SET_NO_NEW_PRIVS`, and
   the reached-op `netSeccompFilter (allowedNetCalls .tcpEcho) [.inet]` filter;
2. Creates an `AF_INET` `SOCK_STREAM | SOCK_CLOEXEC` socket, sets `SO_REUSEADDR = 1`, binds
   `127.0.0.1:cfg.port`, listens, registers `listenFd` with `epoll_create1`/`epoll_ctl`;
3. Prints `"READY\n"` on `stdout`;
4. Runs the `epoll_wait` event loop: accepts each connection via `accept4(..., SOCK_CLOEXEC)`,
   echoes all received bytes until EOF (handling short reads/writes and `-EINTR`, guarding
   overrun), performs `shutdown(SHUT_RDWR)` + `close(connFd)`, and exits cleanly (`0`) once
   `cfg.maxRequests` connections have been served (or runs indefinitely when `maxRequests = 0`). -/
def tcpEchoShell (cfg : NetServerConfig) (L : NetLayout) (dataAddr : Nat) : Shell.Program :=
  let fprog := netFprogAddr .tcpEcho dataAddr
  let sigIgn := netSigIgnAddr .tcpEcho dataAddr
  let sockAddr := netSockAddrAt .tcpEcho dataAddr
  let one32 := netOne32Addr .tcpEcho dataAddr
  let (readyAddr, readyLen) := netReadyAt .tcpEcho dataAddr
  let (errAddr, errLen) := netErrorAt .tcpEcho dataAddr
  let (confAddr, confLen) := netConfineErrorAt .tcpEcho dataAddr
  { blocks := #[
      -- 0 start: switch to shell stack, init request counter r13, ignore SIGPIPE
      blk #[movI .rsp L.shellTop, movI .r13 cfg.maxRequests,
            movI .rdi 13, movI .rsi sigIgn, movI .rdx 0, movI .rcx 8,
            callBlk TcpB.sysRtSigaction]
        (ifNonzero .rax TcpB.failConfine TcpB.prctl),
      -- 1 prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
      blk #[movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .rcx 0, movI .r8 0,
            callBlk TcpB.sysPrctl]
        (ifNonzero .rax TcpB.failConfine TcpB.seccomp),
      -- 2 seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog)
      blk #[movI .rdi 1, movI .rsi 0, movI .rdx fprog, callBlk TcpB.sysSeccomp]
        (ifNonzero .rax TcpB.failConfine TcpB.mkSocket),
      -- 3 mkSocket: socket(AF_INET=2, SOCK_STREAM|SOCK_CLOEXEC, 0) -> r12
      blk #[movI .rdi AddrFamily.inet.toNat, movI .rsi SockFlags.streamCloexec, movI .rdx 0,
            callBlk TcpB.sysSocket]
        (cmpI .rax 0 .signedLt TcpB.failNet TcpB.setReuse),
      -- 4 setReuse: r12 := listenFd; setsockopt(r12, SOL_SOCKET, SO_REUSEADDR, &one32, 4)
      blk #[movR .r12 .rax,
            movR .rdi .r12, movI .rsi SockOpt.solSocket, movI .rdx SockOpt.soReuseAddr,
            movI .rcx one32, movI .r8 4, callBlk TcpB.sysSetsockopt]
        (cmpI .rax 0 .signedLt TcpB.failNet TcpB.doBind),
      -- 5 doBind: bind(r12, &sockaddr_in, 16)
      blk #[movR .rdi .r12, movI .rsi sockAddr, movI .rdx sockaddrInSize, callBlk TcpB.sysBind]
        (cmpI .rax 0 .signedLt TcpB.failNet TcpB.doListen),
      -- 6 doListen: listen(r12, 16)
      blk #[movR .rdi .r12, movI .rsi 16, callBlk TcpB.sysListen]
        (cmpI .rax 0 .signedLt TcpB.failNet TcpB.mkEpoll),
      -- 7 mkEpoll: epoll_create1(EPOLL_CLOEXEC) -> r14
      blk #[movI .rdi EpollConst.cloexec, callBlk TcpB.sysEpollCreate1]
        (cmpI .rax 0 .signedLt TcpB.failNet TcpB.epollPrep),
      -- 8 epollPrep: r14 := epfd; r10 := epollRegAddr; populate packed 12B epoll_event
      blk (#[movR .r14 .rax, movI .r10 L.epollRegAddr] ++ epollEventInitInstrs)
        (jump TcpB.epollAdd),
      -- 9 epollAdd: epoll_ctl(r14, EPOLL_CTL_ADD, r12, epollRegAddr)
      blk #[movR .rdi .r14, movI .rsi EpollConst.ctlAdd, movR .rdx .r12,
            movI .rcx L.epollRegAddr, callBlk TcpB.sysEpollCtl]
        (cmpI .rax 0 .signedLt TcpB.failNet TcpB.writeReadyInit),
      -- 10 writeReadyInit: rbp := readyAddr, rbx := readyLen
      blk #[movI .rbp readyAddr, movI .rbx readyLen] (jump TcpB.writeReadyLoop),
      -- 11 writeReadyLoop: drain "READY\n" to stdout (fd 1)
      blk #[] (cmpI .rbx 0 .eq TcpB.waitLoop TcpB.writeReadySys),
      -- 12 writeReadySys: write(1, rbp, rbx)
      blk #[movI .rdi 1, movR .rsi .rbp, movR .rdx .rbx, callBlk TcpB.sysWrite]
        (cmpI .rax 0 .signedLt TcpB.writeReadyNeg TcpB.writeReadyZero),
      -- 13 writeReadyNeg: retry on -EINTR, else failNet
      blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq TcpB.writeReadyLoop TcpB.failNet),
      -- 14 writeReadyZero: zero-byte write -> failNet
      blk #[] (cmpI .rax 0 .eq TcpB.failNet TcpB.writeReadyCheck),
      -- 15 writeReadyCheck: guard kernel overrun rax > rbx
      blk #[] (cmpR .rax .rbx .unsignedGt TcpB.failNet TcpB.writeReadyAdv),
      -- 16 writeReadyAdv: advance cursor (ByteEval-verified block!)
      blk writeAdvInstrs (jump TcpB.writeReadyLoop),
      -- 17 waitLoop: epoll_wait(r14, epollWaitBufAddr, maxEpollBatch, -1)
      blk #[movR .rdi .r14, movI .rsi L.epollWaitBufAddr, movI .rdx maxEpollBatch,
            movI .rcx negOneWord, callBlk TcpB.sysEpollWait]
        (cmpI .rax 0 .signedLt TcpB.waitNeg TcpB.doAccept),
      -- 18 waitNeg: retry on -EINTR, else failNet
      blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq TcpB.waitLoop TcpB.failNet),
      -- 19 doAccept: accept4(r12, NULL, NULL, SOCK_CLOEXEC)
      blk #[movR .rdi .r12, movI .rsi 0, movI .rdx 0, movI .rcx SockFlags.cloexec,
            callBlk TcpB.sysAccept4]
        (cmpI .rax 0 .signedLt TcpB.acceptNeg TcpB.acceptOk),
      -- 20 acceptNeg: retry on -EINTR, else back to waitLoop
      blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq TcpB.doAccept TcpB.waitLoop),
      -- 21 acceptOk: r15 := connFd
      blk #[movR .r15 .rax] (jump TcpB.readLoop),
      -- 22 readLoop: read(r15, ioBufStart, ioBufSize)
      blk #[movR .rdi .r15, movI .rsi L.ioBufStart, movI .rdx L.ioBufSize,
            callBlk TcpB.sysRead]
        (cmpI .rax 0 .signedLt TcpB.readNeg TcpB.readZero),
      -- 23 readNeg: retry on -EINTR, else close connection
      blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq TcpB.readLoop TcpB.closeConn),
      -- 24 readZero: 0 -> EOF
      blk #[] (cmpI .rax 0 .eq TcpB.closeConn TcpB.readCheck),
      -- 25 readCheck: guard kernel overrun rax > ioBufSize
      blk #[movI .rcx L.ioBufSize] (cmpR .rax .rcx .unsignedGt TcpB.closeConn TcpB.writeInit),
      -- 26 writeInit: rbp := ioBufStart, rbx := n
      blk #[movI .rbp L.ioBufStart, movR .rbx .rax] (jump TcpB.writeLoop),
      -- 27 writeLoop: drain rbx bytes from rbp back to connFd (r15)
      blk #[] (cmpI .rbx 0 .eq TcpB.readLoop TcpB.writeSys),
      -- 28 writeSys: write(r15, rbp, rbx)
      blk #[movR .rdi .r15, movR .rsi .rbp, movR .rdx .rbx, callBlk TcpB.sysWrite]
        (cmpI .rax 0 .signedLt TcpB.writeNeg TcpB.writeZero),
      -- 29 writeNeg: retry on -EINTR, else close connection
      blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq TcpB.writeLoop TcpB.closeConn),
      -- 30 writeZero: zero-byte write -> close connection
      blk #[] (cmpI .rax 0 .eq TcpB.closeConn TcpB.writeCheck),
      -- 31 writeCheck: guard overrun rax > rbx
      blk #[] (cmpR .rax .rbx .unsignedGt TcpB.closeConn TcpB.writeAdv),
      -- 32 writeAdv: advance cursor (ByteEval-verified block!)
      blk writeAdvInstrs (jump TcpB.writeLoop),
      -- 33 closeConn: shutdown(r15, SHUT_RDWR) + close(r15)
      blk #[movR .rdi .r15, movI .rsi ShutdownHow.rdwr.toNat, callBlk TcpB.sysShutdown,
            movR .rdi .r15, callBlk TcpB.sysClose]
        (jump TcpB.checkLimit),
      -- 34 checkLimit: if r13 == 0 (infinite) -> waitLoop, else decLimit
      blk #[] (cmpI .r13 0 .eq TcpB.waitLoop TcpB.decLimit),
      -- 35 decLimit: r13 -= 1; if 0 -> cleanExit else waitLoop
      blk #[subI .r13 1] (cmpI .r13 0 .eq TcpB.cleanExit TcpB.waitLoop),
      -- 36 cleanExit: close(epfd), close(listenFd), exit_group(0)
      blk #[movR .rdi .r14, callBlk TcpB.sysClose,
            movR .rdi .r12, callBlk TcpB.sysClose,
            movI .rdi 0]
        (jump TcpB.sysExit),
      -- 37 failNet: write error to stderr, exit 1
      blk #[movI .rbp errAddr, movI .rbx errLen, movI .r15 1] (jump TcpB.reportLoop),
      -- 38 failConfine: write confinement error to stderr, exit 75
      blk #[movI .rbp confAddr, movI .rbx confLen, movI .r15 75] (jump TcpB.reportLoop),
      -- 39 reportLoop
      blk #[] (cmpI .rbx 0 .eq TcpB.reportExit TcpB.reportSys),
      -- 40 reportSys
      blk #[movI .rdi 2, movR .rsi .rbp, movR .rdx .rbx, callBlk TcpB.sysWrite]
        (cmpI .rax 0 .signedLt TcpB.reportNeg TcpB.reportZero),
      -- 41 reportNeg: retry on -EINTR, else reportExit
      blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq TcpB.reportLoop TcpB.reportExit),
      -- 42 reportZero: zero-byte write -> reportExit
      blk #[] (cmpI .rax 0 .eq TcpB.reportExit TcpB.reportCheck),
      -- 43 reportCheck
      blk #[] (cmpR .rax .rbx .unsignedGt TcpB.reportExit TcpB.reportAdv),
      -- 44 reportAdv
      blk writeAdvInstrs (jump TcpB.reportLoop),
      -- 45 reportExit
      blk #[movR .rdi .r15] (jump TcpB.sysExit),
      -- 46..61: NetCallSpec-generated syscall procedure blocks
      (netSpec .rtSigaction).emitBlock,
      (netSpec .prctl).emitBlock,
      (netSpec .seccomp).emitBlock,
      (netSpec .socket).emitBlock,
      (netSpec .setsockopt).emitBlock,
      (netSpec .bind).emitBlock,
      (netSpec .listen).emitBlock,
      (netSpec .epollCreate1).emitBlock,
      (netSpec .epollCtl).emitBlock,
      (netSpec .epollWait).emitBlock,
      (netSpec .accept4).emitBlock,
      (netSpec .read).emitBlock,
      (netSpec .write).emitBlock,
      (netSpec .shutdown).emitBlock,
      (netSpec .close).emitBlock,
      (netSpec .exitGroup).emitBlock TcpB.sysExit
    ] }

/-! ## Certified UDP Echo Server Shell (`udpEchoShell`) -/

namespace UdpB
def start := 0
def prctl := 1
def seccomp := 2
def mkSocket := 3
def setReuse := 4
def doBind := 5
def mkEpoll := 6
def epollPrep := 7
def epollAdd := 8
def writeReadyInit := 9
def writeReadyLoop := 10
def writeReadySys := 11
def writeReadyNeg := 12
def writeReadyZero := 13
def writeReadyCheck := 14
def writeReadyAdv := 15
def waitLoop := 16
def waitNeg := 17
def resetPeerLen := 18
def doRecv := 19
def recvNeg := 20
def recvCheck := 21
def prepSend := 22
def doSend := 23
def sendNeg := 24
def checkLimit := 25
def decLimit := 26
def cleanExit := 27
def failNet := 28
def failConfine := 29
def reportLoop := 30
def reportSys := 31
def reportNeg := 32
def reportZero := 33
def reportCheck := 34
def reportAdv := 35
def reportExit := 36
-- CallSpec-generated syscall procedure blocks (37..50)
def sysRtSigaction := 37
def sysPrctl := 38
def sysSeccomp := 39
def sysSocket := 40
def sysSetsockopt := 41
def sysBind := 42
def sysEpollCreate1 := 43
def sysEpollCtl := 44
def sysEpollWait := 45
def sysRecvfrom := 46
def sysSendto := 47
def sysWrite := 48
def sysClose := 49
def sysExit := 50
end UdpB

/-- **Certified Zero-Libc UDP Echo Server Shell (`udpEchoShell`)**:
1. Switches stack to `L.shellTop`, installs `SIGPIPE = SIG_IGN`, `PR_SET_NO_NEW_PRIVS`, and
   the minimal reached-op `netSeccompFilter (allowedNetCalls .udpEcho) [.inet]` filter
   (strictly excluding `listen`, `accept4`, `connect`, `read`, `shutdown`);
2. Creates an `AF_INET` `SOCK_DGRAM | SOCK_CLOEXEC` socket, sets `SO_REUSEADDR = 1`, binds
   `127.0.0.1:cfg.port`, registers `sockFd` with `epoll_create1`/`epoll_ctl`;
3. Prints `"READY\n"` on `stdout`;
4. Runs the `epoll_wait` event loop: resets `peerLen := 16`, calls `recvfrom`, checks bounds
   (`0 ≤ n ≤ L.ioBufSize` and `peerLen ≤ 16`), echoes the exact datagram back to `peerAddr` via
   `sendto`, and exits cleanly (`0`) once `cfg.maxRequests` datagrams have been echoed (or runs
   indefinitely when `maxRequests = 0`). -/
def udpEchoShell (cfg : NetServerConfig) (L : NetLayout) (dataAddr : Nat) : Shell.Program :=
  let fprog := netFprogAddr .udpEcho dataAddr
  let sigIgn := netSigIgnAddr .udpEcho dataAddr
  let sockAddr := netSockAddrAt .udpEcho dataAddr
  let one32 := netOne32Addr .udpEcho dataAddr
  let (readyAddr, readyLen) := netReadyAt .udpEcho dataAddr
  let (errAddr, errLen) := netErrorAt .udpEcho dataAddr
  let (confAddr, confLen) := netConfineErrorAt .udpEcho dataAddr
  { blocks := #[
      -- 0 start: switch stack, init request counter r13, ignore SIGPIPE
      blk #[movI .rsp L.shellTop, movI .r13 cfg.maxRequests,
            movI .rdi 13, movI .rsi sigIgn, movI .rdx 0, movI .rcx 8,
            callBlk UdpB.sysRtSigaction]
        (ifNonzero .rax UdpB.failConfine UdpB.prctl),
      -- 1 prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)
      blk #[movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .rcx 0, movI .r8 0,
            callBlk UdpB.sysPrctl]
        (ifNonzero .rax UdpB.failConfine UdpB.seccomp),
      -- 2 seccomp(SECCOMP_SET_MODE_FILTER, 0, fprog)
      blk #[movI .rdi 1, movI .rsi 0, movI .rdx fprog, callBlk UdpB.sysSeccomp]
        (ifNonzero .rax UdpB.failConfine UdpB.mkSocket),
      -- 3 mkSocket: socket(AF_INET=2, SOCK_DGRAM|SOCK_CLOEXEC, 0) -> r12
      blk #[movI .rdi AddrFamily.inet.toNat, movI .rsi SockFlags.dgramCloexec, movI .rdx 0,
            callBlk UdpB.sysSocket]
        (cmpI .rax 0 .signedLt UdpB.failNet UdpB.setReuse),
      -- 4 setReuse: r12 := sockFd; setsockopt(r12, SOL_SOCKET, SO_REUSEADDR, &one32, 4)
      blk #[movR .r12 .rax,
            movR .rdi .r12, movI .rsi SockOpt.solSocket, movI .rdx SockOpt.soReuseAddr,
            movI .rcx one32, movI .r8 4, callBlk UdpB.sysSetsockopt]
        (cmpI .rax 0 .signedLt UdpB.failNet UdpB.doBind),
      -- 5 doBind: bind(r12, &sockaddr_in, 16)
      blk #[movR .rdi .r12, movI .rsi sockAddr, movI .rdx sockaddrInSize, callBlk UdpB.sysBind]
        (cmpI .rax 0 .signedLt UdpB.failNet UdpB.mkEpoll),
      -- 6 mkEpoll: epoll_create1(EPOLL_CLOEXEC) -> r14
      blk #[movI .rdi EpollConst.cloexec, callBlk UdpB.sysEpollCreate1]
        (cmpI .rax 0 .signedLt UdpB.failNet UdpB.epollPrep),
      -- 7 epollPrep: r14 := epfd; r10 := epollRegAddr; populate packed 12B epoll_event
      blk (#[movR .r14 .rax, movI .r10 L.epollRegAddr] ++ epollEventInitInstrs)
        (jump UdpB.epollAdd),
      -- 8 epollAdd: epoll_ctl(r14, EPOLL_CTL_ADD, r12, epollRegAddr)
      blk #[movR .rdi .r14, movI .rsi EpollConst.ctlAdd, movR .rdx .r12,
            movI .rcx L.epollRegAddr, callBlk UdpB.sysEpollCtl]
        (cmpI .rax 0 .signedLt UdpB.failNet UdpB.writeReadyInit),
      -- 9 writeReadyInit: rbp := readyAddr, rbx := readyLen
      blk #[movI .rbp readyAddr, movI .rbx readyLen] (jump UdpB.writeReadyLoop),
      -- 10 writeReadyLoop: drain "READY\n" to stdout (fd 1)
      blk #[] (cmpI .rbx 0 .eq UdpB.waitLoop UdpB.writeReadySys),
      -- 11 writeReadySys: write(1, rbp, rbx)
      blk #[movI .rdi 1, movR .rsi .rbp, movR .rdx .rbx, callBlk UdpB.sysWrite]
        (cmpI .rax 0 .signedLt UdpB.writeReadyNeg UdpB.writeReadyZero),
      -- 12 writeReadyNeg: retry on -EINTR, else failNet
      blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq UdpB.writeReadyLoop UdpB.failNet),
      -- 13 writeReadyZero: zero-byte write -> failNet
      blk #[] (cmpI .rax 0 .eq UdpB.failNet UdpB.writeReadyCheck),
      -- 14 writeReadyCheck: guard kernel overrun rax > rbx
      blk #[] (cmpR .rax .rbx .unsignedGt UdpB.failNet UdpB.writeReadyAdv),
      -- 15 writeReadyAdv: advance cursor (ByteEval-verified block!)
      blk writeAdvInstrs (jump UdpB.writeReadyLoop),
      -- 16 waitLoop: epoll_wait(r14, epollWaitBufAddr, maxEpollBatch, -1)
      blk #[movR .rdi .r14, movI .rsi L.epollWaitBufAddr, movI .rdx maxEpollBatch,
            movI .rcx negOneWord, callBlk UdpB.sysEpollWait]
        (cmpI .rax 0 .signedLt UdpB.waitNeg UdpB.resetPeerLen),
      -- 17 waitNeg: retry on -EINTR, else failNet
      blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq UdpB.waitLoop UdpB.failNet),
      -- 18 resetPeerLen: r10 := peerLenAddr; *(u32*)r10 := 16 (ByteEval-verified block!)
      blk (#[movI .r10 L.peerLenAddr] ++ peerLenResetInstrs) (jump UdpB.doRecv),
      -- 19 doRecv: recvfrom(r12, ioBufStart, ioBufSize, 0, peerAddrAddr, peerLenAddr)
      blk #[movR .rdi .r12, movI .rsi L.ioBufStart, movI .rdx L.ioBufSize,
            movI .rcx 0, movI .r8 L.peerAddrAddr, movI .r9 L.peerLenAddr,
            callBlk UdpB.sysRecvfrom]
        (cmpI .rax 0 .signedLt UdpB.recvNeg UdpB.recvCheck),
      -- 20 recvNeg: retry on -EINTR, else back to waitLoop
      blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq UdpB.resetPeerLen UdpB.waitLoop),
      -- 21 recvCheck: guard kernel overrun rax > ioBufSize
      blk #[movI .rcx L.ioBufSize] (cmpR .rax .rcx .unsignedGt UdpB.waitLoop UdpB.prepSend),
      -- 22 prepSend: r15 := n; rbx := *(u32*)peerLenAddr; require rbx <= 16
      blk #[movR .r15 .rax, movI .r10 L.peerLenAddr, ld32 .rbx (at_ .r10 0)]
        (cmpI .rbx sockaddrInSize .unsignedGt UdpB.waitLoop UdpB.doSend),
      -- 23 doSend: sendto(r12, ioBufStart, r15, 0, peerAddrAddr, rbx)
      blk #[movR .rdi .r12, movI .rsi L.ioBufStart, movR .rdx .r15,
            movI .rcx 0, movI .r8 L.peerAddrAddr, movR .r9 .rbx,
            callBlk UdpB.sysSendto]
        (cmpI .rax 0 .signedLt UdpB.sendNeg UdpB.checkLimit),
      -- 24 sendNeg: retry on -EINTR, else checkLimit
      blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq UdpB.doSend UdpB.checkLimit),
      -- 25 checkLimit: if r13 == 0 (infinite) -> waitLoop, else decLimit
      blk #[] (cmpI .r13 0 .eq UdpB.waitLoop UdpB.decLimit),
      -- 26 decLimit: r13 -= 1; if 0 -> cleanExit else waitLoop
      blk #[subI .r13 1] (cmpI .r13 0 .eq UdpB.cleanExit UdpB.waitLoop),
      -- 27 cleanExit: close(epfd), close(sockFd), exit_group(0)
      blk #[movR .rdi .r14, callBlk UdpB.sysClose,
            movR .rdi .r12, callBlk UdpB.sysClose,
            movI .rdi 0]
        (jump UdpB.sysExit),
      -- 28 failNet
      blk #[movI .rbp errAddr, movI .rbx errLen, movI .r15 1] (jump UdpB.reportLoop),
      -- 29 failConfine
      blk #[movI .rbp confAddr, movI .rbx confLen, movI .r15 75] (jump UdpB.reportLoop),
      -- 30 reportLoop
      blk #[] (cmpI .rbx 0 .eq UdpB.reportExit UdpB.reportSys),
      -- 31 reportSys
      blk #[movI .rdi 2, movR .rsi .rbp, movR .rdx .rbx, callBlk UdpB.sysWrite]
        (cmpI .rax 0 .signedLt UdpB.reportNeg UdpB.reportZero),
      -- 32 reportNeg: retry on -EINTR, else reportExit
      blk #[movI .rcx negEintr] (cmpR .rax .rcx .eq UdpB.reportLoop UdpB.reportExit),
      -- 33 reportZero: zero-byte write -> reportExit
      blk #[] (cmpI .rax 0 .eq UdpB.reportExit UdpB.reportCheck),
      -- 34 reportCheck
      blk #[] (cmpR .rax .rbx .unsignedGt UdpB.reportExit UdpB.reportAdv),
      -- 35 reportAdv
      blk writeAdvInstrs (jump UdpB.reportLoop),
      -- 36 reportExit
      blk #[movR .rdi .r15] (jump UdpB.sysExit),
      -- 37..50: NetCallSpec-generated syscall procedure blocks
      (netSpec .rtSigaction).emitBlock,
      (netSpec .prctl).emitBlock,
      (netSpec .seccomp).emitBlock,
      (netSpec .socket).emitBlock,
      (netSpec .setsockopt).emitBlock,
      (netSpec .bind).emitBlock,
      (netSpec .epollCreate1).emitBlock,
      (netSpec .epollCtl).emitBlock,
      (netSpec .epollWait).emitBlock,
      (netSpec .recvfrom).emitBlock,
      (netSpec .sendto).emitBlock,
      (netSpec .write).emitBlock,
      (netSpec .close).emitBlock,
      (netSpec .exitGroup).emitBlock UdpB.sysExit
    ] }

/-- Unified dispatcher for certified standalone network echo shells. -/
def netShell (kind : NetKind) (cfg : NetServerConfig) (L : NetLayout) (dataAddr : Nat) :
    Shell.Program :=
  match kind with
  | .tcpEcho => tcpEchoShell cfg L dataAddr
  | .udpEcho => udpEchoShell cfg L dataAddr

theorem tcpEchoShell_valid_default : (tcpEchoShell {} {} fileBase).valid = true := by
  decide +kernel

theorem udpEchoShell_valid_default : (udpEchoShell {} {} fileBase).valid = true := by
  decide +kernel

theorem netShell_valid_default (kind : NetKind) :
    (netShell kind {} {} fileBase).valid = true := by
  cases kind with
  | tcpEcho => exact tcpEchoShell_valid_default
  | udpEcho => exact udpEchoShell_valid_default

/-! ## Static AST Syscall-Block Confinement -/

/-- Whether a `Shell.Block` contains any `.syscall` (`0F 05`) instruction. -/
def blockHasSyscall (b : Shell.Block) : Bool :=
  b.instructions.any fun
    | .syscall => true
    | _ => false

/-- Block `b` is literally `(netSpec c).emitBlock` (with `exitBlk` self-loop for `exit_group`). -/
def isNetEmitOf (exitBlk : Nat) (c : NetCall) (b : Shell.Block) : Prop :=
  b = (netSpec c).emitBlock (if c == .exitGroup then exitBlk else 0)

private theorem toArray_toList {α : Type} (xs : List α) : xs.toArray.toList = xs := rfl

/-- **Static AST confinement for `tcpEchoShell`**: every block in `tcpEchoShell` containing a
`.syscall` instruction is literally `(netSpec c).emitBlock` for some
`c ∈ embeddedAllNetCalls .tcpEcho` (zero stray syscalls). -/
theorem tcpEchoShell_syscall_blocks_confined (cfg : NetServerConfig) (L : NetLayout)
    (dataAddr : Nat) {b : Shell.Block}
    (hb : b ∈ (tcpEchoShell cfg L dataAddr).blocks.toList)
    (hsys : blockHasSyscall b = true) :
    ∃ c ∈ embeddedAllNetCalls .tcpEcho, isNetEmitOf TcpB.sysExit c b := by
  simp only [tcpEchoShell, toArray_toList, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [blockHasSyscall, blk, ins, movI, movR, st, st32, subI, addR, subR, callBlk,
    epollEventInitInstrs, writeAdvInstrs] at hsys)
  · exact ⟨.rtSigaction, by simp [embeddedAllNetCalls, embeddedStartupNetCalls], rfl⟩
  · exact ⟨.prctl, by simp [embeddedAllNetCalls, embeddedStartupNetCalls], rfl⟩
  · exact ⟨.seccomp, by simp [embeddedAllNetCalls, embeddedStartupNetCalls], rfl⟩
  · exact ⟨.socket, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.setsockopt, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.bind, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.listen, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.epollCreate1, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.epollCtl, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.epollWait, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.accept4, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.read, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.write, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.shutdown, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.close, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.exitGroup, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩

/-- **Static AST confinement for `udpEchoShell`**: every block in `udpEchoShell` containing a
`.syscall` instruction is literally `(netSpec c).emitBlock` for some
`c ∈ embeddedAllNetCalls .udpEcho` (zero stray syscalls; zero `listen`/`accept4`/`read`/`shutdown`). -/
theorem udpEchoShell_syscall_blocks_confined (cfg : NetServerConfig) (L : NetLayout)
    (dataAddr : Nat) {b : Shell.Block}
    (hb : b ∈ (udpEchoShell cfg L dataAddr).blocks.toList)
    (hsys : blockHasSyscall b = true) :
    ∃ c ∈ embeddedAllNetCalls .udpEcho, isNetEmitOf UdpB.sysExit c b := by
  simp only [udpEchoShell, toArray_toList, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals try (simp [blockHasSyscall, blk, ins, movI, movR, ld32, st, st32, subI, addR, subR,
    callBlk, epollEventInitInstrs, writeAdvInstrs, peerLenResetInstrs] at hsys)
  · exact ⟨.rtSigaction, by simp [embeddedAllNetCalls, embeddedStartupNetCalls], rfl⟩
  · exact ⟨.prctl, by simp [embeddedAllNetCalls, embeddedStartupNetCalls], rfl⟩
  · exact ⟨.seccomp, by simp [embeddedAllNetCalls, embeddedStartupNetCalls], rfl⟩
  · exact ⟨.socket, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.setsockopt, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.bind, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.epollCreate1, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.epollCtl, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.epollWait, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.recvfrom, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.sendto, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.write, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.close, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩
  · exact ⟨.exitGroup, by simp [embeddedAllNetCalls, allowedNetCalls], rfl⟩

theorem netShell_syscall_blocks_confined (kind : NetKind) (cfg : NetServerConfig)
    (L : NetLayout) (dataAddr : Nat) {b : Shell.Block}
    (hb : b ∈ (netShell kind cfg L dataAddr).blocks.toList)
    (hsys : blockHasSyscall b = true) :
    ∃ c ∈ embeddedAllNetCalls kind,
      isNetEmitOf (match kind with | .tcpEcho => TcpB.sysExit | .udpEcho => UdpB.sysExit) c b := by
  cases kind with
  | tcpEcho => exact tcpEchoShell_syscall_blocks_confined cfg L dataAddr hb hsys
  | udpEcho => exact udpEchoShell_syscall_blocks_confined cfg L dataAddr hb hsys

/-! ## Standalone ELF64 Frame & Certified Emitter -/

private def netShellProvenance : ELF.Provenance :=
  .ixir2 ⟨⟨Array.replicate 64 0x5c⟩, by decide⟩

/-- Minimal dummy ELF64 object (zero relocations, zero exports required) carrying a fixed
provenance note for self-contained `NetShell` standalone executables. -/
def minimalObject : Except Error ByteArray :=
  let prog : X86.Program := {
    entry := 0
    blocks := #[{ instructions := #[X86.Instr.mov .w64 .rax (.imm 0)], terminator := .ret }]
  }
  match X86.Encode.Program.encode prog with
  | .error _ => .error .invalidExecutable
  | .ok encoded =>
      match ELF.write {
        encoded
        entryBlock := 0
        exportName := "cx_init"
        exports := []
        provenance := netShellProvenance
      } with
      | .error _ => .error .invalidExecutable
      | .ok obj => .ok obj

/-- The `Write.Frame` for a certified standalone TCP or UDP echo server executable. -/
def frame (kind : NetKind) (cfg : NetServerConfig) (L : NetLayout) : Frame where
  data := netDataBytes kind cfg
  code := netShell kind cfg L
  exports := []
  segments := L.segments

/-- A certified standalone network echo server executable:
- ELF64 structure and program headers verified by `X86.Exe.writeFor`;
- Layout verified by `NetLayout.check` (giving `segmentsOk` via `NetLayout.segmentsOk_of_check`);
- Every x86-64 instruction, branch target, and `syscall` (`0F 05`) byte-decoded and verified
  by `Shell.check_sound` (`Shell.Valid`). -/
structure Certified (kind : NetKind) (cfg : NetServerConfig) (L : NetLayout) (object : ByteArray) where
  checked : Checked (frame kind cfg L) object
  layoutOk : L.check = true
  shell : Shell.Valid (netShell kind cfg L (fileBase + checked.plan.placement.dataOffset))
    checked.bytes checked.plan.placement.shellOffset (exportAt object checked.plan.placement)

/-- Build and formally certify a standalone TCP or UDP echo server Linux x86-64 ELF64 executable. -/
def writeCheckedWith (kind : NetKind) (cfg : NetServerConfig) (L : NetLayout)
    (object : ByteArray) : Except Error (Certified kind cfg L object) :=
  if hL : L.check = true then
    match writeFor (frame kind cfg L) object with
    | .error e => .error e
    | .ok c =>
        if hs : shellOk (frame kind cfg L) object c.plan c.bytes = true then
          .ok (Certified.mk c hL (Shell.check_sound hs))
        else
          .error .invalidExecutable
  else
    .error .layout

/-- Convenience emitter using `minimalObject` to produce certified standalone TCP/UDP echo ELF bytes. -/
def emitStandalone (kind : NetKind) (cfg : NetServerConfig := {}) (L : NetLayout := {}) :
    Except Error ByteArray := do
  let obj ← minimalObject
  let cert ← writeCheckedWith kind cfg L obj
  pure cert.checked.bytes

end IxCC.X86.Exe.NetShell
