import IxCC.Sys.Net.Types
import IxCC.Sys.Net.Op
import IxCC.X86.Exe.NetCallSpec
import IxCC.X86.Exe.NetShell
import IxCC.X86.Exe.Net.Proof
import IxCC.X86.ELF

/-!
# P1 Networking `CallSpec`, Seccomp Confinement & Live Loopback TCP/UDP Echo Tests (`IxCCTests.Sys.NetTests`)

End-to-end verification suite for Rust Parity Plan P3 E5:
1. **Binary ABI wire codecs**: `SockAddrIn` (16B), packed Linux x86-64 `EpollEvent` (12B),
   `Iovec` (16B), and `MsgHdr` (56B) lossless encode/decode round-trips.
2. **Seccomp BPF positive & negative controls (pure evaluator)**:
   - Lossless `BpfProgram.decode (netSeccompFilter ...)` for TCP, UDP, and multi-domain filters;
   - Positive controls: every reached op allowed; `socket(AF_INET)` allowed;
   - Negative controls: `AF_PACKET`, `AF_NETLINK`, `AF_UNIX`/`AF_INET6` under `[.inet]`,
     nonzero `arg0Hi` spoofing, TCP-only ops (`listen`, `accept4`, `connect`, `shutdown`,
     `read`) under UDP filter, `openat`/`execve`/`fork`, and `AUDIT_ARCH_I386` all killed
     with `SECCOMP_RET_KILL_PROCESS`.
3. **Certified ELF64 structural, guard-page & refusal checks**:
   - Certifies both `tcpEcho` and `udpEcho` ELFs via `NetShell.writeCheckedWith` (`Shell.Valid`);
   - Parses emitted ELFs with `X86.Exe.Read.parse`, verifying exact `PT_LOAD` headers and
     unmapped 4 KiB guard page;
   - Refuses invalid `NetLayout` configurations.
4. **Live Linux kernel seccomp kill controls**:
   - Forbidden `socket(AF_PACKET, SOCK_RAW, 0)` under `tcpEcho` filter → kernel `SIGSYS` kill;
   - Forbidden `listen(3, 1)` under `udpEcho` filter → kernel `SIGSYS` kill.
5. **Live Loopback TCP & UDP Echo Server End-to-End Tests**:
   - Zero-libc certified TCP echo server (`epoll_wait`) + zero-libc TCP client over `127.0.0.1`;
   - Zero-libc certified UDP echo server (`epoll_wait`) + zero-libc UDP client over `127.0.0.1`.
-/

set_option autoImplicit false

namespace IxCCTests.Sys.NetTests

open IxCC
open IxCC.Sys
open IxCC.Sys.Net
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.CallSpec
open IxCC.X86.Exe.NetCallSpec
open IxCC.X86.Exe.NetShell
open IxCC.X86.Exe.Net.Proof
open System

/-! ## Compile-Time Seccomp Protocol & Standard-Axiom Guards -/

#guard evalNetSeccomp (netSeccompBpf (allowedNetCalls .tcpEcho) allowedNetDomains)
    { arch := auditArchX8664, nr := 41, arg0Lo := AddrFamily.inet.toNat,
      arg1Lo := SockFlags.streamCloexec, arg2Lo := 0, arg2Hi := 0 } == some seccompRetAllow
#guard evalNetSeccomp (netSeccompBpf (allowedNetCalls .tcpEcho) allowedNetDomains)
    { arch := auditArchX8664, nr := 41, arg0Lo := AddrFamily.inet.toNat,
      arg1Lo := SockFlags.streamCloexec, arg2Lo := 6, arg2Hi := 0 } == some seccompRetKillProcess
#guard evalNetSeccomp (netSeccompBpf (allowedNetCalls .udpEcho) allowedNetDomains)
    { arch := auditArchX8664, nr := 41, arg0Lo := AddrFamily.inet.toNat,
      arg1Lo := SockFlags.dgramCloexec, arg2Lo := 17, arg2Hi := 0 } == some seccompRetKillProcess
#guard evalNetSeccomp (netSeccompBpf (allowedNetCalls .tcpEcho) allowedNetDomains)
    { arch := auditArchX8664, nr := 41, arg0Lo := AddrFamily.inet.toNat,
      arg1Lo := SockFlags.streamCloexec, arg2Lo := 0, arg2Hi := 1 } == some seccompRetKillProcess

/-- info: 'IxCC.X86.Exe.NetCallSpec.netSeccompBpf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.NetCallSpec.netSeccompBpf_sound

/-- info: 'IxCC.X86.Exe.NetCallSpec.netSeccompBpf_kills_bad_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.NetCallSpec.netSeccompBpf_kills_bad_protocol

/-- info: 'IxCC.X86.Exe.NetCallSpec.socket_bad_type_not_documented' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.X86.Exe.NetCallSpec.socket_bad_type_not_documented

/-- info: 'IxCC.X86.Exe.NetCallSpec.socket_bad_protocol_not_documented' depends on axioms: [propext] -/
#guard_msgs in #print axioms IxCC.X86.Exe.NetCallSpec.socket_bad_protocol_not_documented

/-- info: 'IxCC.X86.Exe.Net.Proof.netShell_seccomp_kills_bad_protocol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.X86.Exe.Net.Proof.netShell_seccomp_kills_bad_protocol

/-! ## Helpers -/

private def checkCond (failures : IO.Ref Nat) (label : String) (ok : Bool)
    (detail : String := "") : IO Unit := do
  if !ok then
    failures.modify (· + 1)
    IO.eprintln s!"FAIL [{label}]: {detail}"

private def si (i : X86.Instr) : Shell.Instr := .instr i
private def movI (r : GPR) (v : Nat) : Shell.Instr :=
  si (X86.Instr.mov .w64 r (.imm (UInt64.ofNat v)))
private def movR (d s : GPR) : Shell.Instr :=
  si (X86.Instr.mov .w64 d (.reg s))
private def callBlk (b : Nat) : Shell.Instr := si (.call (UInt32.ofNat b))
private def cmpI (r : GPR) (v : Nat) (c : Condition) (t f : Nat) : Terminator :=
  Terminator.compare { width := .w64, left := r, right := .imm (UInt32.ofNat v) }
    c (UInt32.ofNat t) (UInt32.ofNat f)
private def ifNonzero (r : GPR) (t f : Nat) : Terminator :=
  .branch { mn := .test, w := .w64, form := .MR } [.reg r, .reg r] .ne
    (UInt32.ofNat t) (UInt32.ofNat f)
private def jump (b : Nat) : Terminator := .jump (UInt32.ofNat b)
private def blk (is : Array Shell.Instr) (t : Terminator) : Shell.Block :=
  { instructions := is, terminator := t }

/-- Build a negative-control ELF that installs `netSeccompFilter (allowedNetCalls kind) [.inet]`
and then executes a forbidden syscall `nr` with `(rdi := arg0, rsi := arg1, rdx := arg2)` —
the Linux kernel MUST kill it with `SIGSYS` (`SECCOMP_RET_KILL_PROCESS`). -/
private def buildSeccompKillElf (kind : NetKind) (nr arg0 arg1 : Nat) (arg2 : Nat := 0) :
    Except String ByteArray := do
  let obj ← minimalObject.mapError Error.render
  let sh (dataAddr : Nat) : Shell.Program :=
    let fprog := netFprogAddr kind dataAddr
    let sigIgn := netSigIgnAddr kind dataAddr
    { blocks := #[
        -- 0: stack + SIGPIPE ignore
        blk #[movI .rsp (dataBase + 0xF000),
              movI .rdi 13, movI .rsi sigIgn, movI .rdx 0, movI .r10 8,
              movI .rax 13, .syscall]
          (ifNonzero .rax 3 1),
        -- 1: prctl(PR_SET_NO_NEW_PRIVS) + seccomp(SECCOMP_SET_MODE_FILTER)
        blk #[movI .rdi 38, movI .rsi 1, movI .rdx 0, movI .r10 0, movI .r8 0,
              movI .rax 157, .syscall]
          (ifNonzero .rax 3 4),
        -- 2: attempt forbidden syscall -> kernel kills with SIGSYS!
        blk #[movI .rdi arg0, movI .rsi arg1, movI .rdx arg2,
              movI .rax nr, .syscall,
              movI .rdi 0, movI .rax 231, .syscall, .ud2]
          (jump 2),
        -- 3: confinement failed -> exit 75
        blk #[movI .rdi 75, movI .rax 231, .syscall, .ud2]
          (jump 3),
        -- 4: seccomp install
        blk #[movI .rdi 1, movI .rsi 0, movI .rdx fprog, movI .rax 317, .syscall]
          (ifNonzero .rax 3 2)
      ] }
  let fr : Frame := {
    data := netDataBytes kind {}
    code := sh
    exports := []
    segments := [(dataBase, 0x10000)]
  }
  let c ← (writeFor fr obj).mapError Error.render
  return c.bytes

/-- Build a minimal zero-libc standalone TCP loopback client ELF:
connects to `127.0.0.1:port`, sends `msg`, calls `shutdown(SHUT_WR)`, reads all echoed bytes
and writes them to `stdout`, then closes and exits `0`. -/
private def buildTcpClientElf (port : UInt16) (msg : String) : Except String ByteArray := do
  let obj ← minimalObject.mapError Error.render
  let saBytes := (SockAddrIn.loopback port).toBytes
  let msgBytes := msg.toUTF8.data.toList
  let msgLen := msg.utf8ByteSize
  let dataFn (_addr : Nat) : ByteArray := ⟨(saBytes ++ msgBytes).toArray⟩
  let sh (dataAddr : Nat) : Shell.Program :=
    let sockAddr := dataAddr
    let msgAddr := dataAddr + sockaddrInSize
    let rxBuf := dataBase + 0x1000
    { blocks := #[
        -- 0: stack + socket(AF_INET, SOCK_STREAM|SOCK_CLOEXEC, 0) -> r12
        blk #[movI .rsp (dataBase + 0xF000),
              movI .rdi AddrFamily.inet.toNat, movI .rsi SockFlags.streamCloexec, movI .rdx 0,
              callBlk 9]
          (cmpI .rax 0 .signedLt 7 1),
        -- 1: connect(r12, sockAddr, 16)
        blk #[movR .r12 .rax,
              movR .rdi .r12, movI .rsi sockAddr, movI .rdx sockaddrInSize, callBlk 10]
          (cmpI .rax 0 .signedLt 7 2),
        -- 2: write(r12, msgAddr, msgLen)
        blk #[movR .rdi .r12, movI .rsi msgAddr, movI .rdx msgLen, callBlk 12]
          (cmpI .rax 0 .signedLt 7 3),
        -- 3: shutdown(r12, SHUT_WR=1)
        blk #[movR .rdi .r12, movI .rsi ShutdownHow.wr.toNat, callBlk 13]
          (jump 4),
        -- 4: readLoop: read(r12, rxBuf, 4096)
        blk #[movR .rdi .r12, movI .rsi rxBuf, movI .rdx 4096, callBlk 11]
          (cmpI .rax 0 .signedLe 6 5),
        -- 5: echo to stdout: write(1, rxBuf, rax)
        blk #[movI .rdi 1, movI .rsi rxBuf, movR .rdx .rax, callBlk 12]
          (jump 4),
        -- 6: done: close(r12), exit_group(0)
        blk #[movR .rdi .r12, callBlk 14, movI .rdi 0] (jump 8),
        -- 7: fail: exit_group(11)
        blk #[movI .rdi 11] (jump 8),
        -- 8..14: NetCallSpec syscall stubs
        (netSpec .exitGroup).emitBlock 8,
        (netSpec .socket).emitBlock,
        (netSpec .connect).emitBlock,
        (netSpec .read).emitBlock,
        (netSpec .write).emitBlock,
        (netSpec .shutdown).emitBlock,
        (netSpec .close).emitBlock
      ] }
  let fr : Frame := {
    data := dataFn
    code := sh
    exports := []
    segments := [(dataBase, 0x10000)]
  }
  let c ← (writeFor fr obj).mapError Error.render
  return c.bytes

/-- Build a minimal zero-libc standalone UDP loopback client ELF:
sends `msg` to `127.0.0.1:port` via `sendto`, receives the echoed datagram via `recvfrom`,
writes it to `stdout`, closes the socket, and exits `0`. -/
private def buildUdpClientElf (port : UInt16) (msg : String) : Except String ByteArray := do
  let obj ← minimalObject.mapError Error.render
  let saBytes := (SockAddrIn.loopback port).toBytes
  let msgBytes := msg.toUTF8.data.toList
  let msgLen := msg.utf8ByteSize
  let dataFn (_addr : Nat) : ByteArray := ⟨(saBytes ++ msgBytes).toArray⟩
  let sh (dataAddr : Nat) : Shell.Program :=
    let sockAddr := dataAddr
    let msgAddr := dataAddr + sockaddrInSize
    let rxBuf := dataBase + 0x1000
    { blocks := #[
        -- 0: stack + socket(AF_INET, SOCK_DGRAM|SOCK_CLOEXEC, 0) -> r12
        blk #[movI .rsp (dataBase + 0xF000),
              movI .rdi AddrFamily.inet.toNat, movI .rsi SockFlags.dgramCloexec, movI .rdx 0,
              callBlk 6]
          (cmpI .rax 0 .signedLt 4 1),
        -- 1: sendto(r12, msgAddr, msgLen, 0, sockAddr, 16)
        blk #[movR .r12 .rax,
              movR .rdi .r12, movI .rsi msgAddr, movI .rdx msgLen,
              movI .rcx 0, movI .r8 sockAddr, movI .r9 sockaddrInSize, callBlk 7]
          (cmpI .rax 0 .signedLt 4 2),
        -- 2: recvfrom(r12, rxBuf, 4096, 0, NULL, NULL)
        blk #[movR .rdi .r12, movI .rsi rxBuf, movI .rdx 4096,
              movI .rcx 0, movI .r8 0, movI .r9 0, callBlk 8]
          (cmpI .rax 0 .signedLt 4 3),
        -- 3: write(1, rxBuf, rax), close(r12), exit_group(0)
        blk #[movI .rdi 1, movI .rsi rxBuf, movR .rdx .rax, callBlk 9,
              movR .rdi .r12, callBlk 10, movI .rdi 0]
          (jump 5),
        -- 4: fail exit_group(21)
        blk #[movI .rdi 21] (jump 5),
        -- 5..10: NetCallSpec syscall stubs
        (netSpec .exitGroup).emitBlock 5,
        (netSpec .socket).emitBlock,
        (netSpec .sendto).emitBlock,
        (netSpec .recvfrom).emitBlock,
        (netSpec .write).emitBlock,
        (netSpec .close).emitBlock
      ] }
  let fr : Frame := {
    data := dataFn
    code := sh
    exports := []
    segments := [(dataBase, 0x10000)]
  }
  let c ← (writeFor fr obj).mapError Error.render
  return c.bytes

/-! ## Main Test Runner -/

def runAll : IO UInt32 := do
  let failures ← IO.mkRef 0

  -- 1. Binary ABI wire codec round-trips
  let sa : SockAddrIn := SockAddrIn.loopback 18080
  checkCond failures "sockaddr_in_len" (sa.toBytes.length == 16)
    s!"got len {sa.toBytes.length}"
  checkCond failures "sockaddr_in_roundtrip" (SockAddrIn.ofBytes? sa.toBytes == some sa)
    "SockAddrIn round-trip failed"
  let badSa := [1, 0, 0x46, 0xa0, 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  checkCond failures "sockaddr_in_reject_bad_family" (SockAddrIn.ofBytes? badSa == none)
    "AF_UNIX family should be rejected by SockAddrIn.ofBytes?"

  let ev : EpollEvent := { events := EpollConst.evIn ||| EpollConst.evRdhup, data := 0x0102030405060708 }
  checkCond failures "epoll_event_packed_12B" (ev.toBytes.length == 12)
    s!"expected 12 bytes, got {ev.toBytes.length}"
  checkCond failures "epoll_event_roundtrip" (EpollEvent.ofBytes? ev.toBytes == some ev)
    "EpollEvent round-trip failed"

  let iov : Iovec := { base := 0x10002000, len := 4096 }
  checkCond failures "iovec_16B" (iov.toBytes.length == 16)
  checkCond failures "iovec_roundtrip" (Iovec.ofBytes? iov.toBytes == some iov)

  let mh : MsgHdr := {
    msgName := 0x10001000, msgNameLen := 16,
    msgIov := 0x10002000, msgIovLen := 2,
    msgControl := 0x10003000, msgControlLen := 64,
    msgFlags := MsgFlags.nosignal
  }
  checkCond failures "msghdr_56B" (mh.toBytes.length == 56)
  checkCond failures "msghdr_roundtrip" (MsgHdr.ofBytes? mh.toBytes == some mh)

  -- 2. Seccomp BPF positive & negative controls (pure evaluator)
  for kind in [NetKind.tcpEcho, NetKind.udpEcho] do
    let bpfProg := netSeccompBpf (allowedNetCalls kind) allowedNetDomains
    let bpfBytes := netSeccompFilter (allowedNetCalls kind) allowedNetDomains
    checkCond failures s!"seccomp_decode_{repr kind}" (BpfProgram.decode bpfBytes == some bpfProg)
      "lossless decode failed"
    for c in allowedNetCalls kind do
      let arg0 := if c == .socket then AddrFamily.inet.toNat else 0
      let arg1 := if c == .socket then
        (match kind with
         | .tcpEcho => SockFlags.streamCloexec
         | .udpEcho => SockFlags.dgramCloexec)
        else 0
      checkCond failures s!"seccomp_allow_{repr kind}_{(netSpec c).name}"
        (evalNetSeccomp bpfProg { arch := auditArchX8664, nr := (netSpec c).nr, arg0Lo := arg0, arg1Lo := arg1 } ==
          some seccompRetAllow)
        s!"allowed call {(netSpec c).name} rejected"
    -- Positive controls for SOCK_STREAM / SOCK_DGRAM with optional SOCK_NONBLOCK | SOCK_CLOEXEC
    for (tLabel, tLo) in [("stream", SockType.stream.toNat), ("dgram", SockType.dgram.toNat),
        ("stream_cloexec", SockFlags.streamCloexec), ("dgram_cloexec", SockFlags.dgramCloexec),
        ("stream_nonblock_cloexec", SockFlags.streamCloexec ||| 0x800)] do
      checkCond failures s!"seccomp_allow_{repr kind}_{tLabel}"
        (evalNetSeccomp bpfProg { arch := auditArchX8664, nr := 41, arg0Lo := AddrFamily.inet.toNat, arg1Lo := tLo } ==
          some seccompRetAllow)
        s!"valid socket type {tLabel} rejected"
    -- Disallowed socket domains & arg0Hi spoofing (even with valid SOCK_STREAM)
    for (label, dLo, dHi) in [("af_packet", afPacket, 0), ("af_netlink", afNetlink, 0),
        ("af_unix", AddrFamily.unix.toNat, 0), ("af_inet6", AddrFamily.inet6.toNat, 0),
        ("arg0hi_spoof", AddrFamily.inet.toNat, 1)] do
      checkCond failures s!"seccomp_kill_{repr kind}_{label}"
        (evalNetSeccomp bpfProg { arch := auditArchX8664, nr := 41, arg0Lo := dLo, arg0Hi := dHi, arg1Lo := SockType.stream.toNat } ==
          some seccompRetKillProcess)
        s!"{label} was not killed"
    -- Disallowed socket types & arg1Hi spoofing (even with valid AF_INET)
    for (label, tLo, tHi) in [("sock_raw", 3, 0),
        ("sock_raw_cloexec", 3 ||| SockFlags.cloexec, 0),
        ("sock_seqpacket", 5, 0), ("sock_packet", 10, 0), ("sock_type_zero", 0, 0),
        ("arg1hi_spoof", SockType.stream.toNat, 1)] do
      checkCond failures s!"seccomp_kill_{repr kind}_{label}"
        (evalNetSeccomp bpfProg { arch := auditArchX8664, nr := 41, arg0Lo := AddrFamily.inet.toNat, arg0Hi := 0, arg1Lo := tLo, arg1Hi := tHi } ==
          some seccompRetKillProcess)
        s!"{label} was not killed"
    -- Disallowed nonzero socket protocols & arg2Hi spoofing (even with valid AF_INET + SOCK_STREAM)
    for (label, pLo, pHi) in [("proto_icmp", 1, 0), ("proto_tcp", 6, 0),
        ("proto_udp", 17, 0), ("arg2hi_spoof", 0, 1)] do
      checkCond failures s!"seccomp_kill_{repr kind}_{label}"
        (evalNetSeccomp bpfProg { arch := auditArchX8664, nr := 41, arg0Lo := AddrFamily.inet.toNat, arg0Hi := 0, arg1Lo := SockType.stream.toNat, arg1Hi := 0, arg2Lo := pLo, arg2Hi := pHi } ==
          some seccompRetKillProcess)
        s!"{label} was not killed"
    -- Disallowed syscalls (openat, execve, fork) & wrong arch
    for (label, nr) in [("openat", 257), ("execve", 59), ("fork", 57)] do
      checkCond failures s!"seccomp_kill_{repr kind}_{label}"
        (evalNetSeccomp bpfProg { arch := auditArchX8664, nr } == some seccompRetKillProcess)
        s!"{label} was not killed"
    checkCond failures s!"seccomp_kill_{repr kind}_i386"
      (evalNetSeccomp bpfProg { arch := 0x40000003, nr := 231 } == some seccompRetKillProcess)
      "i386 arch was not killed"

  -- UDP filter must kill TCP-only operations
  let udpBpf := netSeccompBpf (allowedNetCalls .udpEcho) allowedNetDomains
  for c in [NetCall.listen, .accept4, .connect, .shutdown, .read, .pipe2, .eventfd2, .sendmsg, .recvmsg] do
    checkCond failures s!"udp_kills_{(netSpec c).name}"
      (evalNetSeccomp udpBpf { arch := auditArchX8664, nr := (netSpec c).nr } ==
        some seccompRetKillProcess)
      s!"UDP filter allowed {(netSpec c).name}"

  -- Multi-domain hygiene filter allows AF_UNIX, AF_INET, AF_INET6 (with SOCK_STREAM/SOCK_DGRAM)
  -- and kills AF_PACKET/AF_NETLINK and SOCK_RAW
  let allDomBpf := netSeccompBpf [.socket, .close, .exitGroup] AddrFamily.all
  for d in AddrFamily.all do
    checkCond failures s!"alldom_allow_{repr d}"
      (evalNetSeccomp allDomBpf { arch := auditArchX8664, nr := 41, arg0Lo := d.toNat, arg1Lo := SockType.stream.toNat } ==
        some seccompRetAllow)
  checkCond failures "alldom_kill_af_packet"
    (evalNetSeccomp allDomBpf { arch := auditArchX8664, nr := 41, arg0Lo := afPacket, arg1Lo := SockType.stream.toNat } ==
      some seccompRetKillProcess)
  checkCond failures "alldom_kill_sock_raw"
    (evalNetSeccomp allDomBpf { arch := auditArchX8664, nr := 41, arg0Lo := AddrFamily.inet.toNat, arg1Lo := 3 } ==
      some seccompRetKillProcess)

  -- 3. Certified ELF64 builder, layout & refusal checks
  let obj ← IO.ofExcept (minimalObject.mapError Error.render)
  let badSmallStack := writeCheckedWith .tcpEcho {} { stackSize := 4096, ioBufSize := 65536 } obj
  checkCond failures "refuse_small_stack" (!badSmallStack.isOk)
  let badSmallBuf := writeCheckedWith .udpEcho {} { stackSize := 65536, ioBufSize := 1024 } obj
  checkCond failures "refuse_small_buf" (!badSmallBuf.isOk)

  let tcpPort : UInt16 := 29181
  let udpPort : UInt16 := 29182
  let tcpCfg : NetServerConfig := { port := tcpPort, maxRequests := 1 }
  let udpCfg : NetServerConfig := { port := udpPort, maxRequests := 1 }
  let tcpCert ← IO.ofExcept ((writeCheckedWith .tcpEcho tcpCfg {} obj).mapError Error.render)
  let udpCert ← IO.ofExcept ((writeCheckedWith .udpEcho udpCfg {} obj).mapError Error.render)

  for (name, bytes) in [("tcp_echo", tcpCert.checked.bytes), ("udp_echo", udpCert.checked.bytes)] do
    match Read.parse bytes with
    | none => checkCond failures s!"elf_parse_{name}" false "Read.parse returned none"
    | some view =>
        let rwLoads := view.programs.filter fun ph => ph.kind == 1 && ph.fileSize == 0
        checkCond failures s!"elf_phdr_5_{name}" (view.programs.length == 5)
          s!"got {view.programs.length} phdrs"
        checkCond failures s!"elf_rw_2_{name}" (rwLoads.length == 2)
          s!"got {rwLoads.length} RW loads"
        match rwLoads with
        | [s0, s1] =>
            checkCond failures s!"elf_guard_gap_4096_{name}"
              (s0.address + s0.memorySize + guardGap == s1.address)
              s!"gap mismatch: {s0.address} + {s0.memorySize} + 4096 != {s1.address}"
        | _ => pure ()

  -- 4. Write executables to /tmp/ixcc-net-tests
  let workDir : FilePath := "/tmp/ixcc-net-tests"
  IO.FS.createDirAll workDir

  let tcpSrvExe := workDir / "net_tcp_echo.elf"
  let udpSrvExe := workDir / "net_udp_echo.elf"
  let tcpCliExe := workDir / "net_tcp_client.elf"
  let udpCliExe := workDir / "net_udp_client.elf"
  let killPktExe := workDir / "net_kill_af_packet.elf"
  let killUdpListenExe := workDir / "net_kill_udp_listen.elf"
  let killRawTcpExe := workDir / "net_kill_sock_raw_tcp.elf"
  let killRawUdpExe := workDir / "net_kill_sock_raw_udp.elf"
  let killProtoTcpExe := workDir / "net_kill_proto_tcp.elf"

  let tcpMsg := "HELLO_IXCC_TCP_ECHO_P3E5\n"
  let udpMsg := "HELLO_IXCC_UDP_ECHO_P3E5\n"
  let tcpCliBytes ← IO.ofExcept (buildTcpClientElf tcpPort tcpMsg)
  let udpCliBytes ← IO.ofExcept (buildUdpClientElf udpPort udpMsg)
  let killPktBytes ← IO.ofExcept (buildSeccompKillElf .tcpEcho 41 afPacket 3)
  let killUdpListenBytes ← IO.ofExcept (buildSeccompKillElf .udpEcho 50 3 1)
  let killRawTcpBytes ← IO.ofExcept (buildSeccompKillElf .tcpEcho 41 AddrFamily.inet.toNat 3)
  let killRawUdpBytes ← IO.ofExcept
    (buildSeccompKillElf .udpEcho 41 AddrFamily.inet.toNat (3 ||| SockFlags.cloexec))
  let killProtoTcpBytes ← IO.ofExcept
    (buildSeccompKillElf .tcpEcho 41 AddrFamily.inet.toNat SockFlags.streamCloexec 6)

  for (p, bs) in [(tcpSrvExe, tcpCert.checked.bytes), (udpSrvExe, udpCert.checked.bytes),
                  (tcpCliExe, tcpCliBytes), (udpCliExe, udpCliBytes),
                  (killPktExe, killPktBytes), (killUdpListenExe, killUdpListenBytes),
                  (killRawTcpExe, killRawTcpBytes), (killRawUdpExe, killRawUdpBytes),
                  (killProtoTcpExe, killProtoTcpBytes)] do
    IO.FS.writeBinFile p bs
    IO.setAccessRights p { user := { read := true, write := true, execution := true } }

  -- 4a. Live Linux kernel seccomp kill controls
  let outKillPkt ← IO.Process.output { cmd := killPktExe.toString, args := #[] }
  checkCond failures "live_seccomp_kills_af_packet"
    (outKillPkt.exitCode != 0 && outKillPkt.exitCode != 75)
    s!"expected SIGSYS kill (159), got exit={outKillPkt.exitCode}"

  let outKillUdpL ← IO.Process.output { cmd := killUdpListenExe.toString, args := #[] }
  checkCond failures "live_seccomp_udp_kills_listen"
    (outKillUdpL.exitCode != 0 && outKillUdpL.exitCode != 75)
    s!"expected SIGSYS kill (159), got exit={outKillUdpL.exitCode}"

  let outKillRawTcp ← IO.Process.output { cmd := killRawTcpExe.toString, args := #[] }
  checkCond failures "live_seccomp_tcp_kills_sock_raw"
    (outKillRawTcp.exitCode != 0 && outKillRawTcp.exitCode != 75)
    s!"expected SIGSYS kill (159), got exit={outKillRawTcp.exitCode}"

  let outKillRawUdp ← IO.Process.output { cmd := killRawUdpExe.toString, args := #[] }
  checkCond failures "live_seccomp_udp_kills_sock_raw_cloexec"
    (outKillRawUdp.exitCode != 0 && outKillRawUdp.exitCode != 75)
    s!"expected SIGSYS kill (159), got exit={outKillRawUdp.exitCode}"

  let outKillProtoTcp ← IO.Process.output { cmd := killProtoTcpExe.toString, args := #[] }
  checkCond failures "live_seccomp_tcp_kills_nonzero_proto"
    (outKillProtoTcp.exitCode != 0 && outKillProtoTcp.exitCode != 75)
    s!"expected SIGSYS kill (159), got exit={outKillProtoTcp.exitCode}"

  -- 5a. Live loopback TCP echo server test (epoll_wait + accept4 + read/write + shutdown/close)
  let tcpProc ← IO.Process.spawn {
    cmd := tcpSrvExe.toString
    args := #[]
    stdout := .piped
    stderr := .piped
  }
  let tcpReady ← tcpProc.stdout.getLine
  if tcpReady == "READY\n" then
    let cliOut ← IO.Process.output { cmd := tcpCliExe.toString, args := #[] }
    let srvExit ← tcpProc.wait
    let srvErr ← tcpProc.stderr.readToEnd
    checkCond failures "live_tcp_echo_client_exit" (cliOut.exitCode == 0)
      s!"client exit={cliOut.exitCode} stderr={repr cliOut.stderr}"
    checkCond failures "live_tcp_echo_payload" (cliOut.stdout == tcpMsg)
      s!"got {repr cliOut.stdout}, expected {repr tcpMsg}"
    checkCond failures "live_tcp_echo_server_exit" (srvExit == 0 && srvErr == "")
      s!"server exit={srvExit} stderr={repr srvErr}"
  else
    let srvExit ← tcpProc.wait
    let srvErr ← tcpProc.stderr.readToEnd
    checkCond failures "live_tcp_echo_ready" false
      s!"server did not print READY\\n (got {repr tcpReady}, exit={srvExit}, err={repr srvErr})"

  -- 5b. Live loopback UDP echo server test (epoll_wait + recvfrom/sendto)
  let udpProc ← IO.Process.spawn {
    cmd := udpSrvExe.toString
    args := #[]
    stdout := .piped
    stderr := .piped
  }
  let udpReady ← udpProc.stdout.getLine
  if udpReady == "READY\n" then
    let cliOut ← IO.Process.output { cmd := udpCliExe.toString, args := #[] }
    let srvExit ← udpProc.wait
    let srvErr ← udpProc.stderr.readToEnd
    checkCond failures "live_udp_echo_client_exit" (cliOut.exitCode == 0)
      s!"client exit={cliOut.exitCode} stderr={repr cliOut.stderr}"
    checkCond failures "live_udp_echo_payload" (cliOut.stdout == udpMsg)
      s!"got {repr cliOut.stdout}, expected {repr udpMsg}"
    checkCond failures "live_udp_echo_server_exit" (srvExit == 0 && srvErr == "")
      s!"server exit={srvExit} stderr={repr srvErr}"
  else
    let srvExit ← udpProc.wait
    let srvErr ← udpProc.stderr.readToEnd
    checkCond failures "live_udp_echo_ready" false
      s!"server did not print READY\\n (got {repr udpReady}, exit={srvExit}, err={repr srvErr})"

  let nFail ← failures.get
  if nFail == 0 then
    IO.println "NetTests: ALL PASSED (ABI codecs + seccomp positive/negative controls + certified ELF64 & 4 KiB guard-page layout + live kernel SIGSYS kill controls + live loopback TCP & UDP epoll echo servers)"
    return 0
  else
    IO.eprintln s!"NetTests: {nFail} FAILED"
    return 1

end IxCCTests.Sys.NetTests

def main : IO UInt32 :=
  IxCCTests.Sys.NetTests.runAll
