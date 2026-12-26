import IxOS.Types
import IxOS.Fs

/-!
# `IxOS.Net` — Capability-Scoped Networking Protocol, Policy Model, TCP FSM & HTTP/1.1 Codec

Pure-Lean (`Init`-only, universe-0, `IxCC`-friendly) networking foundation for IxOS:

1. **Canonical Native-`IxCC` Networking Wire Protocol (`NetReq` / `NetResp`) & Client Library**:
   - Zero nullary constructors so every request and response is a uniform `IxCC` heap cell at
     slab offset `640`, matching `IxOS/tender/ixos_net_abi.h` tag-for-tag and pinning the
     256-bit protocol digests `netReqTypeHash` and `netRespTypeHash`.
   - Explicit capability handle `NetCap` (zero ambient network authority), IPv4 constructor
     `mkIpv4`, request builders (`NetCap.*Req`), and a reusable actor driver (`runNetActor`)
     supporting single RPCs and multi-chunk `ByteArray` sends.

2. **Formally Verified Capability Policy & Non-Amplification (`NetPolicy`, `NetOp`)**:
   - Models capability bits (`tcpConnect`, `tcpListen`, `udp`, `external`), loopback-only
     confinement (`127.0.0.0/8`), inclusive port ranges `[portMin, portMax]` (with ephemeral
     port `0` permitted only on bind/listen), and per-capability `maxSockets` quotas.
   - Proves mask roundtrip (`toMask_ofMask`), reflexive/transitive delegation preorder
     (`canMint_refl`, `canMint_trans`), fail-closed non-amplification
     (`canMint_non_amplification`), loopback confinement, port-range confinement, empty-policy
     denial, and socket-quota enforcement.

3. **Verified RFC 9293 TCP Connection Lifecycle State Machine (`TcpState`, `TcpEvent`)**:
   - All 11 RFC 9293 states and 11 events with total `tcpStep` / `tcpSteps`.
   - Proves data-transfer gating (`canSendData` / `canRecvData`), closed-state rejection,
     universal `RST` abort, client/server 3-way handshakes, and active/passive/simultaneous
     close trajectories.

4. **Verified HTTP/1.1 Request & Response Framing Codec (`HttpRequest`, `HttpResponse`)**:
   - Total, structurally recursive CRLF-framed `formatHttpRequest` / `parseHttpRequest` and
     `formatHttpResponse` / `parseHttpResponse` that fail closed on bare CR/LF injection.
   - Proves lossless roundtrip (`parseHttpRequest_formatHttpRequest`,
     `parseHttpResponse_formatHttpResponse`) for all well-formed messages, plus fail-closed
     rejection of empty inputs, invalid methods, non-`HTTP/1.1` versions, and CRLF injection.
-/

set_option autoImplicit false

namespace IxOS.Net

open IxOS

/-! ## 1. Canonical Wire Protocol (`NetReq` / `NetResp`) & Pinned Type Hashes -/

/-- Canonical IxOS networking request ADT (tags `0..11`; zero nullary constructors so every
request is a uniform `IxCC` heap cell at slab offset `640`, matching `ixos_net_abi.h`). -/
inductive NetReq where
  | getInfo     (dummy : UInt64)                                      -- tag 0
  | tcpListen   (ip4 port backlog : UInt64)                           -- tag 1
  | tcpAccept   (listenId : UInt64)                                   -- tag 2
  | tcpConnect  (ip4 port : UInt64)                                   -- tag 3
  | send        (sockId flags : UInt64) (data : ByteArray)            -- tag 4
  | recv        (sockId maxLen flags : UInt64)                        -- tag 5
  | udpBind     (ip4 port : UInt64)                                   -- tag 6
  | udpSendTo   (sockId dstIp4 dstPort : UInt64) (data : ByteArray)   -- tag 7
  | udpRecvFrom (sockId maxLen : UInt64)                              -- tag 8
  | close       (sockId : UInt64)                                     -- tag 9
  | mintCap     (allowMask portMin portMax maxSocks : UInt64)         -- tag 10
  | quit        (code : UInt64)                                       -- tag 11

/-- Canonical IxOS networking response ADT (tags `0..8`; zero nullary constructors so every
response is a uniform `PF_R` `IxCC` heap cell at slab offset `640`, matching `ixos_net_abi.h`). -/
inductive NetResp where
  | okInfo     (backendKind allowMask portMin portMax maxSocks activeSocks : UInt64) -- tag 0
  | okSocket   (sockId boundIp4 boundPort : UInt64)                   -- tag 1
  | okAccept   (connId peerIp4 peerPort : UInt64)                     -- tag 2
  | okSent     (written : UInt64)                                     -- tag 3
  | okBytes    (eof : UInt64) (data : ByteArray)                      -- tag 4
  | okDatagram (srcIp4 srcPort : UInt64) (data : ByteArray)           -- tag 5
  | okSubCap   (subReqCid subRespCid : UInt64)                        -- tag 6
  | okUnit     (code : UInt64)                                        -- tag 7
  | err        (errno : UInt64)                                       -- tag 8

/-- Pinned 256-bit protocol digest of `NetReq` (matches `IXOS_NET_REQ_TYPE` in `ixos_net_abi.h`). -/
def netReqTypeHash : Digest :=
  { w0 := 0x7a4e657452657101
    w1 := 0x49784f534e657401
    w2 := 0x91c3e5a7b9d1f301
    w3 := 0x2468ace013579b01 }

/-- Pinned 256-bit protocol digest of `NetResp` (matches `IXOS_NET_RESP_TYPE` in `ixos_net_abi.h`). -/
def netRespTypeHash : Digest :=
  { w0 := 0x7a4e657452657302
    w1 := 0x49784f534e657402
    w2 := 0x91c3e5a7b9d1f302
    w3 := 0x2468ace013579b02 }

/-! ### Protocol Constants, IPv4 Helper & Explicit `NetCap` Handle -/

/-- Maximum single-slab `ByteArray` payload (`IxCC` size class 57: 4,096 words − 3 header words). -/
def maxNetChunkBytes : UInt64 := 4093

/-- Capability mask bits matching `ixos_net_abi.h` (`IXOS_NET_CAP_*`). -/
def capTcpConnect      : UInt64 := 1
def capTcpListen       : UInt64 := 2
def capUdp             : UInt64 := 4
/-- Bit 3 = `1` permits non-loopback IPv4 addresses; `0` confines strictly to `127.0.0.0/8`. -/
def capExternal        : UInt64 := 8
def capMaskNone        : UInt64 := 0
def capMaskLoopbackAll : UInt64 := 7
def capMaskAll         : UInt64 := 15

/-- Canonical IPv4 addresses in host byte order (`(a << 24) | (b << 16) | (c << 8) | d`). -/
def ipv4Loopback : UInt64 := 0x7F000001
def ipv4Any      : UInt64 := 0

/-- Positive POSIX error numbers returned in `NetResp.err` (matching `ixos_net_abi.h`). -/
def errPerm        : UInt64 := 1
def errBadf        : UInt64 := 9
def errAgain       : UInt64 := 11
def errNoMem       : UInt64 := 12
def errAcces       : UInt64 := 13
def errInval       : UInt64 := 22
def errMfile       : UInt64 := 24
def errPipe        : UInt64 := 32
def errAddrInUse   : UInt64 := 98
def errConnReset   : UInt64 := 104
def errConnRefused : UInt64 := 111

/-- Pack four IPv4 octets `a.b.c.d` into a host-byte-order `UInt64`. -/
def mkIpv4 (a b c d : UInt8) : UInt64 :=
  (a.toUInt64 <<< (24 : UInt64)) |||
  (b.toUInt64 <<< (16 : UInt64)) |||
  (c.toUInt64 <<< (8 : UInt64)) |||
  d.toUInt64

theorem mkIpv4_loopback : mkIpv4 127 0 0 1 = ipv4Loopback := rfl

/-- Explicit network capability handle naming an actor's Monitor-bound `(reqChan, respChan)`
channel pair. Carries zero ambient authority: an Ix SIP can only perform network operations
permitted by the attenuated net SIP endpoint wired to these channels. -/
structure NetCap where
  reqChan  : UInt64
  respChan : UInt64
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

namespace NetCap

/-- Standard primary `NetCap` bound on actor channels `(0, 1)`. -/
def root : NetCap := { reqChan := 0, respChan := 1 }

/-- Query the net capability's backend kind, mask, port range, and active socket count. -/
def getInfoReq : NetReq := NetReq.getInfo 0

/-- Open a TCP listening socket bound to `(ip4, port)` with listen `backlog`. -/
def tcpListenReq (ip4 port : UInt64) (backlog : UInt64 := 16) : NetReq :=
  NetReq.tcpListen ip4 port backlog

/-- Accept one pending TCP connection on `listenId`. -/
def tcpAcceptReq (listenId : UInt64) : NetReq :=
  NetReq.tcpAccept listenId

/-- Connect a TCP client socket to `(ip4, port)`. -/
def tcpConnectReq (ip4 port : UInt64) : NetReq :=
  NetReq.tcpConnect ip4 port

/-- Send a single `ByteArray` chunk (at most `maxNetChunkBytes` bytes) on `sockId`. -/
def sendReq (sockId : UInt64) (data : ByteArray) (flags : UInt64 := 0) : NetReq :=
  NetReq.send sockId flags data

/-- Receive up to `maxLen` bytes (capped at `maxNetChunkBytes`) from `sockId`. -/
def recvReq (sockId : UInt64) (maxLen : UInt64 := maxNetChunkBytes) (flags : UInt64 := 0) : NetReq :=
  NetReq.recv sockId maxLen flags

/-- Bind a UDP socket to `(ip4, port)`. -/
def udpBindReq (ip4 port : UInt64) : NetReq :=
  NetReq.udpBind ip4 port

/-- Send one UDP datagram from `sockId` to `(dstIp4, dstPort)`. -/
def udpSendToReq (sockId dstIp4 dstPort : UInt64) (data : ByteArray) : NetReq :=
  NetReq.udpSendTo sockId dstIp4 dstPort data

/-- Receive one UDP datagram of up to `maxLen` bytes from `sockId`. -/
def udpRecvFromReq (sockId : UInt64) (maxLen : UInt64 := maxNetChunkBytes) : NetReq :=
  NetReq.udpRecvFrom sockId maxLen

/-- Close an open TCP listener, TCP connection, or UDP socket. -/
def closeReq (sockId : UInt64) : NetReq :=
  NetReq.close sockId

/-- Mint a strictly attenuated child `NetCap` subject to non-amplification enforcement. -/
def mintCapReq (allowMask portMin portMax maxSocks : UInt64) : NetReq :=
  NetReq.mintCap allowMask portMin portMax maxSocks

/-- Cleanly shut down the root net driver SIP (ignored/rejected on non-root sub-caps). -/
def quitReq : NetReq :=
  NetReq.quit 0

end NetCap

/-! ### Reusable Pure-Ix Networking Actor Driver (`runNetActor`) -/

/-- Low-level actor event matching `IxOS/tender/tender.c` `ixos_actor_entry` tags (`0..4`). -/
inductive NetActorEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : NetReq) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : NetResp) (info : UInt64)

/-- Low-level actor step matching `IxOS/tender/tender.c` `ixos_actor_entry` tags (`0..8`). -/
inductive NetActorStep (S : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : NetReq) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : NetReq) (next : S)
  | recv       (chanIdx : UInt64) (next : S)
  | callWord   (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen (slotIdx : UInt64) (val : NetResp) (retOwned : UInt64) (next : S)
  | callOwned  (slotIdx : UInt64) (val : NetResp) (retOwned : UInt64) (next : S)

/-- High-level event delivered to pure-Ix networking actors driven by `runNetActor`. -/
inductive NetClientEvent where
  | start
  | resp     (r : NetResp)
  | sendDone (totalSent : UInt64)
  | pureWord (val : UInt64)
  | netErr   (errno : UInt64)

/-- High-level action returned by a user networking actor step function. -/
inductive NetAction (S : Type) where
  | exit     (code : UInt64)
  | yield    (next : S)
  | log      (tag v0 v1 : UInt64) (next : S)
  | rpc      (cap : NetCap) (req : NetReq) (next : S)
  | sendAll  (cap : NetCap) (sockId : UInt64) (chunks : List ByteArray) (next : S)
  | callPure (slotIdx : UInt64) (resp : NetResp) (next : S)

/-- Driver state wrapping user state `S`. Constructor 0 (`init`) is nullary (`ctor0Word 0 = 1`),
matching `ixos_actor_entry`'s startup state word. -/
inductive NetDriverState (S : Type) where
  | init
  | ready      (user : S)
  | waitSend   (respChan : UInt64) (user : S)
  | waitResp   (user : S)
  | waitPure   (user : S)
  | chunksSend (cap : NetCap) (sockId sent : UInt64) (rest : List ByteArray) (user : S)
  | chunksResp (cap : NetCap) (sockId sent : UInt64) (rest : List ByteArray) (user : S)

/-- Split a byte list into `maxNetChunkBytes`-bounded slabs ready for `NetAction.sendAll`. -/
def splitNetChunks (bs : List UInt8) (maxChunks : UInt64 := 64) : List ByteArray :=
  IxOS.Fs.splitChunks bs maxNetChunkBytes maxChunks

/-- Dispatch one high-level `NetAction S` into a low-level `NetActorStep (NetDriverState S)`. -/
def dispatchNetAction {S : Type} : NetAction S → NetActorStep (NetDriverState S)
  | NetAction.exit code =>
    NetActorStep.exit code
  | NetAction.yield next =>
    NetActorStep.yield (NetDriverState.ready next)
  | NetAction.log tag v0 v1 next =>
    NetActorStep.log tag v0 v1 (NetDriverState.ready next)
  | NetAction.rpc cap req next =>
    NetActorStep.sendFrozen cap.reqChan req (NetDriverState.waitSend cap.respChan next)
  | NetAction.sendAll cap sockId chunks next =>
    match chunks with
    | [] =>
      NetActorStep.sendFrozen cap.reqChan (NetCap.sendReq sockId ByteArray.empty)
        (NetDriverState.chunksSend cap sockId 0 [] next)
    | first :: rest =>
      NetActorStep.sendFrozen cap.reqChan (NetCap.sendReq sockId first)
        (NetDriverState.chunksSend cap sockId 0 rest next)
  | NetAction.callPure slotIdx resp next =>
    NetActorStep.callFrozen slotIdx resp 0 (NetDriverState.waitPure next)

private inductive NetDriverRes (S : Type) where
  | step    (s : NetActorStep (NetDriverState S))
  | deliver (user : S) (cev : NetClientEvent)

private def stepNetDriver {S : Type} (initUser : S)
    (st : NetDriverState S) (ev : NetActorEvent) : NetDriverRes S :=
  match st with
  | NetDriverState.init =>
    NetDriverRes.deliver initUser NetClientEvent.start
  | NetDriverState.ready user =>
    NetDriverRes.deliver user NetClientEvent.start
  | NetDriverState.waitSend respChan user =>
    match ev with
    | NetActorEvent.okWord _ =>
      NetDriverRes.step (NetActorStep.recv respChan (NetDriverState.waitResp user))
    | _ => NetDriverRes.step (NetActorStep.exit 90)
  | NetDriverState.waitResp user =>
    match ev with
    | NetActorEvent.okReply r _ => NetDriverRes.deliver user (NetClientEvent.resp r)
    | _ => NetDriverRes.step (NetActorStep.exit 91)
  | NetDriverState.waitPure user =>
    match ev with
    | NetActorEvent.okWord v => NetDriverRes.deliver user (NetClientEvent.pureWord v)
    | _ => NetDriverRes.step (NetActorStep.exit 92)
  | NetDriverState.chunksSend cap sockId sent rest user =>
    match ev with
    | NetActorEvent.okWord _ =>
      NetDriverRes.step (NetActorStep.recv cap.respChan
        (NetDriverState.chunksResp cap sockId sent rest user))
    | _ => NetDriverRes.step (NetActorStep.exit 93)
  | NetDriverState.chunksResp cap sockId sent rest user =>
    match ev with
    | NetActorEvent.okReply r _ =>
      match r with
      | NetResp.okSent n =>
        let sent' := sent + n
        match rest with
        | [] => NetDriverRes.deliver user (NetClientEvent.sendDone sent')
        | nextChunk :: more =>
          NetDriverRes.step (NetActorStep.sendFrozen cap.reqChan
            (NetCap.sendReq sockId nextChunk)
            (NetDriverState.chunksSend cap sockId sent' more user))
      | NetResp.err e =>
        NetDriverRes.deliver user (NetClientEvent.netErr e)
      | _ => NetDriverRes.step (NetActorStep.exit 94)
    | _ => NetDriverRes.step (NetActorStep.exit 95)

/-- Reusable driver turning a high-level `(S → NetClientEvent → NetAction S)` program into
a native `EntryKind.actor` entrypoint runnable directly by `ixosd`. -/
def runNetActor {S : Type} (initUser : S) (handler : S → NetClientEvent → NetAction S)
    (st : NetDriverState S) (ev : NetActorEvent) : NetActorStep (NetDriverState S) :=
  match stepNetDriver initUser st ev with
  | NetDriverRes.step s => s
  | NetDriverRes.deliver user cev => dispatchNetAction (handler user cev)

/-! ## 2. Formally Verified Capability Policy & Non-Amplification (`NetPolicy`, `NetOp`) -/

/-- Capability policy enforced on every `NetCap` endpoint: protocol rights, loopback vs.
external IPv4 scope, inclusive port range `[portMin, portMax]`, and live socket quota. -/
structure NetPolicy where
  allowTcpConnect : Bool
  allowTcpListen  : Bool
  allowUdp        : Bool
  allowExternal   : Bool
  portMin         : Nat
  portMax         : Nat
  maxSockets      : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Decode a 4-bit capability mask (`bit 0=tcpConnect, 1=tcpListen, 2=udp, 3=external`)
together with port range and socket quota into a `NetPolicy`. -/
def NetPolicy.ofMask (mask : Nat) (portMin portMax maxSockets : Nat) : NetPolicy :=
  { allowTcpConnect := (mask % 2) == 1
    allowTcpListen  := ((mask / 2) % 2) == 1
    allowUdp        := ((mask / 4) % 2) == 1
    allowExternal   := ((mask / 8) % 2) == 1
    portMin         := portMin
    portMax         := portMax
    maxSockets      := maxSockets }

/-- Encode a `NetPolicy`'s four boolean rights into the canonical 4-bit capability mask. -/
def NetPolicy.toMask (p : NetPolicy) : Nat :=
  (if p.allowTcpConnect then 1 else 0) +
  (if p.allowTcpListen  then 2 else 0) +
  (if p.allowUdp        then 4 else 0) +
  (if p.allowExternal   then 8 else 0)

/-- Whether a 32-bit host-byte-order IPv4 address belongs to the loopback block `127.0.0.0/8`. -/
def isLoopbackIp4 (ip4 : UInt32) : Bool :=
  (ip4 >>> (24 : UInt32)) == 127

theorem isLoopbackIp4_loopback : isLoopbackIp4 ipv4Loopback.toUInt32 = true := by
  decide

/-- Address admission under `p`: if `p.allowExternal = false`, only `127.0.0.0/8` is allowed. -/
def NetPolicy.addrAllowed (p : NetPolicy) (ip4 : UInt32) : Bool :=
  p.allowExternal || isLoopbackIp4 ip4

/-- Port admission under `p`: inclusive `[portMin, portMax]`, with ephemeral port `0`
permitted only when `allowEphemeralZero = true` (local bind/listen). -/
def NetPolicy.portAllowed (p : NetPolicy) (port : Nat) (allowEphemeralZero : Bool) : Bool :=
  if allowEphemeralZero && port == 0 then true
  else decide (p.portMin ≤ port ∧ port ≤ p.portMax)

/-- Policy-checked network operations. -/
inductive NetOp where
  | tcpConnect (dstIp4 : UInt32) (dstPort : Nat)
  | tcpListen  (bindIp4 : UInt32) (port : Nat)
  | udpBind    (bindIp4 : UInt32) (port : Nat)
  | udpSendTo  (dstIp4 : UInt32) (dstPort : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Fail-closed admission decision for `op` under policy `p` with `activeSockets` live sockets. -/
def NetPolicy.permits (p : NetPolicy) (op : NetOp) (activeSockets : Nat) : Bool :=
  match op with
  | .tcpConnect dstIp4 dstPort =>
    p.allowTcpConnect &&
    p.addrAllowed dstIp4 &&
    p.portAllowed dstPort false &&
    decide (activeSockets < p.maxSockets)
  | .tcpListen bindIp4 port =>
    p.allowTcpListen &&
    p.addrAllowed bindIp4 &&
    p.portAllowed port true &&
    decide (activeSockets < p.maxSockets)
  | .udpBind bindIp4 port =>
    p.allowUdp &&
    p.addrAllowed bindIp4 &&
    p.portAllowed port true &&
    decide (activeSockets < p.maxSockets)
  | .udpSendTo dstIp4 dstPort =>
    p.allowUdp &&
    p.addrAllowed dstIp4 &&
    p.portAllowed dstPort false

/-- Fail-closed delegation check: `parent` may mint `child` iff `child` never amplifies any
boolean right, never widens `[portMin, portMax]`, and never raises `maxSockets`. -/
def NetPolicy.canMint (parent child : NetPolicy) : Bool :=
  (!child.allowTcpConnect || parent.allowTcpConnect) &&
  (!child.allowTcpListen || parent.allowTcpListen) &&
  (!child.allowUdp || parent.allowUdp) &&
  (!child.allowExternal || parent.allowExternal) &&
  decide (parent.portMin ≤ child.portMin) &&
  decide (child.portMax ≤ parent.portMax) &&
  decide (child.maxSockets ≤ parent.maxSockets)

/-- 4-bit capability mask roundtrip: decoding `mask < 16` and re-encoding recovers `mask`. -/
theorem NetPolicy.toMask_ofMask (mask portMin portMax maxSocks : Nat) (h : mask < 16) :
    (NetPolicy.ofMask mask portMin portMax maxSocks).toMask = mask := by
  unfold NetPolicy.toMask NetPolicy.ofMask
  have hb0 : mask % 2 = 0 ∨ mask % 2 = 1 := by omega
  have hb1 : (mask / 2) % 2 = 0 ∨ (mask / 2) % 2 = 1 := by omega
  have hb2 : (mask / 4) % 2 = 0 ∨ (mask / 4) % 2 = 1 := by omega
  have hb3 : (mask / 8) % 2 = 0 ∨ (mask / 8) % 2 = 1 := by omega
  rcases hb0 with h0 | h0 <;>
  rcases hb1 with h1 | h1 <;>
  rcases hb2 with h2 | h2 <;>
  rcases hb3 with h3 | h3 <;>
  (simp [h0, h1, h2, h3]; omega)

/-- Delegation reflexivity: any policy may mint an identical copy of itself. -/
theorem NetPolicy.canMint_refl (p : NetPolicy) : p.canMint p = true := by
  unfold NetPolicy.canMint
  cases p.allowTcpConnect <;>
  cases p.allowTcpListen <;>
  cases p.allowUdp <;>
  cases p.allowExternal <;>
  simp

/-- Delegation transitivity: chained `mintCap` delegations stay strictly attenuated. -/
theorem NetPolicy.canMint_trans {a b c : NetPolicy}
    (hab : a.canMint b = true) (hbc : b.canMint c = true) :
    a.canMint c = true := by
  unfold NetPolicy.canMint at hab hbc ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hab hbc ⊢
  rcases hab with ⟨⟨⟨⟨⟨⟨hac1, hal1⟩, hau1⟩, hae1⟩, hpmin1⟩, hpmax1⟩, hsock1⟩
  rcases hbc with ⟨⟨⟨⟨⟨⟨hac2, hal2⟩, hau2⟩, hae2⟩, hpmin2⟩, hpmax2⟩, hsock2⟩
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · cases hc : c.allowTcpConnect with
    | false => exact Or.inl rfl
    | true =>
      rw [hc] at hac2
      have hb : b.allowTcpConnect = true := by cases hac2 with | inl h => contradiction | inr h => exact h
      rw [hb] at hac1
      exact Or.inr (by cases hac1 with | inl h => contradiction | inr h => exact h)
  · cases hl : c.allowTcpListen with
    | false => exact Or.inl rfl
    | true =>
      rw [hl] at hal2
      have hb : b.allowTcpListen = true := by cases hal2 with | inl h => contradiction | inr h => exact h
      rw [hb] at hal1
      exact Or.inr (by cases hal1 with | inl h => contradiction | inr h => exact h)
  · cases hu : c.allowUdp with
    | false => exact Or.inl rfl
    | true =>
      rw [hu] at hau2
      have hb : b.allowUdp = true := by cases hau2 with | inl h => contradiction | inr h => exact h
      rw [hb] at hau1
      exact Or.inr (by cases hau1 with | inl h => contradiction | inr h => exact h)
  · cases he : c.allowExternal with
    | false => exact Or.inl rfl
    | true =>
      rw [he] at hae2
      have hb : b.allowExternal = true := by cases hae2 with | inl h => contradiction | inr h => exact h
      rw [hb] at hae1
      exact Or.inr (by cases hae1 with | inl h => contradiction | inr h => exact h)
  · omega
  · omega
  · omega

private theorem NetPolicy.addrAllowed_mono {parent child : NetPolicy} {ip : UInt32}
    (hext : child.allowExternal = false ∨ parent.allowExternal = true)
    (hallow : child.addrAllowed ip = true) :
    parent.addrAllowed ip = true := by
  unfold NetPolicy.addrAllowed at hallow ⊢
  simp only [Bool.or_eq_true] at hallow ⊢
  rcases hallow with hc | hlo
  · rcases hext with hcf | hpt
    · rw [hc] at hcf; contradiction
    · exact Or.inl hpt
  · exact Or.inr hlo

private theorem NetPolicy.portAllowed_mono {parent child : NetPolicy} {port : Nat} {eph : Bool}
    (hpmin : parent.portMin ≤ child.portMin)
    (hpmax : child.portMax ≤ parent.portMax)
    (hallow : child.portAllowed port eph = true) :
    parent.portAllowed port eph = true := by
  unfold NetPolicy.portAllowed at hallow ⊢
  cases h0 : (eph && (port == 0)) with
  | true => rfl
  | false =>
    simp only [h0, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hallow ⊢
    omega

/-- **Capability Non-Amplification Theorem:** any operation permitted by a minted child policy
`child` (`parent.canMint child = true`) is already permitted by `parent` at the same active
socket count. -/
theorem NetPolicy.canMint_non_amplification {parent child : NetPolicy} {op : NetOp} {active : Nat}
    (hmint : parent.canMint child = true)
    (hperm : child.permits op active = true) :
    parent.permits op active = true := by
  unfold NetPolicy.canMint at hmint
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmint
  rcases hmint with ⟨⟨⟨⟨⟨⟨hac, hal⟩, hau⟩, hae⟩, hpmin⟩, hpmax⟩, hsock⟩
  cases op with
  | tcpConnect dstIp4 dstPort =>
    unfold NetPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hperm ⊢
    rcases hperm with ⟨⟨⟨hc, haddr⟩, hport⟩, hact⟩
    refine ⟨⟨⟨?_, addrAllowed_mono hae haddr⟩, portAllowed_mono hpmin hpmax hport⟩, by omega⟩
    rcases hac with hcf | hpt
    · rw [hc] at hcf; contradiction
    · exact hpt
  | tcpListen bindIp4 port =>
    unfold NetPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hperm ⊢
    rcases hperm with ⟨⟨⟨hl, haddr⟩, hport⟩, hact⟩
    refine ⟨⟨⟨?_, addrAllowed_mono hae haddr⟩, portAllowed_mono hpmin hpmax hport⟩, by omega⟩
    rcases hal with hlf | hpt
    · rw [hl] at hlf; contradiction
    · exact hpt
  | udpBind bindIp4 port =>
    unfold NetPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hperm ⊢
    rcases hperm with ⟨⟨⟨hu, haddr⟩, hport⟩, hact⟩
    refine ⟨⟨⟨?_, addrAllowed_mono hae haddr⟩, portAllowed_mono hpmin hpmax hport⟩, by omega⟩
    rcases hau with huf | hpt
    · rw [hu] at huf; contradiction
    · exact hpt
  | udpSendTo dstIp4 dstPort =>
    unfold NetPolicy.permits at hperm ⊢
    simp only [Bool.and_eq_true] at hperm ⊢
    rcases hperm with ⟨⟨hu, haddr⟩, hport⟩
    refine ⟨⟨?_, addrAllowed_mono hae haddr⟩, portAllowed_mono hpmin hpmax hport⟩
    rcases hau with huf | hpt
    · rw [hu] at huf; contradiction
    · exact hpt

/-- **Loopback Confinement (TCP connect):** without `allowExternal`, any non-`127.0.0.0/8`
destination address is unconditionally denied. -/
theorem NetPolicy.loopbackOnly_confines_connect (p : NetPolicy) (ip : UInt32) (port active : Nat)
    (hnoExt : p.allowExternal = false) (hnonLo : isLoopbackIp4 ip = false) :
    p.permits (.tcpConnect ip port) active = false := by
  simp [NetPolicy.permits, NetPolicy.addrAllowed, hnoExt, hnonLo]

/-- **Loopback Confinement (UDP sendTo):** without `allowExternal`, any non-`127.0.0.0/8`
datagram target is unconditionally denied. -/
theorem NetPolicy.loopbackOnly_confines_udpSend (p : NetPolicy) (ip : UInt32) (port active : Nat)
    (hnoExt : p.allowExternal = false) (hnonLo : isLoopbackIp4 ip = false) :
    p.permits (.udpSendTo ip port) active = false := by
  simp [NetPolicy.permits, NetPolicy.addrAllowed, hnoExt, hnonLo]

/-- **Port-Range Confinement (TCP connect):** any destination port outside `[portMin, portMax]`
is unconditionally denied (including port `0`). -/
theorem NetPolicy.portRange_confines_connect (p : NetPolicy) (ip : UInt32) (port active : Nat)
    (hout : port < p.portMin ∨ p.portMax < port) :
    p.permits (.tcpConnect ip port) active = false := by
  have hnot : ¬ (p.portMin ≤ port ∧ port ≤ p.portMax) := by omega
  simp [NetPolicy.permits, NetPolicy.portAllowed, hnot]

/-- **Zero-Authority Confinement:** a policy with no protocol bits enabled denies every
network operation at every socket count. -/
theorem NetPolicy.empty_denies_all (p : NetPolicy)
    (hc : p.allowTcpConnect = false) (hl : p.allowTcpListen = false) (hu : p.allowUdp = false)
    (op : NetOp) (active : Nat) :
    p.permits op active = false := by
  cases op <;> simp [NetPolicy.permits, hc, hl, hu]

/-- **Socket Quota Enforcement:** once `active ≥ p.maxSockets`, all socket-creating operations
(`tcpConnect`, `tcpListen`, `udpBind`) are denied. -/
theorem NetPolicy.socketQuota_enforced (p : NetPolicy) (ip : UInt32) (port active : Nat)
    (hfull : active ≥ p.maxSockets) :
    p.permits (.tcpConnect ip port) active = false ∧
    p.permits (.tcpListen ip port) active = false ∧
    p.permits (.udpBind ip port) active = false := by
  have hnot : ¬ (active < p.maxSockets) := by omega
  simp [NetPolicy.permits, hnot]

/-! ## 3. Verified RFC 9293 TCP Connection Lifecycle State Machine -/

/-- All 11 RFC 9293 TCP connection states. -/
inductive TcpState where
  | closed
  | listen
  | synSent
  | synReceived
  | established
  | finWait1
  | finWait2
  | closeWait
  | closing
  | lastAck
  | timeWait
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- TCP lifecycle events driving RFC 9293 transitions. -/
inductive TcpEvent where
  | passiveOpen
  | activeOpen
  | recvSyn
  | recvSynAck
  | recvAck
  | appSend
  | appRecv
  | appClose
  | recvFin
  | recvRst
  | timeout2Msl
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- States in which the local application may transmit payload bytes (`ESTABLISHED`, `CLOSE-WAIT`). -/
def TcpState.canSendData : TcpState → Bool
  | .established | .closeWait => true
  | _ => false

/-- States in which the local application may receive payload bytes
(`ESTABLISHED`, `FIN-WAIT-1`, `FIN-WAIT-2`). -/
def TcpState.canRecvData : TcpState → Bool
  | .established | .finWait1 | .finWait2 => true
  | _ => false

/-- Total RFC 9293 TCP state transition function (`none` denotes an illegal/rejected event). -/
def tcpStep (s : TcpState) (ev : TcpEvent) : Option TcpState :=
  match s, ev with
  | .closed, .passiveOpen      => some .listen
  | .closed, .activeOpen       => some .synSent
  | .listen, .recvSyn          => some .synReceived
  | .listen, .activeOpen       => some .synSent
  | .listen, .appClose         => some .closed
  | .listen, .recvRst          => some .closed
  | .synSent, .recvSynAck      => some .established
  | .synSent, .recvSyn         => some .synReceived
  | .synSent, .appClose        => some .closed
  | .synSent, .recvRst         => some .closed
  | .synReceived, .recvAck     => some .established
  | .synReceived, .appClose    => some .finWait1
  | .synReceived, .recvRst     => some .closed
  | .established, .appSend     => some .established
  | .established, .appRecv     => some .established
  | .established, .appClose    => some .finWait1
  | .established, .recvFin     => some .closeWait
  | .established, .recvRst     => some .closed
  | .finWait1, .appRecv        => some .finWait1
  | .finWait1, .recvAck        => some .finWait2
  | .finWait1, .recvFin        => some .closing
  | .finWait1, .recvRst        => some .closed
  | .finWait2, .appRecv        => some .finWait2
  | .finWait2, .recvFin        => some .timeWait
  | .finWait2, .recvRst        => some .closed
  | .closeWait, .appSend       => some .closeWait
  | .closeWait, .appClose      => some .lastAck
  | .closeWait, .recvRst       => some .closed
  | .closing, .recvAck         => some .timeWait
  | .closing, .recvRst         => some .closed
  | .lastAck, .recvAck         => some .closed
  | .lastAck, .recvRst         => some .closed
  | .timeWait, .timeout2Msl    => some .closed
  | .timeWait, .recvRst        => some .closed
  | _, _                       => none

/-- Execute a finite trace of TCP events from initial state `s`, failing closed on the first
illegal event. -/
def tcpSteps (s : TcpState) : List TcpEvent → Option TcpState
  | [] => some s
  | ev :: rest =>
    match tcpStep s ev with
    | none => none
    | some s' => tcpSteps s' rest

/-- Compositionality of multi-step TCP traces. -/
theorem tcpSteps_append (s : TcpState) (evs₁ evs₂ : List TcpEvent) :
    tcpSteps s (evs₁ ++ evs₂) = (tcpSteps s evs₁).bind (fun s' => tcpSteps s' evs₂) := by
  induction evs₁ generalizing s with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, tcpSteps]
    cases tcpStep s ev with
    | none => rfl
    | some s' => exact ih s'

/-- Data transfer is rejected in the `CLOSED` state. -/
theorem tcpStep_closed_rejects_data :
    tcpStep .closed .appSend = none ∧ tcpStep .closed .appRecv = none :=
  ⟨rfl, rfl⟩

/-- Sending application data requires `canSendData = true` and preserves the connection state. -/
theorem tcpStep_send_requires_canSend {s s' : TcpState}
    (h : tcpStep s .appSend = some s') :
    s.canSendData = true ∧ s' = s := by
  cases s <;> simp [tcpStep, TcpState.canSendData] at h ⊢
  · exact h.symm
  · exact h.symm

/-- Receiving application data requires `canRecvData = true` and preserves the connection state. -/
theorem tcpStep_recv_requires_canRecv {s s' : TcpState}
    (h : tcpStep s .appRecv = some s') :
    s.canRecvData = true ∧ s' = s := by
  cases s <;> simp [tcpStep, TcpState.canRecvData] at h ⊢
  · exact h.symm
  · exact h.symm
  · exact h.symm

/-- Receiving a `RST` segment aborts every non-`CLOSED` connection directly to `CLOSED`. -/
theorem tcpStep_rst_always_closes {s : TcpState} (hne : s ≠ .closed) :
    tcpStep s .recvRst = some .closed := by
  cases s with
  | closed => exact absurd rfl hne
  | _ => rfl

/-- Standard active client 3-way handshake reaches `ESTABLISHED`. -/
theorem tcp_client_handshake_established :
    tcpSteps .closed [.activeOpen, .recvSynAck] = some .established := rfl

/-- Standard passive server 3-way handshake reaches `ESTABLISHED`. -/
theorem tcp_server_handshake_established :
    tcpSteps .closed [.passiveOpen, .recvSyn, .recvAck] = some .established := rfl

/-- Standard active close trajectory (`FIN-WAIT-1 -> FIN-WAIT-2 -> TIME-WAIT -> CLOSED`). -/
theorem tcp_active_close_reaches_closed :
    tcpSteps .established [.appClose, .recvAck, .recvFin, .timeout2Msl] = some .closed := rfl

/-- Standard passive close trajectory (`CLOSE-WAIT -> LAST-ACK -> CLOSED`). -/
theorem tcp_passive_close_reaches_closed :
    tcpSteps .established [.recvFin, .appClose, .recvAck] = some .closed := rfl

/-- Simultaneous open (`CLOSED -> SYN-SENT -> SYN-RECEIVED -> ESTABLISHED`). -/
theorem tcp_simultaneous_open_established :
    tcpSteps .closed [.activeOpen, .recvSyn, .recvAck] = some .established := rfl

/-- Simultaneous close (`ESTABLISHED -> FIN-WAIT-1 -> CLOSING -> TIME-WAIT -> CLOSED`). -/
theorem tcp_simultaneous_close_reaches_closed :
    tcpSteps .established [.appClose, .recvFin, .recvAck, .timeout2Msl] = some .closed := rfl

/-! ## 4. Verified HTTP/1.1 Request & Response Framing Codec -/

/-- Supported HTTP/1.1 request methods. -/
inductive HttpMethod where
  | get
  | post
  | put
  | delete
  | head
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Canonical wire spelling of an `HttpMethod`. -/
def HttpMethod.toString : HttpMethod → String
  | .get    => "GET"
  | .post   => "POST"
  | .put    => "PUT"
  | .delete => "DELETE"
  | .head   => "HEAD"

/-- Parse an exact uppercase HTTP/1.1 method token. -/
def HttpMethod.ofString? : String → Option HttpMethod
  | "GET"    => some .get
  | "POST"   => some .post
  | "PUT"    => some .put
  | "DELETE" => some .delete
  | "HEAD"   => some .head
  | _        => none

/-- Method token roundtrip. -/
theorem HttpMethod.ofString_toString (m : HttpMethod) :
    HttpMethod.ofString? m.toString = some m := by
  cases m <;> rfl

/-- Single HTTP/1.1 header `(name, value)` pair (`name: value\r\n`). -/
structure HttpHeader where
  name  : String
  value : String
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Parsed or constructed HTTP/1.1 request message. -/
structure HttpRequest where
  method  : HttpMethod
  path    : String
  headers : List HttpHeader
  body    : String
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Parsed or constructed HTTP/1.1 response message. -/
structure HttpResponse where
  statusCode : Nat
  reason     : String
  headers    : List HttpHeader
  body       : String
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-! ### Character Classes & Well-Formedness Predicates (CRLF-Injection Defense) -/

/-- Printable character check (`≥ ' '` and `≠ DEL`): forbids all ASCII control chars including
`'\r'` (13), `'\n'` (10), and `'\0'` (0), while permitting spaces in header values and reasons. -/
def isNoCtrlChar (c : Char) : Bool :=
  decide (32 ≤ c.toNat) && decide (c.toNat ≠ 127)

/-- Visible non-space, non-control character check (`> ' '` and `≠ DEL`): forbids ASCII control
chars (`'\r'`, `'\n'`, `'\t'`, `'\0'`, DEL) and `' '`. -/
def isNoCtrlNoSpaceChar (c : Char) : Bool :=
  decide (33 ≤ c.toNat) && decide (c.toNat ≠ 127)

/-- Header field-name character check: visible non-space, non-control, and not `':'`. -/
def isValidHeaderNameChar (c : Char) : Bool :=
  isNoCtrlNoSpaceChar c && (c != ':')

/-- Every character in `s` is non-control (`32 ≤ c.toNat ∧ c.toNat ≠ 127`, forbidding CR/LF). -/
def NoCtrl (s : String) : Prop :=
  ∀ c ∈ s.toList, 32 ≤ c.toNat ∧ c.toNat ≠ 127

/-- Every character in `s` is non-control and non-space (`33 ≤ c.toNat ∧ c.toNat ≠ 127`),
forbidding CR/LF injection and whitespace delimiter confusion. -/
def NoCtrlNoSpace (s : String) : Prop :=
  ∀ c ∈ s.toList, 33 ≤ c.toNat ∧ c.toNat ≠ 127

/-- Well-formed HTTP/1.1 header: non-empty field name without control chars, spaces, or `':'`,
and control-free value (zero CR/LF injection). -/
def ValidHeader (h : HttpHeader) : Prop :=
  h.name ≠ "" ∧
  NoCtrlNoSpace h.name ∧
  (∀ c ∈ h.name.toList, c ≠ ':') ∧
  NoCtrl h.value

/-- Well-formed HTTP/1.1 request: non-empty request target free of control chars and spaces,
and every header well-formed (forbids request-line and header CRLF smuggling). -/
def HttpRequest.WellFormed (req : HttpRequest) : Prop :=
  req.path ≠ "" ∧
  NoCtrlNoSpace req.path ∧
  ∀ h ∈ req.headers, ValidHeader h

/-- Well-formed HTTP/1.1 response: 3-digit RFC 9110 status code (`100..999`), control-free
reason phrase, and every header well-formed (forbids response splitting). -/
def HttpResponse.WellFormed (resp : HttpResponse) : Prop :=
  100 ≤ resp.statusCode ∧ resp.statusCode ≤ 999 ∧
  NoCtrl resp.reason ∧
  ∀ h ∈ resp.headers, ValidHeader h

/-! ### Total Structurally Recursive CRLF Framing & Parsing Primitives -/

/-- Split `cs` at the first `"\r\n"`, failing closed on bare `'\r'` or bare `'\n'` to prevent
HTTP request/response smuggling. -/
def splitCrlf : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if c == '\r' then
      match rest with
      | '\n' :: tail => some ([], tail)
      | _ => none
    else if c == '\n' then
      none
    else
      match splitCrlf rest with
      | none => none
      | some (line, tail) => some (c :: line, tail)

/-- Split `cs` at the first occurrence of `sep`. -/
def splitChar (sep : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if c == sep then
      some ([], rest)
    else
      match splitChar sep rest with
      | none => none
      | some (lhs, rhs) => some (c :: lhs, rhs)

/-- Encode a single decimal digit `0..9` as its ASCII character `'0'..'9'`. -/
def digitChar (d : Nat) : Char :=
  Char.ofNat (48 + d)

/-- Decode a single ASCII decimal digit `'0'..'9'`. -/
def parseDigit? (c : Char) : Option Nat :=
  if decide (48 ≤ c.toNat) && decide (c.toNat ≤ 57) then
    some (c.toNat - 48)
  else
    none

/-- Format an HTTP/1.1 3-digit status code into three ASCII digits. -/
def formatStatusCodeChars (code : Nat) : List Char :=
  [digitChar ((code / 100) % 10), digitChar ((code / 10) % 10), digitChar (code % 10)]

/-- Format an HTTP/1.1 3-digit status code as a `String`. -/
def formatStatusCode (code : Nat) : String :=
  String.ofList (formatStatusCodeChars code)

/-- Parse an exact 3-digit RFC 9112 status code (`100..999`). -/
def parseStatusCodeExact : List Char → Option Nat
  | [c2, c1, c0] =>
    match parseDigit? c2, parseDigit? c1, parseDigit? c0 with
    | some d2, some d1, some d0 =>
      let code := d2 * 100 + d1 * 10 + d0
      if 100 ≤ code then some code else none
    | _, _, _ => none
  | _ => none

/-- Format one header line `"name: value\r\n"` as characters. -/
def formatHeaderChars (h : HttpHeader) : List Char :=
  h.name.toList ++ [':', ' '] ++ h.value.toList ++ ['\r', '\n']

/-- Format a list of HTTP/1.1 headers as characters. -/
def formatHeadersChars : List HttpHeader → List Char
  | [] => []
  | h :: hs => formatHeaderChars h ++ formatHeadersChars hs

/-- Parse a single header line `"name: value"` (without trailing CRLF), enforcing
`isValidHeaderNameChar` on non-empty `name` and `isNoCtrlChar` on `value`. -/
def parseHeaderLine (line : List Char) : Option HttpHeader :=
  match splitChar ':' line with
  | none => none
  | some (nameChars, rest) =>
    if nameChars.isEmpty || !nameChars.all isValidHeaderNameChar then
      none
    else
      match rest with
      | ' ' :: valChars =>
        if valChars.all isNoCtrlChar then
          some { name := String.ofList nameChars, value := String.ofList valChars }
        else
          none
      | _ => none

private theorem splitCrlf_length_lt {cs line rest : List Char}
    (h : splitCrlf cs = some (line, rest)) : rest.length < cs.length := by
  induction cs generalizing line with
  | nil => simp [splitCrlf] at h
  | cons c xs ih =>
    unfold splitCrlf at h
    by_cases hcr : c == '\r'
    · simp only [hcr, ↓reduceIte] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        simp only [List.length_cons]
        omega
      · simp at h
    · simp only [hcr, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlf : c == '\n'
      · simp [hlf] at h
      · simp only [hlf, Bool.false_eq_true, ↓reduceIte] at h
        cases hsub : splitCrlf xs with
        | none => simp [hsub] at h
        | some p =>
          rw [hsub] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have hlt := ih hsub
          simp only [List.length_cons]
          omega

/-- Parse CRLF-terminated HTTP/1.1 headers up to the terminating blank line `"\r\n"`,
returning `(headers, remainingBodyChars)`. -/
def parseHeaders (cs : List Char) : Option (List HttpHeader × List Char) :=
  match _h : splitCrlf cs with
  | none => none
  | some ([], rest) => some ([], rest)
  | some (line, rest) =>
    match parseHeaderLine line with
    | none => none
    | some hdr =>
      match parseHeaders rest with
      | none => none
      | some (hdrs, body) => some (hdr :: hdrs, body)
termination_by cs.length
decreasing_by exact splitCrlf_length_lt _h

/-- Format an HTTP/1.1 request into CRLF-framed wire characters. -/
def formatHttpRequestChars (req : HttpRequest) : List Char :=
  req.method.toString.toList ++ [' '] ++ req.path.toList ++ " HTTP/1.1\r\n".toList ++
  formatHeadersChars req.headers ++ ['\r', '\n'] ++ req.body.toList

/-- Format an HTTP/1.1 request into a CRLF-framed wire `String`. -/
def formatHttpRequest (req : HttpRequest) : String :=
  String.ofList (formatHttpRequestChars req)

/-- Parse a CRLF-framed HTTP/1.1 request wire `String`. Fails closed on bare CR/LF,
unknown methods, empty/malformed targets, non-`HTTP/1.1` versions, or invalid headers. -/
def parseHttpRequest (raw : String) : Option HttpRequest :=
  match splitCrlf raw.toList with
  | none => none
  | some (reqLine, afterReqLine) =>
    match splitChar ' ' reqLine with
    | none => none
    | some (methodChars, afterMethod) =>
      match splitChar ' ' afterMethod with
      | none => none
      | some (pathChars, verChars) =>
        match HttpMethod.ofString? (String.ofList methodChars) with
        | none => none
        | some m =>
          if pathChars.isEmpty || !pathChars.all isNoCtrlNoSpaceChar ||
             verChars != "HTTP/1.1".toList then
            none
          else
            match parseHeaders afterReqLine with
            | none => none
            | some (hdrs, bodyChars) =>
              some { method  := m
                     path    := String.ofList pathChars
                     headers := hdrs
                     body    := String.ofList bodyChars }

/-- Format an HTTP/1.1 response into CRLF-framed wire characters. -/
def formatHttpResponseChars (resp : HttpResponse) : List Char :=
  "HTTP/1.1 ".toList ++ formatStatusCodeChars resp.statusCode ++ [' '] ++
  resp.reason.toList ++ ['\r', '\n'] ++
  formatHeadersChars resp.headers ++ ['\r', '\n'] ++ resp.body.toList

/-- Format an HTTP/1.1 response into a CRLF-framed wire `String`. -/
def formatHttpResponse (resp : HttpResponse) : String :=
  String.ofList (formatHttpResponseChars resp)

/-- Parse a CRLF-framed HTTP/1.1 response wire `String`. Fails closed on bare CR/LF,
non-`HTTP/1.1` versions, non-3-digit status codes, control chars in reasons, or invalid headers. -/
def parseHttpResponse (raw : String) : Option HttpResponse :=
  match splitCrlf raw.toList with
  | none => none
  | some (statusLine, afterStatusLine) =>
    match splitChar ' ' statusLine with
    | none => none
    | some (verChars, afterVer) =>
      if verChars != "HTTP/1.1".toList then
        none
      else
        match splitChar ' ' afterVer with
        | none => none
        | some (codeChars, reasonChars) =>
          match parseStatusCodeExact codeChars with
          | none => none
          | some code =>
            if !reasonChars.all isNoCtrlChar then
              none
            else
              match parseHeaders afterStatusLine with
              | none => none
              | some (hdrs, bodyChars) =>
                some { statusCode := code
                       reason     := String.ofList reasonChars
                       headers    := hdrs
                       body       := String.ofList bodyChars }

/-! ### HTTP/1.1 Framing Roundtrip & Rejection Proofs -/

private theorem noCrlf_of_ge32 {c : Char} (h : 32 ≤ c.toNat) : c ≠ '\r' ∧ c ≠ '\n' := by
  have hcr : ('\r').toNat = 13 := rfl
  have hlf : ('\n').toNat = 10 := rfl
  refine ⟨fun heq => by rw [heq] at h; omega, fun heq => by rw [heq] at h; omega⟩

private theorem noSpace_of_ge33 {c : Char} (h : 33 ≤ c.toNat) : c ≠ ' ' := by
  have hsp : (' ').toNat = 32 := rfl
  intro heq
  rw [heq] at h
  omega

private theorem splitCrlf_append (line tail : List Char)
    (hno : ∀ c ∈ line, c ≠ '\r' ∧ c ≠ '\n') :
    splitCrlf (line ++ '\r' :: '\n' :: tail) = some (line, tail) := by
  induction line with
  | nil => rfl
  | cons c cs ih =>
    have ⟨hcr, hlf⟩ := hno c (List.mem_cons_self ..)
    have hrest : ∀ x ∈ cs, x ≠ '\r' ∧ x ≠ '\n' := fun x hx => hno x (List.mem_cons_of_mem c hx)
    simp only [List.cons_append, splitCrlf, beq_iff_eq, hcr, hlf, ↓reduceIte, ih hrest]

private theorem splitCrlf_prefix_of_noCrlf (pre rest : List Char)
    (hno : ∀ c ∈ pre, c ≠ '\r' ∧ c ≠ '\n') :
    ∀ {line tail : List Char},
      splitCrlf (pre ++ rest) = some (line, tail) →
      ∃ restLine, line = pre ++ restLine ∧ splitCrlf rest = some (restLine, tail) := by
  induction pre with
  | nil =>
    intro line tail h
    exact ⟨line, rfl, h⟩
  | cons c cs ih =>
    intro line tail h
    have ⟨hcr, hlf⟩ := hno c (List.mem_cons_self ..)
    have hrest : ∀ x ∈ cs, x ≠ '\r' ∧ x ≠ '\n' := fun x hx => hno x (List.mem_cons_of_mem c hx)
    simp only [List.cons_append, splitCrlf, beq_iff_eq, hcr, hlf, ↓reduceIte] at h
    cases hsub : splitCrlf (cs ++ rest) with
    | none => simp [hsub] at h
    | some p =>
      rw [hsub] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases ih hrest hsub with ⟨restLine, hline, htail⟩
      exact ⟨restLine, by simp [hline], htail⟩

private theorem splitChar_append (sep : Char) (lhs rhs : List Char)
    (hno : ∀ c ∈ lhs, c ≠ sep) :
    splitChar sep (lhs ++ sep :: rhs) = some (lhs, rhs) := by
  induction lhs with
  | nil => simp [splitChar]
  | cons c cs ih =>
    have hne := hno c (List.mem_cons_self ..)
    have hrest : ∀ x ∈ cs, x ≠ sep := fun x hx => hno x (List.mem_cons_of_mem c hx)
    simp only [List.cons_append, splitChar, beq_iff_eq, hne, ↓reduceIte, ih hrest]

private theorem parseDigit?_digitChar {d : Nat} (hd : d < 10) :
    parseDigit? (digitChar d) = some d := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | _ + 10 => omega

private theorem digitChar_ge33 {d : Nat} (hd : d < 10) :
    33 ≤ (digitChar d).toNat ∧ (digitChar d).toNat ≠ 127 := by
  match d with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | 8 => decide
  | 9 => decide
  | _ + 10 => omega

private theorem parseStatusCodeExact_formatStatusCodeChars {code : Nat}
    (hlo : 100 ≤ code) (hhi : code ≤ 999) :
    parseStatusCodeExact (formatStatusCodeChars code) = some code := by
  unfold formatStatusCodeChars parseStatusCodeExact
  dsimp only
  have h2 : (code / 100) % 10 < 10 := by omega
  have h1 : (code / 10) % 10 < 10 := by omega
  have h0 : code % 10 < 10 := by omega
  rw [parseDigit?_digitChar h2, parseDigit?_digitChar h1, parseDigit?_digitChar h0]
  dsimp only
  have heq : (code / 100) % 10 * 100 + (code / 10) % 10 * 10 + code % 10 = code := by omega
  simp [heq, hlo]

private theorem formatHeaderLine_roundtrip (h : HttpHeader) (hval : ValidHeader h) :
    parseHeaderLine (h.name.toList ++ [':', ' '] ++ h.value.toList) = some h := by
  rcases hval with ⟨hne, hnameNo, hnameColon, hvalNo⟩
  unfold parseHeaderLine
  have hsplit : splitChar ':' (h.name.toList ++ ':' :: ' ' :: h.value.toList) =
      some (h.name.toList, ' ' :: h.value.toList) :=
    splitChar_append ':' h.name.toList (' ' :: h.value.toList) hnameColon
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hsplit ⊢
  rw [hsplit]
  dsimp only
  have hnotEmpty : h.name.toList.isEmpty = false := by
    cases hl : h.name.toList with
    | nil =>
      have : h.name = "" := by
        rw [← String.ofList_toList (s := h.name), hl]
      exact absurd this hne
    | cons _ _ => rfl
  have hnameAll : h.name.toList.all isValidHeaderNameChar = true := by
    rw [List.all_eq_true]
    intro c hc
    have ⟨hge, hdel⟩ := hnameNo c hc
    have hcol := hnameColon c hc
    simp [isValidHeaderNameChar, isNoCtrlNoSpaceChar, hge, hdel, hcol]
  have hvalAll : h.value.toList.all isNoCtrlChar = true := by
    rw [List.all_eq_true]
    intro c hc
    have ⟨hge, hdel⟩ := hvalNo c hc
    simp [isNoCtrlChar, hge, hdel]
  simp only [hnotEmpty, hnameAll, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    hvalAll, String.ofList_toList]

private theorem parseHeaders_formatHeadersChars (hdrs : List HttpHeader) (body : List Char)
    (hwf : ∀ h ∈ hdrs, ValidHeader h) :
    parseHeaders (formatHeadersChars hdrs ++ '\r' :: '\n' :: body) = some (hdrs, body) := by
  induction hdrs with
  | nil =>
    unfold formatHeadersChars
    simp only [List.nil_append]
    rw [parseHeaders]
    rfl
  | cons h hs ih =>
    have hh : ValidHeader h := hwf h (List.mem_cons_self ..)
    have hhs : ∀ x ∈ hs, ValidHeader x := fun x hx => hwf x (List.mem_cons_of_mem h hx)
    have hlineNoCrlf : ∀ c ∈ (h.name.toList ++ [':', ' '] ++ h.value.toList), c ≠ '\r' ∧ c ≠ '\n' := by
      rcases hh with ⟨_, hnameNo, _, hvalNo⟩
      intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with (hc | rfl | rfl) | hc
      · exact noCrlf_of_ge32 (by have := (hnameNo c hc).1; omega)
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
      · exact noCrlf_of_ge32 (hvalNo c hc).1
    have hlineNonEmpty : h.name.toList ++ [':', ' '] ++ h.value.toList ≠ [] := by
      rcases hh with ⟨hne, _, _, _⟩
      intro hempty
      have hn : h.name.toList = [] := by
        cases hl : h.name.toList with
        | nil => rfl
        | cons _ _ => rw [hl] at hempty; simp at hempty
      have : h.name = "" := by rw [← String.ofList_toList (s := h.name), hn]
      exact hne this
    unfold formatHeadersChars formatHeaderChars
    have hassoc :
        (h.name.toList ++ [':', ' '] ++ h.value.toList ++ ['\r', '\n']) ++
          formatHeadersChars hs ++ '\r' :: '\n' :: body =
        (h.name.toList ++ [':', ' '] ++ h.value.toList) ++
          '\r' :: '\n' :: (formatHeadersChars hs ++ '\r' :: '\n' :: body) := by
      simp [List.append_assoc]
    rw [List.append_assoc, ← List.append_assoc (h.name.toList ++ [':', ' '] ++ h.value.toList ++ ['\r', '\n']),
      hassoc]
    rw [parseHeaders]
    have hsplit := splitCrlf_append (h.name.toList ++ [':', ' '] ++ h.value.toList)
      (formatHeadersChars hs ++ '\r' :: '\n' :: body) hlineNoCrlf
    split
    · rename_i heq; rw [hsplit] at heq; cases heq
    · rename_i rest heq
      rw [hsplit] at heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      exact absurd heq.1 hlineNonEmpty
    · rename_i line rest heq
      rw [hsplit] at heq
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rw [formatHeaderLine_roundtrip h hh]
      dsimp only
      rw [ih hhs]

private theorem method_toString_noCtrlNoSpace (m : HttpMethod) :
    NoCtrlNoSpace m.toString := by
  cases m <;> intro c hc <;> simp [HttpMethod.toString] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **HTTP/1.1 Request Framing Roundtrip Theorem:** every well-formed `HttpRequest` formats
and parses back losslessly with exact method, path, headers, and arbitrary body. -/
theorem parseHttpRequest_formatHttpRequest (req : HttpRequest) (hwf : req.WellFormed) :
    parseHttpRequest (formatHttpRequest req) = some req := by
  rcases req with ⟨m, path, hdrs, body⟩
  rcases hwf with ⟨hpathNe, hpathNo, hhdrsWf⟩
  unfold parseHttpRequest formatHttpRequest formatHttpRequestChars
  rw [String.toList_ofList]
  have hmNo := method_toString_noCtrlNoSpace m
  have hreqLine :
      m.toString.toList ++ [' '] ++ path.toList ++ " HTTP/1.1\r\n".toList ++
        formatHeadersChars hdrs ++ ['\r', '\n'] ++ body.toList =
      (m.toString.toList ++ [' '] ++ path.toList ++ [' '] ++ "HTTP/1.1".toList) ++
        '\r' :: '\n' :: (formatHeadersChars hdrs ++ '\r' :: '\n' :: body.toList) := by
    have hlit : " HTTP/1.1\r\n".toList = [' '] ++ "HTTP/1.1".toList ++ ['\r', '\n'] := rfl
    rw [hlit]
    simp [List.append_assoc]
  rw [hreqLine]
  have hlineNoCrlf :
      ∀ c ∈ (m.toString.toList ++ [' '] ++ path.toList ++ [' '] ++ "HTTP/1.1".toList),
        c ≠ '\r' ∧ c ≠ '\n' := by
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (((hc | rfl) | hc) | rfl) | hc
    · exact noCrlf_of_ge32 (by have := (hmNo c hc).1; omega)
    · exact ⟨by decide, by decide⟩
    · exact noCrlf_of_ge32 (by have := (hpathNo c hc).1; omega)
    · exact ⟨by decide, by decide⟩
    · revert c hc; decide
  rw [splitCrlf_append _ _ hlineNoCrlf]
  dsimp only
  have hsplit1 :
      splitChar ' ' (m.toString.toList ++ [' '] ++ path.toList ++ [' '] ++ "HTTP/1.1".toList) =
      some (m.toString.toList, path.toList ++ [' '] ++ "HTTP/1.1".toList) := by
    have h := splitChar_append ' ' m.toString.toList (path.toList ++ [' '] ++ "HTTP/1.1".toList)
      (fun c hc => noSpace_of_ge33 (hmNo c hc).1)
    simpa [List.append_assoc] using h
  rw [hsplit1]
  dsimp only
  have hsplit2 :
      splitChar ' ' (path.toList ++ [' '] ++ "HTTP/1.1".toList) =
      some (path.toList, "HTTP/1.1".toList) := by
    have h := splitChar_append ' ' path.toList "HTTP/1.1".toList
      (fun c hc => noSpace_of_ge33 (hpathNo c hc).1)
    simpa [List.append_assoc] using h
  rw [hsplit2]
  dsimp only
  rw [String.ofList_toList, HttpMethod.ofString_toString]
  dsimp only
  have hpathNotEmpty : path.toList.isEmpty = false := by
    cases hl : path.toList with
    | nil =>
      have : path = "" := by rw [← String.ofList_toList (s := path), hl]
      exact absurd this hpathNe
    | cons _ _ => rfl
  have hpathAll : path.toList.all isNoCtrlNoSpaceChar = true := by
    rw [List.all_eq_true]
    intro c hc
    have ⟨hge, hdel⟩ := hpathNo c hc
    simp [isNoCtrlNoSpaceChar, hge, hdel]
  simp only [hpathNotEmpty, hpathAll, Bool.not_true, bne_self_eq_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  rw [parseHeaders_formatHeadersChars hdrs body.toList hhdrsWf]
  simp [String.ofList_toList]

/-- **HTTP/1.1 Response Framing Roundtrip Theorem:** every well-formed `HttpResponse` formats
and parses back losslessly with exact status code, reason phrase, headers, and arbitrary body. -/
theorem parseHttpResponse_formatHttpResponse (resp : HttpResponse) (hwf : resp.WellFormed) :
    parseHttpResponse (formatHttpResponse resp) = some resp := by
  rcases resp with ⟨code, reason, hdrs, body⟩
  rcases hwf with ⟨hcodeLo, hcodeHi, hreasonNo, hhdrsWf⟩
  unfold parseHttpResponse formatHttpResponse formatHttpResponseChars
  rw [String.toList_ofList]
  have hstatusLine :
      "HTTP/1.1 ".toList ++ formatStatusCodeChars code ++ [' '] ++ reason.toList ++ ['\r', '\n'] ++
        formatHeadersChars hdrs ++ ['\r', '\n'] ++ body.toList =
      ("HTTP/1.1".toList ++ [' '] ++ formatStatusCodeChars code ++ [' '] ++ reason.toList) ++
        '\r' :: '\n' :: (formatHeadersChars hdrs ++ '\r' :: '\n' :: body.toList) := by
    have hlit : "HTTP/1.1 ".toList = "HTTP/1.1".toList ++ [' '] := rfl
    rw [hlit]
    simp [List.append_assoc]
  rw [hstatusLine]
  have hcodeDigits : ∀ c ∈ formatStatusCodeChars code, 33 ≤ c.toNat ∧ c.toNat ≠ 127 := by
    intro c hc
    unfold formatStatusCodeChars at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact digitChar_ge33 (by omega)
    · exact digitChar_ge33 (by omega)
    · exact digitChar_ge33 (by omega)
  have hlineNoCrlf :
      ∀ c ∈ ("HTTP/1.1".toList ++ [' '] ++ formatStatusCodeChars code ++ [' '] ++ reason.toList),
        c ≠ '\r' ∧ c ≠ '\n' := by
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (((hc | rfl) | hc) | rfl) | hc
    · revert c hc; decide
    · exact ⟨by decide, by decide⟩
    · exact noCrlf_of_ge32 (by have := (hcodeDigits c hc).1; omega)
    · exact ⟨by decide, by decide⟩
    · exact noCrlf_of_ge32 (hreasonNo c hc).1
  rw [splitCrlf_append _ _ hlineNoCrlf]
  dsimp only
  have hsplit1 :
      splitChar ' ' ("HTTP/1.1".toList ++ [' '] ++ formatStatusCodeChars code ++ [' '] ++ reason.toList) =
      some ("HTTP/1.1".toList, formatStatusCodeChars code ++ [' '] ++ reason.toList) := by
    have h := splitChar_append ' ' "HTTP/1.1".toList (formatStatusCodeChars code ++ [' '] ++ reason.toList)
      (by intro c hc; revert c hc; decide)
    simpa [List.append_assoc] using h
  rw [hsplit1]
  dsimp only
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hsplit2 :
      splitChar ' ' (formatStatusCodeChars code ++ [' '] ++ reason.toList) =
      some (formatStatusCodeChars code, reason.toList) := by
    have h := splitChar_append ' ' (formatStatusCodeChars code) reason.toList
      (fun c hc => noSpace_of_ge33 (hcodeDigits c hc).1)
    simpa [List.append_assoc] using h
  rw [hsplit2]
  dsimp only
  rw [parseStatusCodeExact_formatStatusCodeChars hcodeLo hcodeHi]
  dsimp only
  have hreasonAll : reason.toList.all isNoCtrlChar = true := by
    rw [List.all_eq_true]
    intro c hc
    have ⟨hge, hdel⟩ := hreasonNo c hc
    simp [isNoCtrlChar, hge, hdel]
  simp only [hreasonAll, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [parseHeaders_formatHeadersChars hdrs body.toList hhdrsWf]
  simp [String.ofList_toList]

/-- Empty wire input is rejected by `parseHttpRequest`. -/
theorem parseHttpRequest_rejects_empty : parseHttpRequest "" = none := rfl

/-- Any request beginning with an unknown method token (without control chars or spaces) is
unconditionally rejected regardless of the trailing payload. -/
theorem parseHttpRequest_rejects_bad_method (method rest : String)
    (hno : NoCtrlNoSpace method)
    (hbad : HttpMethod.ofString? method = none) :
    parseHttpRequest (method ++ " " ++ rest) = none := by
  unfold parseHttpRequest
  have hlist : (method ++ " " ++ rest).toList = (method.toList ++ [' ']) ++ rest.toList := by
    simp [String.toList_append, List.append_assoc]
  rw [hlist]
  have hpreNo : ∀ c ∈ (method.toList ++ [' ']), c ≠ '\r' ∧ c ≠ '\n' := by
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with hc | rfl
    · exact noCrlf_of_ge32 (by have := (hno c hc).1; omega)
    · exact ⟨by decide, by decide⟩
  cases hsc : splitCrlf ((method.toList ++ [' ']) ++ rest.toList) with
  | none => rfl
  | some p =>
    rcases p with ⟨reqLine, afterReqLine⟩
    rcases splitCrlf_prefix_of_noCrlf (method.toList ++ [' ']) rest.toList hpreNo hsc with
      ⟨restLine, rfl, _⟩
    dsimp only
    have hsp : splitChar ' ' ((method.toList ++ [' ']) ++ restLine) =
        some (method.toList, restLine) := by
      have h := splitChar_append ' ' method.toList restLine
        (fun c hc => noSpace_of_ge33 (hno c hc).1)
      simpa [List.append_assoc] using h
    rw [hsp]
    dsimp only
    cases splitChar ' ' restLine with
    | none => rfl
    | some q =>
      rcases q with ⟨pathChars, verChars⟩
      simp [String.ofList_toList, hbad]

/-- Requests carrying a missing or non-`HTTP/1.1` version string are rejected. -/
theorem parseHttpRequest_rejects_bad_version (m : HttpMethod) (path ver rest : String)
    (hpath : NoCtrlNoSpace path)
    (hverNo : NoCtrlNoSpace ver)
    (hbad : ver ≠ "HTTP/1.1") :
    parseHttpRequest (m.toString ++ " " ++ path ++ " " ++ ver ++ "\r\n" ++ rest) = none := by
  unfold parseHttpRequest
  have hmNo := method_toString_noCtrlNoSpace m
  have hlist :
      (m.toString ++ " " ++ path ++ " " ++ ver ++ "\r\n" ++ rest).toList =
      (m.toString.toList ++ [' '] ++ path.toList ++ [' '] ++ ver.toList) ++
        '\r' :: '\n' :: rest.toList := by
    simp [String.toList_append, List.append_assoc]
  rw [hlist]
  have hlineNo :
      ∀ c ∈ (m.toString.toList ++ [' '] ++ path.toList ++ [' '] ++ ver.toList),
        c ≠ '\r' ∧ c ≠ '\n' := by
    intro c hc
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (((hc | rfl) | hc) | rfl) | hc
    · exact noCrlf_of_ge32 (by have := (hmNo c hc).1; omega)
    · exact ⟨by decide, by decide⟩
    · exact noCrlf_of_ge32 (by have := (hpath c hc).1; omega)
    · exact ⟨by decide, by decide⟩
    · exact noCrlf_of_ge32 (by have := (hverNo c hc).1; omega)
  rw [splitCrlf_append _ _ hlineNo]
  dsimp only
  have hsp1 :
      splitChar ' ' (m.toString.toList ++ [' '] ++ path.toList ++ [' '] ++ ver.toList) =
      some (m.toString.toList, path.toList ++ [' '] ++ ver.toList) := by
    have h := splitChar_append ' ' m.toString.toList (path.toList ++ [' '] ++ ver.toList)
      (fun c hc => noSpace_of_ge33 (hmNo c hc).1)
    simpa [List.append_assoc] using h
  rw [hsp1]
  dsimp only
  have hsp2 :
      splitChar ' ' (path.toList ++ [' '] ++ ver.toList) = some (path.toList, ver.toList) := by
    have h := splitChar_append ' ' path.toList ver.toList
      (fun c hc => noSpace_of_ge33 (hpath c hc).1)
    simpa [List.append_assoc] using h
  rw [hsp2]
  dsimp only
  rw [String.ofList_toList, HttpMethod.ofString_toString]
  dsimp only
  have hneList : (ver.toList != "HTTP/1.1".toList) = true := by
    rw [bne_iff_ne]
    intro heq
    apply hbad
    rw [← String.ofList_toList (s := ver), heq]
    rfl
  rw [hneList]
  simp

/-- Bare LF framing (HTTP request smuggling vector) is rejected. -/
theorem parseHttpRequest_rejects_bare_lf :
    parseHttpRequest "GET / HTTP/1.1\n\n" = none := rfl

/-- CRLF injection inside the request target is rejected. -/
theorem parseHttpRequest_rejects_crlf_in_path :
    parseHttpRequest "GET /a\r\nHost: evil HTTP/1.1\r\n\r\n" = none := rfl

/-- Empty wire input is rejected by `parseHttpResponse`. -/
theorem parseHttpResponse_rejects_empty : parseHttpResponse "" = none := rfl

/-- Non-3-digit status codes are rejected by `parseHttpResponse`. -/
theorem parseHttpResponse_rejects_bad_status :
    parseHttpResponse "HTTP/1.1 99 OK\r\n\r\n" = none := rfl

/-! ### Non-Vacuity Witnesses for HTTP/1.1 Well-Formedness -/

/-- Concrete well-formed HTTP/1.1 GET request witnessing non-vacuity of `HttpRequest.WellFormed`. -/
def sampleHttpRequest : HttpRequest :=
  { method  := .get
    path    := "/health"
    headers := [{ name := "Host", value := "127.0.0.1" }]
    body    := "" }

theorem sampleHttpRequest_wellFormed : sampleHttpRequest.WellFormed := by
  refine ⟨by decide, ?_, ?_⟩
  · intro c hc; revert c hc; decide
  · intro h hh
    simp only [sampleHttpRequest, List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro c hc; revert c hc; decide
    · intro c hc; revert c hc; decide
    · intro c hc; revert c hc; decide

/-- Concrete well-formed HTTP/1.1 200 OK response witnessing non-vacuity of `HttpResponse.WellFormed`. -/
def sampleHttpResponse : HttpResponse :=
  { statusCode := 200
    reason     := "OK"
    headers    := [{ name := "Content-Type", value := "text/plain" }]
    body       := "hello\r\nworld" }

theorem sampleHttpResponse_wellFormed : sampleHttpResponse.WellFormed := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro c hc; revert c hc; decide
  · intro h hh
    simp only [sampleHttpResponse, List.mem_cons, List.not_mem_nil, or_false] at hh
    subst hh
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro c hc; revert c hc; decide
    · intro c hc; revert c hc; decide
    · intro c hc; revert c hc; decide

end IxOS.Net
