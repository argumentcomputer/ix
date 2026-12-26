import IxOS.NetPacket
import IxOS.Net

/-!
# Verified Stage-3 Virtual NIC, ARP, CIDR Router, TCP Handshake & L2 Switch (`IxOS.NetStack`)

Kernel-pure, universe-0 (`Type 0`, `Init`-only) executable network stack built directly on
`IxOS.NetPacket` and `IxOS.Net`:

1. **ARP Table & Responder (`ArpEntry`, `ArpTable`, `handleArp`)**:
   In-place IPv4→MAC address resolution table with sender-learning responder and verified
   lookup/upsert semantics plus two-party request/reply resolution.
2. **Longest-Prefix-Match IPv4 CIDR Router (`RouteEntry`, `RouteTable`)**:
   Deterministic longest-prefix-match routing over `Cidr4` prefixes (first entry breaks ties),
   with proved membership, optimality, and miss characterization.
3. **Policy-Enforced Virtual NIC (`NetNode`, UDP Demux & Wire-Level TCP Handshake)**:
   Capability-gated UDP/TCP transmission (`NetPolicy.permits`), Ethernet MAC filtering,
   fail-closed IPv4/UDP/TCP checksum validation, UDP port demultiplexing, and a packet-level
   RFC 9293 TCP handshake/RST engine driven by `IxOS.Net.tcpStep` over real Ethernet + IPv4 +
   TCP frames.
4. **L2 Virtual Switch & Port Isolation (`SwitchPort`, `VirtualSwitch`)**:
   Broadcast flooding (excluding source port) and unicast MAC forwarding with machine-checked
   cross-port isolation.

Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`; all theorems depend
exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxOS.NetStack

open IxOS.NetPacket
open IxOS.Net

/-! ## 1. ARP Table & Responder (`ArpEntry`, `ArpTable`, `handleArp`) -/

/-- A single IPv4-to-MAC address resolution cache entry. -/
structure ArpEntry where
  ip  : Ipv4Addr
  mac : MacAddr
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Ordered ARP resolution table mapping IPv4 addresses to Ethernet MAC addresses. -/
abbrev ArpTable := List ArpEntry

/-- Look up the cached Ethernet MAC address for `ip`, if present. -/
def ArpTable.lookup : ArpTable → Ipv4Addr → Option MacAddr
  | [], _ => none
  | e :: rest, ip => if e.ip == ip then some e.mac else ArpTable.lookup rest ip

/-- Insert or update the IPv4-to-MAC mapping `(ip, mac)` in `tbl`. -/
def ArpTable.upsert : ArpTable → Ipv4Addr → MacAddr → ArpTable
  | [], ip, mac => [{ ip, mac }]
  | e :: rest, ip, mac =>
    if e.ip == ip then { ip, mac } :: rest
    else e :: ArpTable.upsert rest ip mac

/-- Process an incoming Ethernet/IPv4 ARP packet for host `(localMac, localIp)`:
1. Learns the sender binding `(pkt.spa, pkt.sha)` via `ArpTable.upsert`.
2. Emits an ARP reply targeted to the sender if and only if `pkt` is an ARP request
   targeting `localIp`. -/
def handleArp (localMac : MacAddr) (localIp : Ipv4Addr) (tbl : ArpTable) (pkt : ArpPacket) :
    ArpTable × Option ArpPacket :=
  let tbl' := tbl.upsert pkt.spa pkt.sha
  if pkt.op == .request && pkt.tpa == localIp then
    (tbl', some { op  := .reply
                  sha := localMac
                  spa := localIp
                  tha := pkt.sha
                  tpa := pkt.spa })
  else
    (tbl', none)

/-- Looking up an IPv4 address immediately after upserting it returns the newly stored MAC. -/
theorem ArpTable.lookup_upsert_same (tbl : ArpTable) (ip : Ipv4Addr) (mac : MacAddr) :
    (tbl.upsert ip mac).lookup ip = some mac := by
  induction tbl with
  | nil =>
    simp [ArpTable.upsert, ArpTable.lookup]
  | cons e rest ih =>
    unfold ArpTable.upsert
    cases h : (e.ip == ip) with
    | true =>
      simp [ArpTable.lookup]
    | false =>
      simp [ArpTable.lookup, h, ih]

/-- Upserting `ip` leaves lookups for every distinct address `ip' ≠ ip` unchanged. -/
theorem ArpTable.lookup_upsert_other (tbl : ArpTable) (ip ip' : Ipv4Addr) (mac : MacAddr)
    (hne : ip' ≠ ip) :
    (tbl.upsert ip mac).lookup ip' = tbl.lookup ip' := by
  have hneq : (ip == ip') = false := beq_false_of_ne (Ne.symm hne)
  induction tbl with
  | nil =>
    simp [ArpTable.upsert, ArpTable.lookup, hneq]
  | cons e rest ih =>
    unfold ArpTable.upsert
    cases h : (e.ip == ip) with
    | true =>
      have heip : e.ip = ip := beq_iff_eq.mp h
      have hne' : (e.ip == ip') = false := by rw [heip]; exact hneq
      simp [ArpTable.lookup, hneq, hne']
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ArpTable.lookup]
      cases (e.ip == ip') with
      | true => rfl
      | false => exact ih

/-- An ARP request targeting `localIp` learns the sender MAC and produces the exact ARP reply. -/
theorem handleArp_request_produces_reply
    (localMac : MacAddr) (localIp : Ipv4Addr) (tbl : ArpTable) (pkt : ArpPacket)
    (hop : pkt.op = .request) (htpa : pkt.tpa = localIp) :
    let res := handleArp localMac localIp tbl pkt
    res.1.lookup pkt.spa = some pkt.sha ∧
    res.2 = some { op  := .reply
                   sha := localMac
                   spa := localIp
                   tha := pkt.sha
                   tpa := pkt.spa } := by
  unfold handleArp
  simp only [hop, htpa, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  exact ⟨ArpTable.lookup_upsert_same tbl pkt.spa pkt.sha, trivial⟩

/-- Feeding the responder's ARP reply back to the requester's `handleArp` resolves
`localIp ↦ some localMac` in the requester's table and emits no further reply. -/
theorem handleArp_reply_resolves_requester
    (reqMac localMac : MacAddr) (reqIp localIp : Ipv4Addr)
    (reqTbl srvTbl : ArpTable) (req : ArpPacket)
    (hop : req.op = .request) (htpa : req.tpa = localIp) :
    ∃ reply,
      (handleArp localMac localIp srvTbl req).2 = some reply ∧
      let res := handleArp reqMac reqIp reqTbl reply
      res.1.lookup localIp = some localMac ∧ res.2 = none := by
  have hrep := (handleArp_request_produces_reply localMac localIp srvTbl req hop htpa).2
  refine ⟨{ op := .reply, sha := localMac, spa := localIp, tha := req.sha, tpa := req.spa },
    hrep, ?_⟩
  unfold handleArp
  simp only [show (ArpOp.reply == ArpOp.request) = false by rfl,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact ⟨ArpTable.lookup_upsert_same reqTbl localIp localMac, trivial⟩

/-! ## 2. Longest-Prefix-Match IPv4 CIDR Router (`RouteEntry`, `RouteTable`) -/

/-- An IPv4 CIDR routing table entry mapping prefix `dest` to an egress port and optional
next-hop gateway. -/
structure RouteEntry where
  dest    : Cidr4
  nextHop : Option Ipv4Addr
  outPort : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Ordered IPv4 routing table. -/
abbrev RouteTable := List RouteEntry

/-- Accumulator pass selecting the matching route with strictly largest `prefixLen`
(earlier list entries break ties). -/
def RouteTable.lookupAcc (dst : Ipv4Addr) (best : Option RouteEntry) :
    RouteTable → Option RouteEntry
  | [] => best
  | r :: rest =>
    let best' :=
      if r.dest.contains dst then
        match best with
        | none => some r
        | some b => if b.dest.prefixLen < r.dest.prefixLen then some r else some b
      else
        best
    RouteTable.lookupAcc dst best' rest

/-- Longest-prefix-match lookup of destination `dst` in `routes` (first in list breaks ties). -/
def RouteTable.lookup (routes : RouteTable) (dst : Ipv4Addr) : Option RouteEntry :=
  RouteTable.lookupAcc dst none routes

private theorem RouteTable.lookupAcc_some_spec (dst : Ipv4Addr)
    (best : Option RouteEntry) (routes : RouteTable) (r : RouteEntry)
    (h : RouteTable.lookupAcc dst best routes = some r) :
    ((∃ b, best = some b ∧ r = b) ∨ (r ∈ routes ∧ r.dest.contains dst = true)) ∧
    (∀ b, best = some b → b.dest.prefixLen ≤ r.dest.prefixLen) ∧
    (∀ r' ∈ routes, r'.dest.contains dst = true → r'.dest.prefixLen ≤ r.dest.prefixLen) := by
  induction routes generalizing best with
  | nil =>
    unfold RouteTable.lookupAcc at h
    refine ⟨Or.inl ⟨r, h, rfl⟩, ?_, ?_⟩
    · intro b hb
      rw [h] at hb
      injection hb with hEq
      rw [hEq]
      exact Nat.le_refl _
    · intro r' hr'
      cases hr'
  | cons hd tl ih =>
    unfold RouteTable.lookupAcc at h
    cases hhd : hd.dest.contains dst with
    | false =>
      simp only [hhd, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hmem, hbest, htl⟩ := ih best h
      refine ⟨?_, hbest, ?_⟩
      · rcases hmem with h1 | ⟨hr, hcont⟩
        · exact Or.inl h1
        · exact Or.inr ⟨List.mem_cons_of_mem hd hr, hcont⟩
      · intro r' hr' hcont
        rcases List.mem_cons.mp hr' with rfl | hrTl
        · rw [hhd] at hcont; cases hcont
        · exact htl r' hrTl hcont
    | true =>
      simp only [hhd, ↓reduceIte] at h
      cases best with
      | none =>
        dsimp only at h
        obtain ⟨hmem, hbest, htl⟩ := ih (some hd) h
        refine ⟨?_, ?_, ?_⟩
        · rcases hmem with ⟨b, hb, rfl⟩ | ⟨hr, hcont⟩
          · injection hb with hbEq
            rw [← hbEq]
            exact Or.inr ⟨List.mem_cons_self, hhd⟩
          · exact Or.inr ⟨List.mem_cons_of_mem hd hr, hcont⟩
        · intro b hb; cases hb
        · intro r' hr' hcont
          rcases List.mem_cons.mp hr' with rfl | hrTl
          · exact hbest r' rfl
          · exact htl r' hrTl hcont
      | some b =>
        dsimp only at h
        by_cases hlt : b.dest.prefixLen < hd.dest.prefixLen
        · simp only [hlt, ↓reduceIte] at h
          obtain ⟨hmem, hbest, htl⟩ := ih (some hd) h
          refine ⟨?_, ?_, ?_⟩
          · rcases hmem with ⟨b', hb', rfl⟩ | ⟨hr, hcont⟩
            · injection hb' with hbEq
              rw [← hbEq]
              exact Or.inr ⟨List.mem_cons_self, hhd⟩
            · exact Or.inr ⟨List.mem_cons_of_mem hd hr, hcont⟩
          · intro b0 hb0
            injection hb0 with hb0Eq
            rw [← hb0Eq]
            have hhdLe := hbest hd rfl
            omega
          · intro r' hr' hcont
            rcases List.mem_cons.mp hr' with rfl | hrTl
            · exact hbest r' rfl
            · exact htl r' hrTl hcont
        · simp only [hlt, ↓reduceIte] at h
          obtain ⟨hmem, hbest, htl⟩ := ih (some b) h
          refine ⟨?_, hbest, ?_⟩
          · rcases hmem with h1 | ⟨hr, hcont⟩
            · exact Or.inl h1
            · exact Or.inr ⟨List.mem_cons_of_mem hd hr, hcont⟩
          · intro r' hr' hcont
            rcases List.mem_cons.mp hr' with rfl | hrTl
            · have hbLe := hbest b rfl
              omega
            · exact htl r' hrTl hcont

private theorem RouteTable.lookupAcc_none_iff (dst : Ipv4Addr)
    (best : Option RouteEntry) (routes : RouteTable) :
    RouteTable.lookupAcc dst best routes = none ↔
      best = none ∧ ∀ r ∈ routes, r.dest.contains dst = false := by
  induction routes generalizing best with
  | nil =>
    simp [RouteTable.lookupAcc]
  | cons hd tl ih =>
    unfold RouteTable.lookupAcc
    rw [ih]
    cases hhd : hd.dest.contains dst with
    | false =>
      simp only [hhd, Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp,
        true_and]
    | true =>
      simp only [hhd, ↓reduceIte, List.mem_cons, forall_eq_or_imp, Bool.true_eq_false,
        false_and, and_false, iff_false]
      intro h
      cases best with
      | none => cases h.1
      | some b =>
        by_cases hlt : b.dest.prefixLen < hd.dest.prefixLen
        · simp [hlt] at h
        · simp [hlt] at h

/-- Any route returned by `RouteTable.lookup` belongs to `routes` and matches `dst`. -/
theorem RouteTable.lookup_mem (routes : RouteTable) (dst : Ipv4Addr) (r : RouteEntry)
    (h : routes.lookup dst = some r) :
    r ∈ routes ∧ r.dest.contains dst = true := by
  obtain ⟨hmem, _, _⟩ := RouteTable.lookupAcc_some_spec dst none routes r h
  rcases hmem with ⟨b, hb, _⟩ | hok
  · cases hb
  · exact hok

/-- Longest-prefix optimality: the route selected by `RouteTable.lookup` has prefix length
at least as large as every other matching route in `routes`. -/
theorem RouteTable.lookup_longest_prefix (routes : RouteTable) (dst : Ipv4Addr) (r : RouteEntry)
    (h : routes.lookup dst = some r) :
    ∀ r' ∈ routes, r'.dest.contains dst = true → r'.dest.prefixLen ≤ r.dest.prefixLen := by
  obtain ⟨_, _, hopt⟩ := RouteTable.lookupAcc_some_spec dst none routes r h
  exact hopt

/-- `RouteTable.lookup` returns `none` if and only if no entry in `routes` matches `dst`. -/
theorem RouteTable.lookup_none_iff (routes : RouteTable) (dst : Ipv4Addr) :
    routes.lookup dst = none ↔ ∀ r ∈ routes, r.dest.contains dst = false := by
  unfold RouteTable.lookup
  rw [RouteTable.lookupAcc_none_iff]
  simp

/-! ## 3. Stage-3 Policy-Enforced Virtual NIC (`NetNode`, UDP Demux & TCP Handshake) -/

/-- Ethernet broadcast MAC address `ff:ff:ff:ff:ff:ff`. -/
def broadcastMac : MacAddr := ⟨0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF⟩

/-- A verified UDP datagram delivered to a `NetNode`'s local socket inbox. -/
structure DeliveredUdp where
  srcIp   : Ipv4Addr
  srcPort : UInt16
  dstPort : UInt16
  payload : List UInt8
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Local-view TCP 4-tuple connection key (with local IP fixed by the owning `NetNode`). -/
structure TcpConnKey where
  localPort : UInt16
  peerIp    : Ipv4Addr
  peerPort  : UInt16
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Tracked TCP connection control block storing RFC 9293 state and sequence numbers. -/
structure TcpConnEntry where
  key      : TcpConnKey
  state    : TcpState
  localSeq : UInt32
  peerSeq  : UInt32
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Look up a TCP connection control block by its 4-tuple key. -/
def lookupTcpConn : List TcpConnEntry → TcpConnKey → Option TcpConnEntry
  | [], _ => none
  | e :: rest, k => if e.key == k then some e else lookupTcpConn rest k

/-- Insert or replace a TCP connection control block keyed by `entry.key`. -/
def upsertTcpConn : List TcpConnEntry → TcpConnEntry → List TcpConnEntry
  | [], entry => [entry]
  | e :: rest, entry =>
    if e.key == entry.key then entry :: rest
    else e :: upsertTcpConn rest entry

theorem lookupTcpConn_upsert_same (conns : List TcpConnEntry) (entry : TcpConnEntry) :
    lookupTcpConn (upsertTcpConn conns entry) entry.key = some entry := by
  induction conns with
  | nil => simp [upsertTcpConn, lookupTcpConn]
  | cons e rest ih =>
    unfold upsertTcpConn
    cases h : (e.key == entry.key) with
    | true => simp [lookupTcpConn]
    | false => simp [lookupTcpConn, h, ih]

/-- Compute and install the RFC 9293 IPv4 pseudo-header checksum into a 20-byte TCP header. -/
def signTcpHeader (src dst : Ipv4Addr) (hdr : TcpHeader) : TcpHeader :=
  let zeroHdr : TcpHeader := { hdr with checksum := 0 }
  let csum := tcpPseudoChecksum src dst (encodeTcpHeader zeroHdr)
  { hdr with checksum := csum }

/-- Any 20-byte TCP header signed by `signTcpHeader` verifies with a zero pseudo-header
RFC 1071 checksum. -/
theorem tcpPseudoChecksum_signTcpHeader (src dst : Ipv4Addr) (hdr : TcpHeader) :
    tcpPseudoChecksum src dst (encodeTcpHeader (signTcpHeader src dst hdr)) = 0 := by
  let tcpLen : UInt16 := UInt16.ofNat 20
  let pseudo : List UInt8 :=
    src.toBeBytes ++ dst.toBeBytes ++ [0, protoTcp] ++ u16ToBe tcpLen
  let pre : List UInt8 :=
    pseudo ++
    u16ToBe hdr.srcPort ++
    u16ToBe hdr.dstPort ++
    u32ToBe hdr.seqNum ++
    u32ToBe hdr.ackNum ++
    [0x50, hdr.flags.toUInt8] ++
    u16ToBe hdr.window
  let post : List UInt8 := u16ToBe hdr.urgentPtr
  have hpreEven : pre.length % 2 = 0 := by
    simp [pre, pseudo, Ipv4Addr.toBeBytes, u16ToBe, u32ToBe]
  have hdecomp : ∀ c : UInt16,
      pseudo ++ encodeTcpHeader { hdr with checksum := c } = pre ++ u16ToBe c ++ post := by
    intro c
    simp [pre, post, encodeTcpHeader, List.append_assoc]
  have hzero : u16ToBe 0 = [0, 0] := rfl
  have hcsum : tcpPseudoChecksum src dst (encodeTcpHeader { hdr with checksum := 0 }) =
      inetChecksum (pre ++ [0, 0] ++ post) := by
    unfold tcpPseudoChecksum
    rw [encodeTcpHeader_length]
    change inetChecksum (pseudo ++ encodeTcpHeader { hdr with checksum := 0 }) = _
    rw [hdecomp 0, hzero]
  unfold signTcpHeader
  dsimp only
  rw [hcsum]
  unfold tcpPseudoChecksum
  rw [encodeTcpHeader_length]
  change inetChecksum (pseudo ++
    encodeTcpHeader { hdr with checksum := inetChecksum (pre ++ [0, 0] ++ post) }) = 0
  rw [hdecomp]
  have hver := inetChecksum_insert_zero_slot pre post hpreEven
  exact beq_iff_eq.mp hver

/-- Deterministic initial sequence number selected by a passive TCP listener on SYN arrival. -/
def serverInitSeq : UInt32 := 1000

/-- Stage-3 capability-enforced virtual NIC node with ARP cache, UDP demux inbox, and
wire-level RFC 9293 TCP connection table. -/
structure NetNode where
  mac            : MacAddr
  ip             : Ipv4Addr
  policy         : NetPolicy
  arp            : ArpTable := []
  boundUdpPorts  : List UInt16 := []
  udpInbox       : List DeliveredUdp := []
  tcpListenPorts : List UInt16 := []
  tcpConns       : List TcpConnEntry := []
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Transmit a UDP datagram encapsulated in Ethernet II + IPv4 + UDP with valid RFC 1071/768
checksums, gated fail-closed by `node.policy.permits (.udpSendTo dstIp.toUInt32 dstPort.toNat) 0`.
-/
def NetNode.txUdp (node : NetNode) (dstMac : MacAddr) (dstIp : Ipv4Addr)
    (srcPort dstPort : UInt16) (payload : List UInt8) : Option (List UInt8) :=
  if node.policy.permits (.udpSendTo dstIp.toUInt32 dstPort.toNat) 0 then
    let eth : EthHeader :=
      { dst := dstMac, src := node.mac, etherType := etherTypeIpv4 }
    let ipUdp := encapsulateUdpIpv4 node.ip dstIp srcPort dstPort payload
    some (encodeEthHeader eth ++ ipUdp)
  else
    none

/-- Transmit a 20-byte TCP control segment encapsulated in Ethernet II (`etherTypeIpv4`) +
20-byte IPv4 header (`protoTcp`, valid RFC 1071 checksum) + 20-byte TCP header (valid
RFC 9293 pseudo-header checksum). -/
def NetNode.txTcpSegment (node : NetNode) (dstMac : MacAddr) (dstIp : Ipv4Addr)
    (hdr : TcpHeader) : List UInt8 :=
  let eth : EthHeader :=
    { dst := dstMac, src := node.mac, etherType := etherTypeIpv4 }
  let ipHdr : Ipv4Header :=
    { dscpEcn   := 0
      totalLen  := UInt16.ofNat (ipv4HeaderLen + tcpHeaderLen)
      ident     := 0
      flagsFrag := 0
      ttl       := 64
      proto     := protoTcp
      src       := node.ip
      dst       := dstIp }
  let signed := signTcpHeader node.ip dstIp hdr
  encodeEthHeader eth ++ encodeIpv4Header ipHdr ++ encodeTcpHeader signed

/-- Initiate an active TCP connection (`CLOSED → SYN-SENT` via `IxOS.Net.tcpStep`), gated by
`node.policy.permits (.tcpConnect dstIp.toUInt32 dstPort.toNat) node.tcpConns.length`,
returning the updated node and wire-encoded Ethernet + IPv4 + TCP SYN frame. -/
def NetNode.tcpActiveOpen (node : NetNode) (dstMac : MacAddr) (dstIp : Ipv4Addr)
    (localPort dstPort : UInt16) (initSeq : UInt32) : Option (NetNode × List UInt8) :=
  if node.policy.permits (.tcpConnect dstIp.toUInt32 dstPort.toNat) node.tcpConns.length then
    match tcpStep .closed .activeOpen with
    | none => none
    | some st' =>
      let key : TcpConnKey :=
        { localPort := localPort
          peerIp    := dstIp
          peerPort  := dstPort }
      let entry : TcpConnEntry :=
        { key      := key
          state    := st'
          localSeq := initSeq + 1
          peerSeq  := 0 }
      let synHdr : TcpHeader :=
        { srcPort := localPort
          dstPort := dstPort
          seqNum  := initSeq
          ackNum  := 0
          flags   := { syn := true }
          window  := 65535 }
      let frame := node.txTcpSegment dstMac dstIp synHdr
      some ({ node with tcpConns := upsertTcpConn node.tcpConns entry }, frame)
  else
    none

/-- Process a checksum-verified TCP header arriving from `(srcMac, peerIp)`, driving
`IxOS.Net.tcpStep` for passive SYN (`→ SYN-RECEIVED`, emits SYN-ACK), SYN-ACK
(`→ ESTABLISHED`, emits ACK), ACK (`→ ESTABLISHED`), and RST (`→ CLOSED`). -/
def NetNode.handleTcpSegment (node : NetNode) (srcMac : MacAddr) (peerIp : Ipv4Addr)
    (hdr : TcpHeader) : NetNode × Option (List UInt8) :=
  let key : TcpConnKey :=
    { localPort := hdr.dstPort
      peerIp    := peerIp
      peerPort  := hdr.srcPort }
  let f := hdr.flags
  if f.rst then
    match lookupTcpConn node.tcpConns key with
    | none => (node, none)
    | some conn =>
      match tcpStep conn.state .recvRst with
      | none => (node, none)
      | some st' =>
        let conn' := { conn with state := st' }
        ({ node with tcpConns := upsertTcpConn node.tcpConns conn' }, none)
  else if f.syn && !f.ack && !f.fin then
    let curState? : Option TcpState :=
      match lookupTcpConn node.tcpConns key with
      | some conn => some conn.state
      | none => if node.tcpListenPorts.contains hdr.dstPort then some .listen else none
    match curState? with
    | none => (node, none)
    | some curState =>
      match tcpStep curState .recvSyn with
      | none => (node, none)
      | some st' =>
        let peerNext := hdr.seqNum + 1
        let conn' : TcpConnEntry :=
          { key      := key
            state    := st'
            localSeq := serverInitSeq + 1
            peerSeq  := peerNext }
        let synAckHdr : TcpHeader :=
          { srcPort := hdr.dstPort
            dstPort := hdr.srcPort
            seqNum  := serverInitSeq
            ackNum  := peerNext
            flags   := { syn := true, ack := true }
            window  := 65535 }
        let reply := node.txTcpSegment srcMac peerIp synAckHdr
        ({ node with tcpConns := upsertTcpConn node.tcpConns conn' }, some reply)
  else if f.syn && f.ack && !f.fin then
    match lookupTcpConn node.tcpConns key with
    | none => (node, none)
    | some conn =>
      if hdr.ackNum != conn.localSeq then
        (node, none)
      else
        match tcpStep conn.state .recvSynAck with
        | none => (node, none)
        | some st' =>
          let peerNext := hdr.seqNum + 1
          let conn' : TcpConnEntry :=
            { conn with state := st', peerSeq := peerNext }
          let ackHdr : TcpHeader :=
            { srcPort := hdr.dstPort
              dstPort := hdr.srcPort
              seqNum  := conn.localSeq
              ackNum  := peerNext
              flags   := { ack := true }
              window  := 65535 }
          let reply := node.txTcpSegment srcMac peerIp ackHdr
          ({ node with tcpConns := upsertTcpConn node.tcpConns conn' }, some reply)
  else if f.ack && !f.syn && !f.fin then
    match lookupTcpConn node.tcpConns key with
    | none => (node, none)
    | some conn =>
      if hdr.ackNum != conn.localSeq || hdr.seqNum != conn.peerSeq then
        (node, none)
      else
        match tcpStep conn.state .recvAck with
        | none => (node, none)
        | some st' =>
          let conn' : TcpConnEntry := { conn with state := st' }
          ({ node with tcpConns := upsertTcpConn node.tcpConns conn' }, none)
  else
    (node, none)

/-- Receive and process a raw Ethernet II frame on `node`, failing closed on malformed
headers, mismatched MACs, invalid IPv4/UDP/TCP checksums, wrong destination IPs, unbound
UDP ports, or illegal TCP transitions. -/
def NetNode.rxEthFrame (node : NetNode) (frame : List UInt8) : NetNode × Option (List UInt8) :=
  match decodeEthHeader frame with
  | none => (node, none)
  | some (eth, body) =>
    if eth.dst != node.mac && eth.dst != broadcastMac then
      (node, none)
    else if eth.etherType == etherTypeArp then
      match decodeArp body with
      | none => (node, none)
      | some (pkt, _trailing) =>
        let (arp', reply?) := handleArp node.mac node.ip node.arp pkt
        let node' := { node with arp := arp' }
        match reply? with
        | none => (node', none)
        | some reply =>
          let replyEth : EthHeader :=
            { dst := pkt.sha, src := node.mac, etherType := etherTypeArp }
          (node', some (encodeEthHeader replyEth ++ encodeArp reply))
    else if eth.etherType == etherTypeIpv4 then
      match decodeIpv4Header body with
      | none => (node, none)
      | some (ipHdr, afterIp) =>
        if ipHdr.dst != node.ip then
          (node, none)
        else if ipHdr.proto == protoUdp then
          match decapsulateUdpIpv4 body with
          | none => (node, none)
          | some d =>
            if d.dst == node.ip && node.boundUdpPorts.contains d.dstPort then
              let msg : DeliveredUdp :=
                { srcIp   := d.src
                  srcPort := d.srcPort
                  dstPort := d.dstPort
                  payload := d.payload }
              ({ node with udpInbox := node.udpInbox ++ [msg] }, none)
            else
              (node, none)
        else if ipHdr.proto == protoTcp then
          let ipPayloadLen := ipHdr.totalLen.toNat - ipv4HeaderLen
          match takeBytes ipPayloadLen afterIp with
          | none => (node, none)
          | some (tcpBytes, _trailing) =>
            if tcpPseudoChecksum ipHdr.src ipHdr.dst tcpBytes != 0 then
              (node, none)
            else
              match decodeTcpHeader tcpBytes with
              | none => (node, none)
              | some (tcpHdr, _tcpPayload) =>
                node.handleTcpSegment eth.src ipHdr.src tcpHdr
        else
          (node, none)
    else
      (node, none)

/-! ### Virtual NIC Soundness, Policy Enforcement & End-to-End Delivery Theorems -/

/-- **UDP Capability Policy Enforcement:** whenever `node.policy` denies sending UDP to
`(dstIp, dstPort)`, `NetNode.txUdp` fails closed with `none`. -/
theorem NetNode.txUdp_policy_enforced
    (node : NetNode) (dstMac : MacAddr) (dstIp : Ipv4Addr)
    (srcPort dstPort : UInt16) (payload : List UInt8)
    (hdeny : node.policy.permits (.udpSendTo dstIp.toUInt32 dstPort.toNat) 0 = false) :
    node.txUdp dstMac dstIp srcPort dstPort payload = none := by
  unfold NetNode.txUdp
  simp [hdeny]

/-- **TCP Connect Capability Policy Enforcement:** whenever `node.policy` denies connecting
to `(dstIp, dstPort)` at the node's current connection count, `NetNode.tcpActiveOpen` fails
closed with `none`. -/
theorem NetNode.tcpActiveOpen_policy_enforced
    (node : NetNode) (dstMac : MacAddr) (dstIp : Ipv4Addr)
    (localPort dstPort : UInt16) (initSeq : UInt32)
    (hdeny : node.policy.permits (.tcpConnect dstIp.toUInt32 dstPort.toNat)
      node.tcpConns.length = false) :
    node.tcpActiveOpen dstMac dstIp localPort dstPort initSeq = none := by
  unfold NetNode.tcpActiveOpen
  simp [hdeny]

/-- **Ethernet MAC Filtering:** any Ethernet frame addressed neither to `node.mac` nor to
`broadcastMac` is dropped with zero state mutation and no reply. -/
theorem NetNode.rxEthFrame_drops_wrong_mac
    (node : NetNode) (eth : EthHeader) (body : List UInt8)
    (hneNode : eth.dst ≠ node.mac) (hneBcast : eth.dst ≠ broadcastMac) :
    node.rxEthFrame (encodeEthHeader eth ++ body) = (node, none) := by
  unfold NetNode.rxEthFrame
  rw [decodeEthHeader_encodeEthHeader]
  have h1 : (eth.dst != node.mac) = true := by simp [bne, beq_false_of_ne hneNode]
  have h2 : (eth.dst != broadcastMac) = true := by simp [bne, beq_false_of_ne hneBcast]
  simp [h1, h2]

/-- **IPv4 Header Validation Gate:** any Ethernet IPv4 frame whose body fails
`decodeIpv4Header` (e.g., bad RFC 1071 header checksum, bad version/IHL, or truncation)
is dropped with zero state mutation and no reply. -/
theorem NetNode.rxEthFrame_drops_bad_ipv4_checksum
    (node : NetNode) (eth : EthHeader) (body : List UInt8)
    (heth : eth.etherType = etherTypeIpv4)
    (hbad : decodeIpv4Header body = none) :
    node.rxEthFrame (encodeEthHeader eth ++ body) = (node, none) := by
  unfold NetNode.rxEthFrame
  rw [decodeEthHeader_encodeEthHeader]
  dsimp only
  cases hmac : (eth.dst != node.mac && eth.dst != broadcastMac) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, heth,
      show (etherTypeIpv4 == etherTypeArp) = false by rfl,
      beq_self_eq_true, hbad]

/-- **End-to-End UDP Wire Delivery:** any UDP frame emitted by `nodeA.txUdp` targeting
`nodeB` on a bound port (with `payload.length + 28 < 65536`) passes Ethernet, IPv4, and
UDP checksum validation in `nodeB.rxEthFrame`, appends the exact `DeliveredUdp` to
`nodeB.udpInbox`, and emits no reply. -/
theorem NetNode.udp_end_to_end_delivery
    (nodeA nodeB : NetNode) (srcPort dstPort : UInt16)
    (payload frame : List UInt8)
    (htx : nodeA.txUdp nodeB.mac nodeB.ip srcPort dstPort payload = some frame)
    (hbound : nodeB.boundUdpPorts.contains dstPort = true)
    (hlen : payload.length + 28 < 65536) :
    nodeB.rxEthFrame frame =
      ({ nodeB with
           udpInbox := nodeB.udpInbox ++
             [{ srcIp := nodeA.ip, srcPort, dstPort, payload }] },
       none) := by
  unfold NetNode.txUdp at htx
  split at htx
  · injection htx with hframe
    subst hframe
    unfold NetNode.rxEthFrame
    rw [decodeEthHeader_encodeEthHeader]
    dsimp only
    have hmac : (nodeB.mac != nodeB.mac) = false := by simp [bne]
    have hdecUdp :
        decapsulateUdpIpv4 (encapsulateUdpIpv4 nodeA.ip nodeB.ip srcPort dstPort payload) =
        some { src := nodeA.ip, dst := nodeB.ip, srcPort, dstPort, payload } :=
      decapsulateUdpIpv4_encapsulateUdpIpv4 nodeA.ip nodeB.ip srcPort dstPort payload 0 64
        (by omega)
    let totalLen : UInt16 := UInt16.ofNat (ipv4HeaderLen + udpHeaderLen + payload.length)
    let ipHdr : Ipv4Header :=
      { dscpEcn := 0, totalLen := totalLen, ident := 0, flagsFrag := 0,
        ttl := 64, proto := protoUdp, src := nodeA.ip, dst := nodeB.ip }
    let udpZero := encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }
    let csum := udpTransmitChecksum nodeA.ip nodeB.ip udpZero
    let udpBytes := encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }
    have htotNat : totalLen.toNat = 28 + payload.length := by
      rw [UInt16.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by unfold ipv4HeaderLen udpHeaderLen; omega)
    have hge20 : 20 ≤ ipHdr.totalLen.toNat := by
      change 20 ≤ totalLen.toNat
      omega
    have hdecIp :
        decodeIpv4Header (encapsulateUdpIpv4 nodeA.ip nodeB.ip srcPort dstPort payload) =
        some (ipHdr, udpBytes) := by
      unfold encapsulateUdpIpv4
      exact decodeIpv4Header_encodeIpv4Header ipHdr udpBytes hge20
    simp only [hmac, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      show (etherTypeIpv4 == etherTypeArp) = false by rfl,
      beq_self_eq_true, hdecIp, ipHdr,
      show (nodeB.ip != nodeB.ip) = false by simp [bne],
      hdecUdp, hbound, Bool.and_self]
  · cases htx

/-- **Unbound UDP Port Rejection:** a valid UDP frame targeting an unbound port on `nodeB`
is dropped with zero state mutation. -/
theorem NetNode.rxEthFrame_drops_unbound_udp
    (nodeA nodeB : NetNode) (srcPort dstPort : UInt16)
    (payload frame : List UInt8)
    (htx : nodeA.txUdp nodeB.mac nodeB.ip srcPort dstPort payload = some frame)
    (hunbound : nodeB.boundUdpPorts.contains dstPort = false)
    (hlen : payload.length + 28 < 65536) :
    nodeB.rxEthFrame frame = (nodeB, none) := by
  unfold NetNode.txUdp at htx
  split at htx
  · injection htx with hframe
    subst hframe
    unfold NetNode.rxEthFrame
    rw [decodeEthHeader_encodeEthHeader]
    dsimp only
    have hmac : (nodeB.mac != nodeB.mac) = false := by simp [bne]
    have hdecUdp :
        decapsulateUdpIpv4 (encapsulateUdpIpv4 nodeA.ip nodeB.ip srcPort dstPort payload) =
        some { src := nodeA.ip, dst := nodeB.ip, srcPort, dstPort, payload } :=
      decapsulateUdpIpv4_encapsulateUdpIpv4 nodeA.ip nodeB.ip srcPort dstPort payload 0 64
        (by omega)
    let totalLen : UInt16 := UInt16.ofNat (ipv4HeaderLen + udpHeaderLen + payload.length)
    let ipHdr : Ipv4Header :=
      { dscpEcn := 0, totalLen := totalLen, ident := 0, flagsFrag := 0,
        ttl := 64, proto := protoUdp, src := nodeA.ip, dst := nodeB.ip }
    let udpZero := encodeUdpPacket { srcPort, dstPort, checksum := 0, payload }
    let csum := udpTransmitChecksum nodeA.ip nodeB.ip udpZero
    let udpBytes := encodeUdpPacket { srcPort, dstPort, checksum := csum, payload }
    have htotNat : totalLen.toNat = 28 + payload.length := by
      rw [UInt16.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by unfold ipv4HeaderLen udpHeaderLen; omega)
    have hge20 : 20 ≤ ipHdr.totalLen.toNat := by
      change 20 ≤ totalLen.toNat
      omega
    have hdecIp :
        decodeIpv4Header (encapsulateUdpIpv4 nodeA.ip nodeB.ip srcPort dstPort payload) =
        some (ipHdr, udpBytes) := by
      unfold encapsulateUdpIpv4
      exact decodeIpv4Header_encodeIpv4Header ipHdr udpBytes hge20
    simp only [hmac, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      show (etherTypeIpv4 == etherTypeArp) = false by rfl,
      beq_self_eq_true, hdecIp, ipHdr,
      show (nodeB.ip != nodeB.ip) = false by simp [bne],
      hdecUdp, hunbound, Bool.and_false]
  · cases htx

private theorem NetNode.handleTcpSegment_with_checksum
    (node : NetNode) (srcMac : MacAddr) (peerIp : Ipv4Addr) (hdr : TcpHeader) (c : UInt16) :
    node.handleTcpSegment srcMac peerIp { hdr with checksum := c } =
      node.handleTcpSegment srcMac peerIp hdr := by
  rfl

/-- Any TCP Ethernet frame constructed by `nodeA.txTcpSegment nodeB.mac nodeB.ip hdr` passes
Ethernet, IPv4, and TCP pseudo-header checksum verification on `nodeB.rxEthFrame` and
dispatches `hdr` directly into `nodeB.handleTcpSegment`. -/
theorem NetNode.rxEthFrame_txTcpSegment
    (nodeA nodeB : NetNode) (hdr : TcpHeader) :
    nodeB.rxEthFrame (nodeA.txTcpSegment nodeB.mac nodeB.ip hdr) =
      nodeB.handleTcpSegment nodeA.mac nodeA.ip hdr := by
  unfold NetNode.txTcpSegment NetNode.rxEthFrame
  rw [List.append_assoc, decodeEthHeader_encodeEthHeader]
  dsimp only
  have hmac : (nodeB.mac != nodeB.mac) = false := by simp [bne]
  simp only [hmac, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    show (etherTypeIpv4 == etherTypeArp) = false by rfl, beq_self_eq_true]
  let ipHdr : Ipv4Header :=
    { dscpEcn   := 0
      totalLen  := UInt16.ofNat (ipv4HeaderLen + tcpHeaderLen)
      ident     := 0
      flagsFrag := 0
      ttl       := 64
      proto     := protoTcp
      src       := nodeA.ip
      dst       := nodeB.ip }
  let signed := signTcpHeader nodeA.ip nodeB.ip hdr
  have hge20 : 20 ≤ ipHdr.totalLen.toNat := by
    change 20 ≤ (UInt16.ofNat (ipv4HeaderLen + tcpHeaderLen)).toNat
    decide
  have hdecIp :
      decodeIpv4Header (encodeIpv4Header ipHdr ++ encodeTcpHeader signed) =
      some (ipHdr, encodeTcpHeader signed) :=
    decodeIpv4Header_encodeIpv4Header ipHdr (encodeTcpHeader signed) hge20
  change (match decodeIpv4Header (encodeIpv4Header ipHdr ++ encodeTcpHeader signed) with
    | _ => _) = _
  rw [hdecIp]
  dsimp only [ipHdr]
  have hip : (nodeB.ip != nodeB.ip) = false := by simp [bne]
  simp only [hip, Bool.false_eq_true, ↓reduceIte,
    show (protoTcp == protoUdp) = false by rfl, beq_self_eq_true]
  have hpayLen :
      (UInt16.ofNat (ipv4HeaderLen + tcpHeaderLen)).toNat - ipv4HeaderLen =
      (encodeTcpHeader signed).length := by
    rw [encodeTcpHeader_length]
    rfl
  have htake :
      takeBytes ((UInt16.ofNat (ipv4HeaderLen + tcpHeaderLen)).toNat - ipv4HeaderLen)
        (encodeTcpHeader signed) =
      some (encodeTcpHeader signed, []) := by
    rw [hpayLen]
    simpa using takeBytes_append (encodeTcpHeader signed) []
  rw [htake]
  dsimp only
  have hcsum : tcpPseudoChecksum nodeA.ip nodeB.ip (encodeTcpHeader signed) = 0 :=
    tcpPseudoChecksum_signTcpHeader nodeA.ip nodeB.ip hdr
  rw [hcsum]
  have hzero : ((0 : UInt16) != 0) = false := rfl
  simp only [hzero, Bool.false_eq_true, ↓reduceIte]
  have hdecTcp : decodeTcpHeader (encodeTcpHeader signed) = some (signed, []) := by
    simpa using decodeTcpHeader_encodeTcpHeader signed []
  rw [hdecTcp]
  exact NetNode.handleTcpSegment_with_checksum nodeB nodeA.mac nodeA.ip hdr _

/-- **Wire-Level Ethernet ARP Resolution:** broadcasting an Ethernet II ARP request for
`nodeB.ip` teaches `nodeB` the sender's `(nodeA.ip, nodeA.mac)` and returns a unicast
Ethernet II ARP reply whose reception teaches `nodeA` `(nodeB.ip, nodeB.mac)` with no
further reply. -/
theorem NetNode.arp_eth_roundtrip (nodeA nodeB : NetNode) :
    let req : ArpPacket :=
      { op := .request, sha := nodeA.mac, spa := nodeA.ip, tha := MacAddr.zero, tpa := nodeB.ip }
    let reqEth : EthHeader :=
      { dst := broadcastMac, src := nodeA.mac, etherType := etherTypeArp }
    let resB := nodeB.rxEthFrame (encodeEthHeader reqEth ++ encodeArp req)
    ∃ replyFrame,
      resB.2 = some replyFrame ∧
      resB.1.arp.lookup nodeA.ip = some nodeA.mac ∧
      let resA := nodeA.rxEthFrame replyFrame
      resA.1.arp.lookup nodeB.ip = some nodeB.mac ∧ resA.2 = none := by
  let req : ArpPacket :=
    { op := .request, sha := nodeA.mac, spa := nodeA.ip, tha := MacAddr.zero, tpa := nodeB.ip }
  let reqEth : EthHeader :=
    { dst := broadcastMac, src := nodeA.mac, etherType := etherTypeArp }
  let reply : ArpPacket :=
    { op := .reply, sha := nodeB.mac, spa := nodeB.ip, tha := nodeA.mac, tpa := nodeA.ip }
  let replyEth : EthHeader :=
    { dst := nodeA.mac, src := nodeB.mac, etherType := etherTypeArp }
  let replyFrame := encodeEthHeader replyEth ++ encodeArp reply
  have hdecReq : decodeArp (encodeArp req) = some (req, []) := by
    simpa using decodeArp_encodeArp req []
  have hdecRep : decodeArp (encodeArp reply) = some (reply, []) := by
    simpa using decodeArp_encodeArp reply []
  refine ⟨replyFrame, ?_, ?_, ?_, ?_⟩
  · unfold NetNode.rxEthFrame
    rw [decodeEthHeader_encodeEthHeader]
    simp only [show (broadcastMac != broadcastMac) = false by simp [bne],
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hdecReq,
      handleArp, req, Bool.and_self]
    rfl
  · unfold NetNode.rxEthFrame
    rw [decodeEthHeader_encodeEthHeader]
    simp only [show (broadcastMac != broadcastMac) = false by simp [bne],
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hdecReq,
      handleArp, req, Bool.and_self]
    exact ArpTable.lookup_upsert_same nodeB.arp nodeA.ip nodeA.mac
  · unfold NetNode.rxEthFrame
    dsimp only [replyFrame]
    rw [decodeEthHeader_encodeEthHeader]
    simp only [replyEth, show (nodeA.mac != nodeA.mac) = false by simp [bne],
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hdecRep,
      handleArp, reply, show (ArpOp.reply == ArpOp.request) = false by rfl]
    exact ArpTable.lookup_upsert_same nodeA.arp nodeB.ip nodeB.mac
  · unfold NetNode.rxEthFrame
    dsimp only [replyFrame]
    rw [decodeEthHeader_encodeEthHeader]
    simp only [replyEth, show (nodeA.mac != nodeA.mac) = false by simp [bne],
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hdecRep,
      handleArp, reply, show (ArpOp.reply == ArpOp.request) = false by rfl]

/-- **TCP Pseudo-Header Checksum Gate:** any Ethernet + IPv4 + TCP frame whose TCP segment
fails RFC 9293 pseudo-header checksum verification is dropped with zero state mutation. -/
theorem NetNode.rxEthFrame_drops_bad_tcp_checksum
    (node : NetNode) (eth : EthHeader) (ipHdr : Ipv4Header) (tcpBytes trailing : List UInt8)
    (heth : eth.etherType = etherTypeIpv4)
    (hproto : ipHdr.proto = protoTcp)
    (hlen : ipHdr.totalLen.toNat = ipv4HeaderLen + tcpBytes.length)
    (hbad : tcpPseudoChecksum ipHdr.src ipHdr.dst tcpBytes ≠ 0) :
    node.rxEthFrame (encodeEthHeader eth ++ encodeIpv4Header ipHdr ++ tcpBytes ++ trailing) =
      (node, none) := by
  have hframe :
      encodeEthHeader eth ++ encodeIpv4Header ipHdr ++ tcpBytes ++ trailing =
      encodeEthHeader eth ++ (encodeIpv4Header ipHdr ++ (tcpBytes ++ trailing)) := by
    simp [List.append_assoc]
  rw [hframe]
  unfold NetNode.rxEthFrame
  rw [decodeEthHeader_encodeEthHeader]
  dsimp only
  cases hmac : (eth.dst != node.mac && eth.dst != broadcastMac) with
  | true => simp
  | false =>
    have hge20 : 20 ≤ ipHdr.totalLen.toNat := by unfold ipv4HeaderLen at hlen; omega
    have hdecIp :
        decodeIpv4Header (encodeIpv4Header ipHdr ++ (tcpBytes ++ trailing)) =
        some (ipHdr, tcpBytes ++ trailing) :=
      decodeIpv4Header_encodeIpv4Header ipHdr (tcpBytes ++ trailing) hge20
    simp only [Bool.false_eq_true, ↓reduceIte, heth,
      show (etherTypeIpv4 == etherTypeArp) = false by rfl, beq_self_eq_true, hdecIp]
    cases hip : (ipHdr.dst != node.ip) with
    | true => simp
    | false =>
      have hpay : ipHdr.totalLen.toNat - ipv4HeaderLen = tcpBytes.length := by omega
      have htake : takeBytes (ipHdr.totalLen.toNat - ipv4HeaderLen) (tcpBytes ++ trailing) =
          some (tcpBytes, trailing) := by
        rw [hpay]
        exact takeBytes_append tcpBytes trailing
      have hne0 : (tcpPseudoChecksum ipHdr.src ipHdr.dst tcpBytes != 0) = true := by
        simp [bne, beq_false_of_ne hbad]
      simp only [Bool.false_eq_true, ↓reduceIte, hproto,
        show (protoTcp == protoUdp) = false by rfl, beq_self_eq_true, htake, hne0]

/-- Every TCP control Ethernet frame produced by `NetNode.txTcpSegment` is exactly 54 bytes
(14-byte Ethernet II + 20-byte IPv4 + 20-byte TCP). -/
theorem NetNode.txTcpSegment_length
    (node : NetNode) (dstMac : MacAddr) (dstIp : Ipv4Addr) (hdr : TcpHeader) :
    (node.txTcpSegment dstMac dstIp hdr).length = 54 := by
  unfold NetNode.txTcpSegment
  simp [List.length_append, encodeEthHeader_length, encodeIpv4Header_length,
    encodeTcpHeader_length]

/-- **Wire-Level TCP RST Abort:** receiving a valid TCP RST segment for any non-closed
tracked connection transitions that connection directly to `TcpState.closed` and emits
no reply frame. -/
theorem NetNode.tcp_rst_closes_connection
    (peer node : NetNode) (conn : TcpConnEntry) (seqNum ackNum : UInt32)
    (hconn : lookupTcpConn node.tcpConns conn.key = some conn)
    (hkey : conn.key.peerIp = peer.ip)
    (hopen : conn.state ≠ .closed) :
    let rstHdr : TcpHeader :=
      { srcPort := conn.key.peerPort
        dstPort := conn.key.localPort
        seqNum  := seqNum
        ackNum  := ackNum
        flags   := { rst := true }
        window  := 0 }
    let res := node.rxEthFrame (peer.txTcpSegment node.mac node.ip rstHdr)
    (lookupTcpConn res.1.tcpConns conn.key).map (·.state) = some .closed ∧
    res.2 = none := by
  dsimp only
  rw [NetNode.rxEthFrame_txTcpSegment]
  unfold NetNode.handleTcpSegment
  dsimp only
  have hkeyMatch :
      ({ localPort := conn.key.localPort, peerIp := peer.ip, peerPort := conn.key.peerPort } :
        TcpConnKey) = conn.key := by
    cases hk : conn.key with
    | mk lp pi pp =>
      rw [hk] at hkey
      dsimp only at hkey
      rw [hkey]
  have hrst := tcpStep_rst_always_closes hopen
  rw [hkeyMatch]
  simp only [↓reduceIte, hconn, hrst]
  have hkeyEq : { conn with state := TcpState.closed }.key = conn.key := rfl
  refine ⟨?_, trivial⟩
  rw [← hkeyEq, lookupTcpConn_upsert_same]
  rfl

/-- Parametric wire-level RFC 9293 3-way TCP handshake over real Ethernet + IPv4 + TCP frames:
whenever `client` is permitted to connect to `(server.ip, serverPort)` and `server` is
listening on `serverPort` with no pre-existing entry for this 4-tuple, the 3-packet wire
exchange (`SYN → SYN-ACK → ACK`) drives both endpoints to `TcpState.established`. -/
theorem NetNode.tcp_wire_handshake_parametric
    (client server : NetNode) (clientPort serverPort : UInt16) (initSeq : UInt32)
    (hperm : client.policy.permits (.tcpConnect server.ip.toUInt32 serverPort.toNat)
      client.tcpConns.length = true)
    (hlisten : server.tcpListenPorts.contains serverPort = true)
    (hfresh : lookupTcpConn server.tcpConns
      { localPort := serverPort, peerIp := client.ip, peerPort := clientPort } = none) :
    ∃ client1 synFrame server1 synAckFrame client2 ackFrame server2,
      client.tcpActiveOpen server.mac server.ip clientPort serverPort initSeq =
        some (client1, synFrame) ∧
      server.rxEthFrame synFrame = (server1, some synAckFrame) ∧
      client1.rxEthFrame synAckFrame = (client2, some ackFrame) ∧
      server1.rxEthFrame ackFrame = (server2, none) ∧
      (lookupTcpConn client2.tcpConns
        { localPort := clientPort, peerIp := server.ip, peerPort := serverPort }).map
        (·.state) = some .established ∧
      (lookupTcpConn server2.tcpConns
        { localPort := serverPort, peerIp := client.ip, peerPort := clientPort }).map
        (·.state) = some .established := by
  let cKey : TcpConnKey :=
    { localPort := clientPort, peerIp := server.ip, peerPort := serverPort }
  let sKey : TcpConnKey :=
    { localPort := serverPort, peerIp := client.ip, peerPort := clientPort }
  let cEntry1 : TcpConnEntry :=
    { key := cKey, state := .synSent, localSeq := initSeq + 1, peerSeq := 0 }
  let client1 : NetNode :=
    { client with tcpConns := upsertTcpConn client.tcpConns cEntry1 }
  let synHdr : TcpHeader :=
    { srcPort := clientPort, dstPort := serverPort, seqNum := initSeq, ackNum := 0,
      flags := { syn := true }, window := 65535 }
  let synFrame := client.txTcpSegment server.mac server.ip synHdr
  let sEntry1 : TcpConnEntry :=
    { key := sKey, state := .synReceived, localSeq := serverInitSeq + 1, peerSeq := initSeq + 1 }
  let server1 : NetNode :=
    { server with tcpConns := upsertTcpConn server.tcpConns sEntry1 }
  let synAckHdr : TcpHeader :=
    { srcPort := serverPort, dstPort := clientPort, seqNum := serverInitSeq,
      ackNum := initSeq + 1, flags := { syn := true, ack := true }, window := 65535 }
  let synAckFrame := server.txTcpSegment client.mac client.ip synAckHdr
  let cEntry2 : TcpConnEntry :=
    { key := cKey, state := .established, localSeq := initSeq + 1, peerSeq := serverInitSeq + 1 }
  let client2 : NetNode :=
    { client1 with tcpConns := upsertTcpConn client1.tcpConns cEntry2 }
  let ackHdr : TcpHeader :=
    { srcPort := clientPort, dstPort := serverPort, seqNum := initSeq + 1,
      ackNum := serverInitSeq + 1, flags := { ack := true }, window := 65535 }
  let ackFrame := client1.txTcpSegment server.mac server.ip ackHdr
  let sEntry2 : TcpConnEntry :=
    { key := sKey, state := .established, localSeq := serverInitSeq + 1, peerSeq := initSeq + 1 }
  let server2 : NetNode :=
    { server1 with tcpConns := upsertTcpConn server1.tcpConns sEntry2 }
  refine ⟨client1, synFrame, server1, synAckFrame, client2, ackFrame, server2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Step 1: client active open builds SYN frame
    unfold NetNode.tcpActiveOpen
    simp only [hperm, ↓reduceIte, tcpStep]
    rfl
  · -- Step 2: server receives SYN and emits SYN-ACK frame
    rw [NetNode.rxEthFrame_txTcpSegment]
    unfold NetNode.handleTcpSegment
    dsimp only [synHdr]
    change (if false then _ else if true && !false && !false then _ else _) = _
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self, hfresh,
      hlisten, tcpStep]
    rfl
  · -- Step 3: client1 receives SYN-ACK and emits ACK frame
    have hframeEq : synAckFrame = server.txTcpSegment client1.mac client1.ip synAckHdr := rfl
    rw [hframeEq, NetNode.rxEthFrame_txTcpSegment]
    unfold NetNode.handleTcpSegment
    dsimp only [synAckHdr]
    have hlookupC1 :
        lookupTcpConn client1.tcpConns
          { localPort := clientPort, peerIp := server.ip, peerPort := serverPort } =
        some cEntry1 :=
      lookupTcpConn_upsert_same client.tcpConns cEntry1
    change (if false then _ else if true && !true && !false then _ else
      if true && true && !false then _ else _) = _
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.and_false,
      Bool.and_true]
    rw [hlookupC1]
    dsimp only [cEntry1]
    have hseq : (initSeq + 1 != initSeq + 1) = false := by simp [bne]
    simp only [hseq, Bool.false_eq_true, ↓reduceIte, tcpStep]
    rfl
  · -- Step 4: server1 receives ACK and completes handshake
    have hframeEq : ackFrame = client1.txTcpSegment server1.mac server1.ip ackHdr := rfl
    rw [hframeEq, NetNode.rxEthFrame_txTcpSegment]
    unfold NetNode.handleTcpSegment
    dsimp only [ackHdr]
    have hlookupS1 :
        lookupTcpConn server1.tcpConns
          { localPort := serverPort, peerIp := client.ip, peerPort := clientPort } =
        some sEntry1 :=
      lookupTcpConn_upsert_same server.tcpConns sEntry1
    change (if false then _ else if false && !true && !false then _ else
      if false && true && !false then _ else if true && !false && !false then _ else _) = _
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.false_and, Bool.and_true]
    rw [hlookupS1]
    dsimp only [sEntry1]
    have hseq1 : (serverInitSeq + 1 != serverInitSeq + 1) = false := by simp [bne]
    have hseq2 : (initSeq + 1 != initSeq + 1) = false := by simp [bne]
    simp only [hseq1, hseq2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, tcpStep]
    rfl
  · -- Client connection is ESTABLISHED
    have hlookupC2 :
        lookupTcpConn client2.tcpConns
          { localPort := clientPort, peerIp := server.ip, peerPort := serverPort } =
        some cEntry2 :=
      lookupTcpConn_upsert_same client1.tcpConns cEntry2
    rw [hlookupC2]
    rfl
  · -- Server connection is ESTABLISHED
    have hlookupS2 :
        lookupTcpConn server2.tcpConns
          { localPort := serverPort, peerIp := client.ip, peerPort := clientPort } =
        some sEntry2 :=
      lookupTcpConn_upsert_same server1.tcpConns sEntry2
    rw [hlookupS2]
    rfl

/-- Concrete client node (`10.0.0.1`, MAC `02:00:00:00:00:01`) permitted to open TCP
connections on ports `1..65535`. -/
def handshakeClientNode : NetNode :=
  { mac := ⟨0x02, 0x00, 0x00, 0x00, 0x00, 0x01⟩
    ip  := ⟨10, 0, 0, 1⟩
    policy :=
      { allowTcpConnect := true
        allowTcpListen  := false
        allowUdp        := true
        allowExternal   := true
        portMin         := 1
        portMax         := 65535
        maxSockets      := 16 } }

/-- Concrete server node (`10.0.0.2`, MAC `02:00:00:00:00:02`) listening on TCP port `8080`. -/
def handshakeServerNode : NetNode :=
  { mac := ⟨0x02, 0x00, 0x00, 0x00, 0x00, 0x02⟩
    ip  := ⟨10, 0, 0, 2⟩
    policy :=
      { allowTcpConnect := false
        allowTcpListen  := true
        allowUdp        := true
        allowExternal   := true
        portMin         := 1
        portMax         := 65535
        maxSockets      := 16 }
    tcpListenPorts := [8080] }

/-- **End-to-End Wire TCP 3-Way Handshake:** executes the real 3-packet Ethernet + IPv4 + TCP
exchange (`SYN → SYN-ACK → ACK`) between `handshakeClientNode` and `handshakeServerNode`
(listening on port `8080`), proving both endpoints reach `TcpState.established`. -/
theorem NetNode.tcp_wire_handshake_end_to_end :
    ∃ client1 synFrame server1 synAckFrame client2 ackFrame server2,
      handshakeClientNode.tcpActiveOpen handshakeServerNode.mac handshakeServerNode.ip
        40000 8080 500 = some (client1, synFrame) ∧
      handshakeServerNode.rxEthFrame synFrame = (server1, some synAckFrame) ∧
      client1.rxEthFrame synAckFrame = (client2, some ackFrame) ∧
      server1.rxEthFrame ackFrame = (server2, none) ∧
      (lookupTcpConn client2.tcpConns
        { localPort := 40000, peerIp := handshakeServerNode.ip, peerPort := 8080 }).map
        (·.state) = some .established ∧
      (lookupTcpConn server2.tcpConns
        { localPort := 8080, peerIp := handshakeClientNode.ip, peerPort := 40000 }).map
        (·.state) = some .established :=
  NetNode.tcp_wire_handshake_parametric
    handshakeClientNode handshakeServerNode 40000 8080 500
    (by decide) (by decide) rfl

/-! ## 4. L2 Virtual Switch & Port Isolation (`SwitchPort`, `VirtualSwitch`) -/

/-- A single switch port binding a numeric `portId` to its attached `NetNode`. -/
structure SwitchPort where
  portId : Nat
  node   : NetNode
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Layer-2 virtual Ethernet switch connecting a list of virtual NIC ports. -/
structure VirtualSwitch where
  ports : List SwitchPort
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Deliver a raw Ethernet frame across `ports`, updating only targeted ports and collecting
`(portId, replyFrame)` pairs emitted by receiving NICs. -/
def VirtualSwitch.deliverPorts (dstMac : MacAddr) (isBcast : Bool) (srcPort : Nat)
    (frame : List UInt8) : List SwitchPort → List SwitchPort × List (Nat × List UInt8)
  | [] => ([], [])
  | sp :: rest =>
    let shouldDeliver :=
      if isBcast then sp.portId != srcPort
      else sp.node.mac == dstMac
    let (sp', replyOpt) :=
      if shouldDeliver then
        let (node', rep?) := sp.node.rxEthFrame frame
        ({ sp with node := node' }, rep?)
      else
        (sp, none)
    let (rest', replies) := VirtualSwitch.deliverPorts dstMac isBcast srcPort frame rest
    let replies' :=
      match replyOpt with
      | some rep => (sp.portId, rep) :: replies
      | none     => replies
    (sp' :: rest', replies')

/-- Forward a raw Ethernet II frame entering on `srcPort`:
- Drops malformed frames (`decodeEthHeader = none`) with zero state change.
- Broadcast (`dst == broadcastMac`) floods to every port with `portId ≠ srcPort`.
- Unicast (`dst ≠ broadcastMac`) delivers strictly to ports with `node.mac == eth.dst`. -/
def VirtualSwitch.deliverFrame (sw : VirtualSwitch) (srcPort : Nat) (frame : List UInt8) :
    VirtualSwitch × List (Nat × List UInt8) :=
  match decodeEthHeader frame with
  | none => (sw, [])
  | some (eth, _body) =>
    let isBcast := eth.dst == broadcastMac
    let (ports', replies) :=
      VirtualSwitch.deliverPorts eth.dst isBcast srcPort frame sw.ports
    ({ ports := ports' }, replies)

private theorem VirtualSwitch.deliverPorts_unicast_mem
    (dstMac : MacAddr) (srcPort : Nat) (frame : List UInt8)
    (ports : List SwitchPort) (sp : SwitchPort)
    (hmem : sp ∈ ports) (hne : sp.node.mac ≠ dstMac) :
    sp ∈ (VirtualSwitch.deliverPorts dstMac false srcPort frame ports).1 := by
  induction ports with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold VirtualSwitch.deliverPorts
    dsimp only
    rcases List.mem_cons.mp hmem with rfl | htl
    · have hfalse : (sp.node.mac == dstMac) = false := beq_false_of_ne hne
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih htl)

private theorem VirtualSwitch.deliverPorts_unicast_getElem?
    (dstMac : MacAddr) (srcPort : Nat) (frame : List UInt8)
    (ports : List SwitchPort) (i : Nat) (sp : SwitchPort)
    (hget : ports[i]? = some sp) (hne : sp.node.mac ≠ dstMac) :
    (VirtualSwitch.deliverPorts dstMac false srcPort frame ports).1[i]? = some sp := by
  induction ports generalizing i with
  | nil => simp at hget
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      rw [← hget] at hne ⊢
      unfold VirtualSwitch.deliverPorts
      have hfalse : (hd.node.mac == dstMac) = false := beq_false_of_ne hne
      simp only [Bool.false_eq_true, ↓reduceIte, hfalse, List.getElem?_cons_zero]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      unfold VirtualSwitch.deliverPorts
      simp only [List.getElem?_cons_succ]
      exact ih k hget

private theorem VirtualSwitch.deliverPorts_unicast_replies
    (dstMac : MacAddr) (srcPort : Nat) (frame : List UInt8)
    (ports : List SwitchPort) (pid : Nat) (rep : List UInt8)
    (hmem : (pid, rep) ∈ (VirtualSwitch.deliverPorts dstMac false srcPort frame ports).2) :
    ∃ sp ∈ ports, sp.portId = pid ∧ sp.node.mac = dstMac := by
  induction ports with
  | nil =>
    unfold VirtualSwitch.deliverPorts at hmem
    cases hmem
  | cons hd tl ih =>
    unfold VirtualSwitch.deliverPorts at hmem
    dsimp only at hmem
    cases hmatch : (hd.node.mac == dstMac) with
    | false =>
      simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hmem
      obtain ⟨sp, hspMem, hpid, hmac⟩ := ih hmem
      exact ⟨sp, List.mem_cons_of_mem hd hspMem, hpid, hmac⟩
    | true =>
      simp only [hmatch] at hmem
      cases hrep : (hd.node.rxEthFrame frame).2 with
      | none =>
        rw [hrep] at hmem
        obtain ⟨sp, hspMem, hpid, hmac⟩ := ih hmem
        exact ⟨sp, List.mem_cons_of_mem hd hspMem, hpid, hmac⟩
      | some r =>
        rw [hrep] at hmem
        rcases List.mem_cons.mp hmem with hhead | htail
        · injection hhead with hpidEq _
          exact ⟨hd, List.mem_cons_self, hpidEq.symm, beq_iff_eq.mp hmatch⟩
        · obtain ⟨sp, hspMem, hpid, hmac⟩ := ih htail
          exact ⟨sp, List.mem_cons_of_mem hd hspMem, hpid, hmac⟩

/-- **L2 Switch Unicast Port Isolation:** for any unicast Ethernet frame
(`eth.dst ≠ broadcastMac`), every switch port `sp ∈ sw.ports` whose MAC does not match
`eth.dst` retains its exact unmodified `SwitchPort` (and `NetNode`) in `sw'.ports`. -/
theorem VirtualSwitch.unicast_isolation
    (sw : VirtualSwitch) (srcPort : Nat) (eth : EthHeader) (body : List UInt8)
    (huni : eth.dst ≠ broadcastMac)
    (sp : SwitchPort) (hmem : sp ∈ sw.ports) (hne : sp.node.mac ≠ eth.dst) :
    sp ∈ (sw.deliverFrame srcPort (encodeEthHeader eth ++ body)).1.ports := by
  unfold VirtualSwitch.deliverFrame
  rw [decodeEthHeader_encodeEthHeader]
  have hbcast : (eth.dst == broadcastMac) = false := beq_false_of_ne huni
  simp only [hbcast]
  exact VirtualSwitch.deliverPorts_unicast_mem eth.dst srcPort
    (encodeEthHeader eth ++ body) sw.ports sp hmem hne

/-- **Positional L2 Switch Unicast Isolation:** non-target switch ports remain identical at
their exact slot index `i` in `sw'.ports`. -/
theorem VirtualSwitch.unicast_isolation_at
    (sw : VirtualSwitch) (srcPort : Nat) (eth : EthHeader) (body : List UInt8)
    (huni : eth.dst ≠ broadcastMac)
    (i : Nat) (sp : SwitchPort)
    (hget : sw.ports[i]? = some sp) (hne : sp.node.mac ≠ eth.dst) :
    (sw.deliverFrame srcPort (encodeEthHeader eth ++ body)).1.ports[i]? = some sp := by
  unfold VirtualSwitch.deliverFrame
  rw [decodeEthHeader_encodeEthHeader]
  have hbcast : (eth.dst == broadcastMac) = false := beq_false_of_ne huni
  simp only [hbcast]
  exact VirtualSwitch.deliverPorts_unicast_getElem? eth.dst srcPort
    (encodeEthHeader eth ++ body) sw.ports i sp hget hne

/-- **Zero Cross-Port Reply Leakage:** any reply emitted by a unicast `deliverFrame` originates
exclusively from a switch port matching `eth.dst`. -/
theorem VirtualSwitch.unicast_replies_only_from_dst
    (sw : VirtualSwitch) (srcPort : Nat) (eth : EthHeader) (body : List UInt8)
    (huni : eth.dst ≠ broadcastMac)
    (pid : Nat) (rep : List UInt8)
    (hmem : (pid, rep) ∈ (sw.deliverFrame srcPort (encodeEthHeader eth ++ body)).2) :
    ∃ sp ∈ sw.ports, sp.portId = pid ∧ sp.node.mac = eth.dst := by
  unfold VirtualSwitch.deliverFrame at hmem
  rw [decodeEthHeader_encodeEthHeader] at hmem
  have hbcast : (eth.dst == broadcastMac) = false := beq_false_of_ne huni
  simp only [hbcast] at hmem
  exact VirtualSwitch.deliverPorts_unicast_replies eth.dst srcPort
    (encodeEthHeader eth ++ body) sw.ports pid rep hmem

/-- **Broadcast Source Exclusion:** flooding a broadcast frame never feeds back into the
originating `srcPort`. -/
theorem VirtualSwitch.broadcast_excludes_source
    (sw : VirtualSwitch) (srcPort : Nat) (eth : EthHeader) (body : List UInt8)
    (hbcast : eth.dst = broadcastMac)
    (sp : SwitchPort) (hmem : sp ∈ sw.ports) (hsrc : sp.portId = srcPort) :
    sp ∈ (sw.deliverFrame srcPort (encodeEthHeader eth ++ body)).1.ports := by
  rcases sw with ⟨ports⟩
  unfold VirtualSwitch.deliverFrame
  rw [decodeEthHeader_encodeEthHeader]
  simp only [hbcast, beq_self_eq_true]
  dsimp only at hmem ⊢
  induction ports with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold VirtualSwitch.deliverPorts
    dsimp only
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [hsrc, show (srcPort != srcPort) = false by simp [bne],
        Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih htl)

end IxOS.NetStack
