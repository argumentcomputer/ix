import IxOS.Fs
import IxOS.Abi
import IxOS.FsAbi
import IxOS.Net

/-!
# `IxOS.NetVirtActor` — 100% Pure-Ix Zero-`IoCap` Virtual Switch Network SIP

Pure-Lean (`Init`-only, universe-0, zero-`NatLib`, `IxCC`-compilable) multi-client virtual
loopback TCP + UDP network switch actor replacing `demos/virt_net_sip.c` with ZERO C and
ZERO `IoCap` (`netHolder` not required; spawned via plain `spawn-bidir`).

## Architecture & Invariants
1. **Exact `tender.c` `ixos_actor_entry` ABI (`VirtNetEvent` tags `0..7`, `VirtNetStep` tags `0..29`):**
   - Boots via `getBootInfo` (`tag 23`) unpacking root `(reqCid, respCid)` from `(ch0, ch1)`.
   - Multiplexes all active `VirtCapSlot`s with zero busy-wait via `recvAnyChan` (`tag 28`),
     rotating the served slot to the tail of `caps` on every request for round-robin fairness.
   - Automatically reclaims every socket owned by a dead client whenever `recvAnyChan` delivers
     `err code` with `FsAbi.recvAnyEofBit` (`0x100000000`) set (`closedCid = code &&& 0xFFFFFFFF`),
     marking paired TCP peers `peerClosed := true` so peer `recv` delivers clean FIN EOF after
     draining buffered bytes.
   - Mints strictly attenuated child `NetCap`s on `NetReq.mintCap` via `openChanPeer` (`tag 29`,
     `senderIsCaller = 0` for `subReqCid`, `senderIsCaller = 1` for `subRespCid`).
2. **Complete Dual-Stack `NetReq` (`tags 0..16`) / `NetResp` (`tags 0..10`) Wire Compatibility:**
   - Root capability defaults to `allowMask = 23` (`capMaskLoopbackDual`), `portMin = 1`,
     `portMax = 65535`, `maxSockets = 32`, and reports `backendKind = 2` (`VIRTIO_NET`).
   - Supports IPv4 loopback (`127.0.0.0/8`) and IPv6 loopback (`::1`) TCP listeners, pending
     accept queues (preserving pre-accept client writes & closes), paired TCP byte streams
     with a hard `maxTcpRxBytes` (`16384` bytes = 16 KiB) per-connection `rxQueue` cap
     (returning `errAgain` on backpressure to prevent slab exhaustion),
     IPv4/IPv6 UDP sockets & datagram inboxes, monotonic `mintCap` non-amplification, and
     root-only `quit` (logging `actor-log tag=770 v0=totalOps v1=0` before exiting `0`).
   - Rejects external IPv4/IPv6 addresses and IPv4-mapped IPv6 (`::ffff:0:0/96`) whenever the
     `capExternal` (`8`) bit is clear.
3. **Zero `NatLib` in All Runtime Paths & Machine-Checked Soundness Theorems:**
   - Every runtime transition reachable from `runPureVirtNetActor` uses exclusively `UInt64`,
     `UInt8`, `List`, `ByteArray`, and `IxOS.Fs.{u8Eq, u64Eq, u64Lt, byteArrayLenU64}` with
     pure structural recursion (zero `Nat` arithmetic/comparisons, zero `WellFounded.fix`).
   - Proves address confinement (`virtCapAllowsAddr4_blocks_external`,
     `virtCapAllowsAddr6_blocks_ipv4_mapped`, `virtCapAllowsAddr6_allows_loopback`),
     monotonic attenuation (`virtMintNonAmplifying_rejects_escalation`), lossless UDP & TCP
     data-plane roundtrips (`virtUdp_roundtrip`, `virtTcp_connect_accept_send_recv`),
     bounded TCP `rxQueue` backpressure (`virtTcp_send_backpressures_full_rxQueue`), and
     complete owner socket reclamation (`virtClose_cleans_owner_sockets`) using exclusively
     the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxOS.NetVirtActor

open IxOS.Fs (u8Eq u64Eq u64Lt byteArrayLenU64)
open IxOS.Abi (Hash256 StreamConfig DynSpawnArg CatalogReq CatalogResp netReqHash netRespHash)
open IxOS.FsAbi (recvAnyEofBit)
open IxOS.Net

/-! ## 1. Extended `ixos_actor_entry` Actor ABI (`tags 0..7` / `0..29`) -/

/-- Actor event matching `IxOS/tender/tender.c` `ixos_actor_entry` (`evTag 0..7`).
- `recvAnyChan` with `evTag = 2` delivers `okObj (req : NetReq) (readyCid : UInt64)` when a
  request arrives, or `err code` with `FsAbi.recvAnyEofBit` (`0x100000000`) set and
  `closedCid = code &&& 0xFFFFFFFF` when a peer closes / is killed. -/
inductive VirtNetEvent where
  | init
  | okWord    (val : UInt64)
  | okObj     (obj : NetReq) (info : UInt64)
  | err       (code : UInt64)
  | okReply   (rep : NetResp) (info : UInt64)
  | okCfg     (cfg : StreamConfig) (info : UInt64)
  | okBytes   (bs : ByteArray) (info : UInt64)
  | okCatResp (resp : CatalogResp) (info : UInt64)

/-- Actor step matching `IxOS/tender/tender.c` `ixos_actor_entry` and `IxOS.FsAbi.FsServerStep`
(`tags 0..29` in exact constructor order: `0..27` match `CapActorStep`, `28 = recvAnyChan`,
`29 = openChanPeer`). -/
inductive VirtNetStep (S : Type) where
  | exit              (code : UInt64)                                                           -- 0
  | yield             (next : S)                                                                -- 1
  | log               (code v0 v1 : UInt64) (next : S)                                          -- 2
  | sendFrozen        (chanIdx : UInt64) (val : NetResp) (next : S)                             -- 3
  | sendOwned         (chanIdx : UInt64) (val : NetResp) (next : S)                             -- 4
  | recv              (chanIdx : UInt64) (next : S)                                             -- 5
  | callWord          (slotIdx arg retOwned : UInt64) (next : S)                                -- 6
  | callFrozen        (slotIdx : UInt64) (val : NetReq) (retOwned : UInt64) (next : S)          -- 7
  | callOwned         (slotIdx : UInt64) (val : NetReq) (retOwned : UInt64) (next : S)          -- 8
  | sendStream        (chanIdx : UInt64) (val : NetResp) (next : S)                             -- 9
  | consoleReadLine   (next : S)                                                                -- 10
  | consoleWrite      (text : String) (next : S)                                                -- 11
  | lookupEntry       (target : Hash256) (next : S)                                             -- 12
  | readStoreChunk    (name : String) (offset : UInt64) (next : S)                              -- 13
  | loadCodeChunks    (chunks : List ByteArray) (next : S)                                      -- 14
  | openChan          (typeHash : Hash256) (cap : UInt64) (next : S)                            -- 15
  | killSip           (sid : UInt64) (next : S)                                                 -- 16
  | spawnTyped        (target : Hash256) (args : List DynSpawnArg) (next : S)                   -- 17
  | callPureFrozen    (target argType retType : Hash256) (val : IxOS.Fs.FsResp) (next : S)      -- 18
  | sendChan          (cid : UInt64) (typeHash : Hash256) (val : NetResp) (next : S)            -- 19
  | recvChan          (cid : UInt64) (typeHash : Hash256) (evTag : UInt64) (next : S)           -- 20
  | spawnRaw          (target : Hash256) (a0 a1 a2 : UInt64) (next : S)                         -- 21
  | sendCatChan       (cid : UInt64) (typeHash : Hash256) (val : CatalogReq) (next : S)         -- 22
  | getBootInfo       (next : S)                                                                -- 23
  | stageCodeChunk    (chunk : ByteArray) (flags : UInt64) (next : S)                           -- 24
  | dropCaps          (mask : UInt64) (next : S)                                                -- 25
  | queryMonitorStats (next : S)                                                                -- 26
  | spawnTypedCaps    (target : Hash256) (capMask : UInt64) (args : List DynSpawnArg) (next : S) -- 27
  | recvAnyChan       (cids : List UInt64) (typeHash : Hash256) (evTag : UInt64) (next : S)     -- 28
  | openChanPeer      (viaCid senderIsCaller : UInt64) (typeHash : Hash256) (cap : UInt64)
                      (next : S)                                                                -- 29

/-! ## 2. Virtual Switch Constants & Pure-Ix Zero-`NatLib` Primitives -/

/-- Backend kind reported in `NetResp.okInfo` for the pure-Ix virtual switch (`VIRTIO_NET = 2`). -/
def backendKindVirt : UInt64 := 2

/-- Root capability defaults: dual-stack loopback (`connect | listen | udp | ipv6 = 23`). -/
def rootAllowMask   : UInt64 := 23
def rootPortMin     : UInt64 := 1
def rootPortMax     : UInt64 := 65535
def rootMaxSockets  : UInt64 := 32

/-- Switch resource limits and ephemeral port window. -/
def maxCapSlots     : UInt64 := 32
def maxTotalSockets : UInt64 := 64
def maxAcceptQueue  : UInt64 := 16
def maxUdpQueue     : UInt64 := 16
/-- Hard per-connection TCP `rxQueue` buffer cap (16 KiB) preventing heap-slab exhaustion. -/
def maxTcpRxBytes   : UInt64 := 16384
def ephemPortStart  : UInt64 := 40000
def ephemPortEnd    : UInt64 := 65535

/-- Additional POSIX error numbers not exported by `IxOS.Net`. -/
def errMsgSize : UInt64 := 90

/-- `actor-log` tag emitted upon clean root `NetReq.quit` (`tag=770 v0=totalOps v1=0`). -/
def virtQuitLogTag : UInt64 := 770

/-- Full 64-bit unsigned strict less-than using only 32-bit half-word comparisons via
`IxOS.Fs.{u64Eq, u64Lt}` (zero `NatLib`, exact across all `0 ≤ a, b < 2^64`). -/
def u64Lt64 (a b : UInt64) : Bool :=
  let ahi := a >>> (32 : UInt64)
  let bhi := b >>> (32 : UInt64)
  if u64Eq ahi bhi then
    u64Lt (a &&& (0xFFFFFFFF : UInt64)) (b &&& (0xFFFFFFFF : UInt64))
  else
    u64Lt ahi bhi

/-- Full 64-bit unsigned `≤` (zero `NatLib`, exact across all `0 ≤ a, b < 2^64`). -/
def u64Le64 (a b : UInt64) : Bool :=
  u64Lt64 a b || u64Eq a b

/-- Unsigned minimum of two `UInt64`s (zero `NatLib`). -/
def u64Min (a b : UInt64) : UInt64 :=
  if u64Lt64 a b then a else b

private def revAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => revAcc (x :: acc) xs

private def listRev {α : Type} (xs : List α) : List α :=
  revAcc [] xs

private def appRev {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => appRev xs (x :: ys)

private def listApp {α : Type} (xs ys : List α) : List α :=
  appRev (revAcc [] xs) ys

private def listSnoc {α : Type} (xs : List α) (x : α) : List α :=
  listApp xs [x]

private def listLenU64Go {α : Type} (acc : UInt64) : List α → UInt64
  | [] => acc
  | _ :: xs => listLenU64Go (acc + 1) xs

/-- Tail-recursive list length as `UInt64` (zero `NatLib`). -/
def listLenU64 {α : Type} (xs : List α) : UInt64 :=
  listLenU64Go 0 xs

private def takeBytesRevCount (rem taken : UInt64) (acc : List UInt8) :
    List UInt8 → List UInt8 × List UInt8 × UInt64
  | [] => (acc, [], taken)
  | b :: bs =>
    if u64Eq rem 0 then (acc, b :: bs, taken)
    else takeBytesRevCount (rem - 1) (taken + 1) (b :: acc) bs

/-- Copy at most `maxLen` bytes of `bs` into a fresh writable `ByteArray` together with its
exact byte count (releases incoming `PF_R` IPC arenas immediately; zero `NatLib`). -/
def cloneCappedBytes (bs : ByteArray) (maxLen : UInt64) : ByteArray × UInt64 :=
  let (revTaken, _, count) := takeBytesRevCount maxLen 0 [] bs.data.toList
  (ByteArray.mk (listRev revTaken).toArray, count)

private def drainRxRev (rem : UInt64) (accRev : List UInt8) :
    List ByteArray → List UInt8 × List ByteArray
  | [] => (accRev, [])
  | chunk :: rest =>
    if u64Eq rem 0 then (accRev, chunk :: rest)
    else
      let (accRev', leftover, taken) := takeBytesRevCount rem 0 accRev chunk.data.toList
      match leftover with
      | [] =>
        let rem' := if u64Lt64 taken rem then rem - taken else 0
        drainRxRev rem' accRev' rest
      | _ :: _ =>
        (accRev', ByteArray.mk leftover.toArray :: rest)

/-- Drain up to `maxLen` bytes in FIFO order from a TCP socket's `rxQueue` (zero `NatLib`). -/
def drainRxQueue (maxLen : UInt64) (q : List ByteArray) : ByteArray × List ByteArray :=
  let (revBytes, q') := drainRxRev maxLen [] q
  (ByteArray.mk (listRev revBytes).toArray, q')

private def rxQueueBytesGo (acc : UInt64) : List ByteArray → UInt64
  | [] => acc
  | b :: rest => rxQueueBytesGo (acc + byteArrayLenU64 b) rest

/-- Total buffered bytes currently queued in a TCP socket's `rxQueue` (zero `NatLib`). -/
def rxQueueBytes (q : List ByteArray) : UInt64 :=
  rxQueueBytesGo 0 q

/-! ## 3. Virtual Switch Data Structures -/

/-- Active client capability slot holding an attenuated `NetCap` channel pair & policy. -/
structure VirtCapSlot where
  id            : UInt64
  isRoot        : Bool
  reqCid        : UInt64
  respCid       : UInt64
  allowMask     : UInt64
  portMin       : UInt64
  portMax       : UInt64
  maxSockets    : UInt64
  activeSockets : UInt64

/-- Pending TCP connection queued on a listening socket awaiting `NetReq.tcpAccept`.
Buffers any bytes the client sends (and records peer FIN) before `tcpAccept` runs. -/
structure VirtPendingConn where
  serverSockId : UInt64
  clientSockId : UInt64
  isV6         : Bool
  peerIp4      : UInt64
  peerPort     : UInt64
  rxQueue      : List ByteArray
  peerClosed   : Bool

/-- Queued IPv4 or IPv6 UDP datagram with source endpoint metadata. -/
structure VirtDgram where
  srcIp4  : UInt64
  src6a   : UInt64
  src6b   : UInt64
  src6c   : UInt64
  src6d   : UInt64
  srcPort : UInt64
  data    : ByteArray

/-- Variant state of an open in-memory virtual socket. -/
inductive VirtSockKind where
  | tcpListen4 (ip4 port backlog : UInt64) (acceptQ : List VirtPendingConn)
  | tcpListen6 (ip6a ip6b ip6c ip6d port backlog : UInt64) (acceptQ : List VirtPendingConn)
  | tcpConn    (peerSockId : UInt64) (isV6 : Bool) (rxQueue : List ByteArray) (peerClosed : Bool)
  | udp4       (ip4 port : UInt64) (dgramQueue : List VirtDgram)
  | udp6       (ip6a ip6b ip6c ip6d port : UInt64) (dgramQueue : List VirtDgram)

/-- Owned virtual socket record. -/
structure VirtSock where
  sockId     : UInt64
  ownerCapId : UInt64
  kind       : VirtSockKind

/-- Complete pure in-memory virtual switch state. -/
structure VirtNetState where
  caps          : List VirtCapSlot
  socks         : List VirtSock
  nextCapId     : UInt64
  nextSockId    : UInt64
  nextEphemPort : UInt64
  totalOps      : UInt64

/-- Construct the initial virtual switch state seeded with the root dual-stack loopback cap. -/
def initVirtNetState (rootReqCid rootRespCid : UInt64) : VirtNetState :=
  { caps :=
      [{ id := 1
         isRoot := true
         reqCid := rootReqCid
         respCid := rootRespCid
         allowMask := rootAllowMask
         portMin := rootPortMin
         portMax := rootPortMax
         maxSockets := rootMaxSockets
         activeSockets := 0 }]
    socks := []
    nextCapId := 2
    nextSockId := 1
    nextEphemPort := ephemPortStart
    totalOps := 0 }

/-! ## 4. Capability Policy Predicates (Zero `NatLib`) -/

/-- Whether a 32-bit host-byte-order IPv4 address lies in `127.0.0.0/8`. -/
def virtIsLoopbackIp4 (ip4 : UInt64) : Bool :=
  u64Eq (ip4 >>> (32 : UInt64)) 0 &&
  u64Eq ((ip4 >>> (24 : UInt64)) &&& (0xFF : UInt64)) 127

/-- Whether four 32-bit big-endian IPv6 lanes represent `::1` (`0:0:0:0:0:0:0:1`). -/
def virtIsLoopbackIp6 (a b c d : UInt64) : Bool :=
  u64Eq a 0 && u64Eq b 0 && u64Eq c 0 && u64Eq d 1

/-- Whether the upper 96 bits `(a, b, c)` fall in the IPv4-mapped IPv6 prefix `::ffff:0:0/96`. -/
def virtIsIpv4MappedIp6 (a b c : UInt64) : Bool :=
  u64Eq a 0 && u64Eq b 0 && u64Eq c (0xFFFF : UInt64)

/-- Whether all four IPv6 lanes fit in 32 bits (`< 2^32`). -/
def virtValidIp6Lanes (a b c d : UInt64) : Bool :=
  u64Eq (a >>> (32 : UInt64)) 0 &&
  u64Eq (b >>> (32 : UInt64)) 0 &&
  u64Eq (c >>> (32 : UInt64)) 0 &&
  u64Eq (d >>> (32 : UInt64)) 0

/-- Fail-closed IPv4 address check for `cap`: rejects `≥ 2^32`, and rejects all non-`127.0.0.0/8`
addresses whenever `capExternal` (`8`) is clear. -/
def virtCapAllowsAddr4 (cap : VirtCapSlot) (ip4 : UInt64) : Bool :=
  if !u64Eq (ip4 >>> (32 : UInt64)) 0 then
    false
  else if !u64Eq (cap.allowMask &&& capExternal) 0 then
    true
  else
    virtIsLoopbackIp4 ip4

/-- Fail-closed IPv6 address check for `cap`: requires valid 32-bit lanes and `capIpv6` (`16`),
and when `capExternal` (`8`) is clear explicitly blocks IPv4-mapped `::ffff:*` and permits
only `::1`. -/
def virtCapAllowsAddr6 (cap : VirtCapSlot) (a b c d : UInt64) : Bool :=
  if !virtValidIp6Lanes a b c d then
    false
  else if u64Eq (cap.allowMask &&& capIpv6) 0 then
    false
  else if !u64Eq (cap.allowMask &&& capExternal) 0 then
    true
  else if virtIsIpv4MappedIp6 a b c then
    false
  else
    virtIsLoopbackIp6 a b c d

/-- Fail-closed port check for `cap`: enforces `port ≤ 65535` and `port ∈ [portMin, portMax]`
(permitting ephemeral `port = 0` only when `allowZero = true`). -/
def virtCapAllowsPort (cap : VirtCapSlot) (port : UInt64) (allowZero : Bool) : Bool :=
  if !u64Eq (port >>> (16 : UInt64)) 0 then
    false
  else if u64Eq port 0 then
    allowZero
  else
    u64Le64 cap.portMin port && u64Le64 port cap.portMax

/-- Fail-closed monotonic non-amplification check for `NetReq.mintCap`:
child mask must be a bit-subset of `parent.allowMask`, `[reqPortMin .. reqPortMax]` must be
a non-empty subrange of `[parent.portMin .. parent.portMax]` within `0..65535`, and
`reqMaxSocks ≤ parent.maxSockets`. -/
def virtMintNonAmplifying (parent : VirtCapSlot)
    (reqMask reqPortMin reqPortMax reqMaxSocks : UInt64) : Bool :=
  u64Eq (reqMask &&& parent.allowMask) reqMask &&
  u64Eq (reqPortMin >>> (16 : UInt64)) 0 &&
  u64Eq (reqPortMax >>> (16 : UInt64)) 0 &&
  u64Le64 parent.portMin reqPortMin &&
  u64Le64 reqPortMax parent.portMax &&
  u64Le64 reqPortMin reqPortMax &&
  u64Le64 reqMaxSocks parent.maxSockets

/-! ## 5. Capability Table, Port Allocation & Socket Lifecycle Helpers -/

/-- Look up an active `VirtCapSlot` by its monotonic `id`. -/
def findCapById (caps : List VirtCapSlot) (capId : UInt64) : Option VirtCapSlot :=
  match caps with
  | [] => none
  | c :: rest => if u64Eq c.id capId then some c else findCapById rest capId

/-- Look up an active `VirtCapSlot` by its request channel ID `reqCid`. -/
def findCapByReqCid (caps : List VirtCapSlot) (reqCid : UInt64) : Option VirtCapSlot :=
  match caps with
  | [] => none
  | c :: rest => if u64Eq c.reqCid reqCid then some c else findCapByReqCid rest reqCid

private def reqCidsOf : List VirtCapSlot → List UInt64
  | [] => []
  | c :: rest => c.reqCid :: reqCidsOf rest

private def incCapSockets (capId : UInt64) : List VirtCapSlot → List VirtCapSlot
  | [] => []
  | c :: rest =>
    let c' := if u64Eq c.id capId then { c with activeSockets := c.activeSockets + 1 } else c
    c' :: incCapSockets capId rest

private def decCapSockets (capId : UInt64) : List VirtCapSlot → List VirtCapSlot
  | [] => []
  | c :: rest =>
    let c' :=
      if u64Eq c.id capId then
        let n := if u64Eq c.activeSockets 0 then 0 else c.activeSockets - 1
        { c with activeSockets := n }
      else c
    c' :: decCapSockets capId rest

private def zeroCapSockets (capId : UInt64) : List VirtCapSlot → List VirtCapSlot
  | [] => []
  | c :: rest =>
    let c' := if u64Eq c.id capId then { c with activeSockets := 0 } else c
    c' :: zeroCapSockets capId rest

private def zeroAllCapSockets : List VirtCapSlot → List VirtCapSlot
  | [] => []
  | c :: rest => { c with activeSockets := 0 } :: zeroAllCapSockets rest

private def removeCapEntry (capId : UInt64) : List VirtCapSlot → List VirtCapSlot
  | [] => []
  | c :: rest =>
    if u64Eq c.id capId then removeCapEntry capId rest else c :: removeCapEntry capId rest

private def rotateCapToBack (capId : UInt64) (caps : List VirtCapSlot) : List VirtCapSlot :=
  match findCapById caps capId with
  | none => caps
  | some c => listSnoc (removeCapEntry capId caps) c

/-- Add a newly minted child `VirtCapSlot` after `openChanPeer` succeeds. -/
def virtAddChildCap (st : VirtNetState)
    (subReqCid subRespCid allowMask portMin portMax maxSockets : UInt64) : VirtNetState :=
  let child : VirtCapSlot :=
    { id := st.nextCapId
      isRoot := false
      reqCid := subReqCid
      respCid := subRespCid
      allowMask := allowMask
      portMin := portMin
      portMax := portMax
      maxSockets := maxSockets
      activeSockets := 0 }
  { st with
    caps := listSnoc st.caps child
    nextCapId := st.nextCapId + 1 }

private def ip4BindOverlap (a b : UInt64) : Bool :=
  u64Eq a b || u64Eq a 0 || u64Eq b 0

private def ip4DestMatch (boundIp4 dstIp4 : UInt64) : Bool :=
  u64Eq boundIp4 dstIp4 || u64Eq boundIp4 0

private def ip6Eq (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) : Bool :=
  u64Eq a0 b0 && u64Eq a1 b1 && u64Eq a2 b2 && u64Eq a3 b3

private def ip6IsAny (a0 a1 a2 a3 : UInt64) : Bool :=
  u64Eq a0 0 && u64Eq a1 0 && u64Eq a2 0 && u64Eq a3 0

private def ip6BindOverlap (a0 a1 a2 a3 b0 b1 b2 b3 : UInt64) : Bool :=
  ip6Eq a0 a1 a2 a3 b0 b1 b2 b3 || ip6IsAny a0 a1 a2 a3 || ip6IsAny b0 b1 b2 b3

private def ip6DestMatch (b0 b1 b2 b3 d0 d1 d2 d3 : UInt64) : Bool :=
  ip6Eq b0 b1 b2 b3 d0 d1 d2 d3 || ip6IsAny b0 b1 b2 b3

private def tcp4PortInUse (socks : List VirtSock) (ip4 port : UInt64) : Bool :=
  match socks with
  | [] => false
  | s :: rest =>
    match s.kind with
    | .tcpListen4 sip sport _ _ =>
      if u64Eq sport port && ip4BindOverlap sip ip4 then true else tcp4PortInUse rest ip4 port
    | _ => tcp4PortInUse rest ip4 port

private def tcp6PortInUse (socks : List VirtSock) (a b c d port : UInt64) : Bool :=
  match socks with
  | [] => false
  | s :: rest =>
    match s.kind with
    | .tcpListen6 sa sb sc sd sport _ _ =>
      if u64Eq sport port && ip6BindOverlap sa sb sc sd a b c d then true
      else tcp6PortInUse rest a b c d port
    | _ => tcp6PortInUse rest a b c d port

private def udp4PortInUse (socks : List VirtSock) (ip4 port : UInt64) : Bool :=
  match socks with
  | [] => false
  | s :: rest =>
    match s.kind with
    | .udp4 sip sport _ =>
      if u64Eq sport port && ip4BindOverlap sip ip4 then true else udp4PortInUse rest ip4 port
    | _ => udp4PortInUse rest ip4 port

private def udp6PortInUse (socks : List VirtSock) (a b c d port : UInt64) : Bool :=
  match socks with
  | [] => false
  | s :: rest =>
    match s.kind with
    | .udp6 sa sb sc sd sport _ =>
      if u64Eq sport port && ip6BindOverlap sa sb sc sd a b c d then true
      else udp6PortInUse rest a b c d port
    | _ => udp6PortInUse rest a b c d port

private def advanceEphem (p : UInt64) : UInt64 :=
  if u64Le64 ephemPortEnd p || u64Lt64 p ephemPortStart then ephemPortStart else p + 1

private def findFreePortGo (isUsed : UInt64 → Bool) (lo hi cand : UInt64) :
    List VirtSock → UInt64
  | [] => if isUsed cand then 0 else cand
  | _ :: rest =>
    if !isUsed cand then cand
    else
      let nextCand := if u64Le64 hi cand then lo else cand + 1
      findFreePortGo isUsed lo hi nextCand rest

private def allocBindPort (st : VirtNetState) (cap : VirtCapSlot) (isUsed : UInt64 → Bool) :
    UInt64 × UInt64 :=
  let lo := if u64Eq cap.portMin 0 then 1 else cap.portMin
  let hi := if u64Lt64 65535 cap.portMax then 65535 else cap.portMax
  if u64Lt64 hi lo then
    (0, st.nextEphemPort)
  else
    let startCand :=
      if u64Le64 lo st.nextEphemPort && u64Le64 st.nextEphemPort hi then
        st.nextEphemPort
      else if u64Le64 lo ephemPortStart && u64Le64 ephemPortStart hi then
        ephemPortStart
      else
        lo
    let chosen := findFreePortGo isUsed lo hi startCand st.socks
    if u64Eq chosen 0 then
      (0, st.nextEphemPort)
    else
      let nextEph :=
        if u64Le64 ephemPortStart chosen && u64Le64 chosen ephemPortEnd then
          advanceEphem chosen
        else
          st.nextEphemPort
      (chosen, nextEph)

private def findSockById (socks : List VirtSock) (sockId : UInt64) : Option VirtSock :=
  match socks with
  | [] => none
  | s :: rest => if u64Eq s.sockId sockId then some s else findSockById rest sockId

private def updateSockById (sockId : UInt64) (f : VirtSock → VirtSock) :
    List VirtSock → List VirtSock
  | [] => []
  | s :: rest =>
    let s' := if u64Eq s.sockId sockId then f s else s
    s' :: updateSockById sockId f rest

private def removeSockById (sockId : UInt64) : List VirtSock → List VirtSock
  | [] => []
  | s :: rest =>
    if u64Eq s.sockId sockId then removeSockById sockId rest else s :: removeSockById sockId rest

private inductive TcpDeliverRes (α : Type) where
  | delivered (res : α)
  | full
  | notFound

private def appendPendingBytes (targetSid wlen : UInt64) (payload : ByteArray) (hasData : Bool) :
    List VirtPendingConn → TcpDeliverRes (List VirtPendingConn)
  | [] => TcpDeliverRes.notFound
  | pc :: rest =>
    if u64Eq pc.serverSockId targetSid then
      if hasData && u64Lt64 maxTcpRxBytes (rxQueueBytes pc.rxQueue + wlen) then
        TcpDeliverRes.full
      else
        let q' := if hasData then listSnoc pc.rxQueue payload else pc.rxQueue
        TcpDeliverRes.delivered ({ pc with rxQueue := q' } :: rest)
    else
      match appendPendingBytes targetSid wlen payload hasData rest with
      | TcpDeliverRes.delivered rest' => TcpDeliverRes.delivered (pc :: rest')
      | TcpDeliverRes.full => TcpDeliverRes.full
      | TcpDeliverRes.notFound => TcpDeliverRes.notFound

private def deliverToActiveTcp (targetSid wlen : UInt64) (payload : ByteArray) (hasData : Bool) :
    List VirtSock → TcpDeliverRes (List VirtSock)
  | [] => TcpDeliverRes.notFound
  | s :: rest =>
    if u64Eq s.sockId targetSid then
      match s.kind with
      | .tcpConn peerSid isV6 rxQ peerClosed =>
        if hasData && u64Lt64 maxTcpRxBytes (rxQueueBytes rxQ + wlen) then
          TcpDeliverRes.full
        else
          let rxQ' := if hasData then listSnoc rxQ payload else rxQ
          TcpDeliverRes.delivered ({ s with kind := .tcpConn peerSid isV6 rxQ' peerClosed } :: rest)
      | _ => TcpDeliverRes.notFound
    else
      match deliverToActiveTcp targetSid wlen payload hasData rest with
      | TcpDeliverRes.delivered rest' => TcpDeliverRes.delivered (s :: rest')
      | TcpDeliverRes.full => TcpDeliverRes.full
      | TcpDeliverRes.notFound => TcpDeliverRes.notFound

private def deliverToPendingTcp (targetSid wlen : UInt64) (payload : ByteArray) (hasData : Bool) :
    List VirtSock → TcpDeliverRes (List VirtSock)
  | [] => TcpDeliverRes.notFound
  | s :: rest =>
    match s.kind with
    | .tcpListen4 ip4 port bl q =>
      match appendPendingBytes targetSid wlen payload hasData q with
      | TcpDeliverRes.delivered q' =>
        TcpDeliverRes.delivered ({ s with kind := .tcpListen4 ip4 port bl q' } :: rest)
      | TcpDeliverRes.full => TcpDeliverRes.full
      | TcpDeliverRes.notFound =>
        match deliverToPendingTcp targetSid wlen payload hasData rest with
        | TcpDeliverRes.delivered rest' => TcpDeliverRes.delivered (s :: rest')
        | TcpDeliverRes.full => TcpDeliverRes.full
        | TcpDeliverRes.notFound => TcpDeliverRes.notFound
    | .tcpListen6 a b c d port bl q =>
      match appendPendingBytes targetSid wlen payload hasData q with
      | TcpDeliverRes.delivered q' =>
        TcpDeliverRes.delivered ({ s with kind := .tcpListen6 a b c d port bl q' } :: rest)
      | TcpDeliverRes.full => TcpDeliverRes.full
      | TcpDeliverRes.notFound =>
        match deliverToPendingTcp targetSid wlen payload hasData rest with
        | TcpDeliverRes.delivered rest' => TcpDeliverRes.delivered (s :: rest')
        | TcpDeliverRes.full => TcpDeliverRes.full
        | TcpDeliverRes.notFound => TcpDeliverRes.notFound
    | _ =>
      match deliverToPendingTcp targetSid wlen payload hasData rest with
      | TcpDeliverRes.delivered rest' => TcpDeliverRes.delivered (s :: rest')
      | TcpDeliverRes.full => TcpDeliverRes.full
      | TcpDeliverRes.notFound => TcpDeliverRes.notFound

private def deliverTcpBytes (socks : List VirtSock) (targetSid wlen : UInt64)
    (payload : ByteArray) (hasData : Bool) : TcpDeliverRes (List VirtSock) :=
  match deliverToActiveTcp targetSid wlen payload hasData socks with
  | TcpDeliverRes.delivered socks1 => TcpDeliverRes.delivered socks1
  | TcpDeliverRes.full => TcpDeliverRes.full
  | TcpDeliverRes.notFound => deliverToPendingTcp targetSid wlen payload hasData socks

private def markPendingClosedByServer (targetSid : UInt64) :
    List VirtPendingConn → List VirtPendingConn
  | [] => []
  | pc :: rest =>
    let pc' := if u64Eq pc.serverSockId targetSid then { pc with peerClosed := true } else pc
    pc' :: markPendingClosedByServer targetSid rest

private def markPeerClosed (targetSid : UInt64) : List VirtSock → List VirtSock
  | [] => []
  | s :: rest =>
    let s' :=
      match s.kind with
      | .tcpConn peerSid isV6 rxQ _peerClosed =>
        if u64Eq s.sockId targetSid then
          { s with kind := .tcpConn peerSid isV6 rxQ true }
        else s
      | .tcpListen4 ip4 port bl q =>
        { s with kind := .tcpListen4 ip4 port bl (markPendingClosedByServer targetSid q) }
      | .tcpListen6 a b c d port bl q =>
        { s with kind := .tcpListen6 a b c d port bl (markPendingClosedByServer targetSid q) }
      | _ => s
    s' :: markPeerClosed targetSid rest

private def markPendingClientsClosed (socks : List VirtSock) :
    List VirtPendingConn → List VirtSock
  | [] => socks
  | pc :: rest =>
    markPendingClientsClosed (markPeerClosed pc.clientSockId socks) rest

/-- Close a single socket `sockId`, notifying any paired TCP peer or pending clients and
decrementing its owner's `activeSockets`. -/
def virtCloseSock (st : VirtNetState) (sockId : UInt64) : VirtNetState :=
  match findSockById st.socks sockId with
  | none => st
  | some s =>
    let socks1 := removeSockById sockId st.socks
    let socks2 :=
      match s.kind with
      | .tcpConn peerSid _ _ _ => markPeerClosed peerSid socks1
      | .tcpListen4 _ _ _ q => markPendingClientsClosed socks1 q
      | .tcpListen6 _ _ _ _ _ _ q => markPendingClientsClosed socks1 q
      | .udp4 _ _ _ => socks1
      | .udp6 _ _ _ _ _ _ => socks1
    { st with
      caps := decCapSockets s.ownerCapId st.caps
      socks := socks2 }

private def ownerHasSock (origSocks : List VirtSock) (ownerId sid : UInt64) : Bool :=
  match origSocks with
  | [] => false
  | s :: rest =>
    if u64Eq s.ownerCapId ownerId && u64Eq s.sockId sid then true
    else ownerHasSock rest ownerId sid

private def pendingHasClient (clientSid : UInt64) : List VirtPendingConn → Bool
  | [] => false
  | pc :: rest =>
    if u64Eq pc.clientSockId clientSid then true else pendingHasClient clientSid rest

private def ownerHasPendingClient (origSocks : List VirtSock) (ownerId clientSid : UInt64) : Bool :=
  match origSocks with
  | [] => false
  | s :: rest =>
    if u64Eq s.ownerCapId ownerId then
      match s.kind with
      | .tcpListen4 _ _ _ q =>
        if pendingHasClient clientSid q then true else ownerHasPendingClient rest ownerId clientSid
      | .tcpListen6 _ _ _ _ _ _ q =>
        if pendingHasClient clientSid q then true else ownerHasPendingClient rest ownerId clientSid
      | _ => ownerHasPendingClient rest ownerId clientSid
    else
      ownerHasPendingClient rest ownerId clientSid

private def markPendingFromOwnerClosed (origSocks : List VirtSock) (ownerId : UInt64) :
    List VirtPendingConn → List VirtPendingConn
  | [] => []
  | pc :: rest =>
    let pc' :=
      if ownerHasSock origSocks ownerId pc.clientSockId then
        { pc with peerClosed := true }
      else pc
    pc' :: markPendingFromOwnerClosed origSocks ownerId rest

private def cleanOwnerSocks (origSocks : List VirtSock) (ownerId : UInt64) :
    List VirtSock → List VirtSock
  | [] => []
  | s :: rest =>
    if u64Eq s.ownerCapId ownerId then
      cleanOwnerSocks origSocks ownerId rest
    else
      let s' :=
        match s.kind with
        | .tcpConn peerSid isV6 rxQ peerClosed =>
          let closed' :=
            peerClosed ||
            ownerHasSock origSocks ownerId peerSid ||
            ownerHasPendingClient origSocks ownerId s.sockId
          { s with kind := .tcpConn peerSid isV6 rxQ closed' }
        | .tcpListen4 ip4 port bl q =>
          { s with kind := .tcpListen4 ip4 port bl (markPendingFromOwnerClosed origSocks ownerId q) }
        | .tcpListen6 a b c d port bl q =>
          { s with kind := .tcpListen6 a b c d port bl (markPendingFromOwnerClosed origSocks ownerId q) }
        | _ => s
      s' :: cleanOwnerSocks origSocks ownerId rest

/-- Reclaim every socket owned by `ownerId`, mark surviving TCP peers `peerClosed := true`,
and reset `ownerId`'s `activeSockets` count to `0`. -/
def virtCloseOwnerSockets (st : VirtNetState) (ownerId : UInt64) : VirtNetState :=
  { st with
    caps := zeroCapSockets ownerId st.caps
    socks := cleanOwnerSocks st.socks ownerId st.socks }

/-- Close all sockets owned by a dead client slot (`ECONNRESET = 104`) and remove the slot from `caps`. -/
def virtRemoveCapSlot (st : VirtNetState) (ownerId : UInt64) : VirtNetState :=
  let st1 := virtCloseOwnerSockets st ownerId
  { st1 with caps := removeCapEntry ownerId st1.caps }

/-- Close every active socket across the entire virtual switch (used on root shutdown). -/
def virtCloseAllSockets (st : VirtNetState) : VirtNetState :=
  { st with
    caps := zeroAllCapSockets st.caps
    socks := [] }

private def findTcp4Listener (socks : List VirtSock) (ip4 port : UInt64) :
    Option (UInt64 × UInt64 × List VirtPendingConn) :=
  match socks with
  | [] => none
  | s :: rest =>
    match s.kind with
    | .tcpListen4 sip sport bl q =>
      if u64Eq sport port && ip4DestMatch sip ip4 then some (s.sockId, bl, q)
      else findTcp4Listener rest ip4 port
    | _ => findTcp4Listener rest ip4 port

private def findTcp6Listener (socks : List VirtSock) (a b c d port : UInt64) :
    Option (UInt64 × UInt64 × List VirtPendingConn) :=
  match socks with
  | [] => none
  | s :: rest =>
    match s.kind with
    | .tcpListen6 sa sb sc sd sport bl q =>
      if u64Eq sport port && ip6DestMatch sa sb sc sd a b c d then some (s.sockId, bl, q)
      else findTcp6Listener rest a b c d port
    | _ => findTcp6Listener rest a b c d port

private def enqueuePending (listenSid : UInt64) (pc : VirtPendingConn) :
    List VirtSock → List VirtSock
  | [] => []
  | s :: rest =>
    if u64Eq s.sockId listenSid then
      match s.kind with
      | .tcpListen4 ip4 port bl q =>
        { s with kind := .tcpListen4 ip4 port bl (listSnoc q pc) } :: rest
      | .tcpListen6 a b c d port bl q =>
        { s with kind := .tcpListen6 a b c d port bl (listSnoc q pc) } :: rest
      | _ => s :: rest
    else
      s :: enqueuePending listenSid pc rest

private def deliverUdp4 (dstIp4 dstPort : UInt64) (dg : VirtDgram) :
    List VirtSock → List VirtSock
  | [] => []
  | s :: rest =>
    match s.kind with
    | .udp4 sip sport q =>
      if u64Eq sport dstPort && ip4DestMatch sip dstIp4 then
        if u64Lt64 (listLenU64 q) maxUdpQueue then
          { s with kind := .udp4 sip sport (listSnoc q dg) } :: rest
        else
          s :: rest
      else
        s :: deliverUdp4 dstIp4 dstPort dg rest
    | _ => s :: deliverUdp4 dstIp4 dstPort dg rest

private def deliverUdp6 (a b c d dstPort : UInt64) (dg : VirtDgram) :
    List VirtSock → List VirtSock
  | [] => []
  | s :: rest =>
    match s.kind with
    | .udp6 sa sb sc sd sport q =>
      if u64Eq sport dstPort && ip6DestMatch sa sb sc sd a b c d then
        if u64Lt64 (listLenU64 q) maxUdpQueue then
          { s with kind := .udp6 sa sb sc sd sport (listSnoc q dg) } :: rest
        else
          s :: rest
      else
        s :: deliverUdp6 a b c d dstPort dg rest
    | _ => s :: deliverUdp6 a b c d dstPort dg rest

/-! ## 6. Pure Request Transition Function (`virtStepReq`) -/

/-- Outcome of dispatching a single `NetReq` on behalf of capability slot `capId`. -/
inductive VirtReqOutcome where
  | reply    (st' : VirtNetState) (resp : NetResp)
  | mintCap  (st' : VirtNetState) (reqMask portMin portMax maxSocks : UInt64)
  | quitRoot (st' : VirtNetState) (code : UInt64)

private def hasCapBits (mask need : UInt64) : Bool :=
  u64Eq (mask &&& need) need

private def clampBacklog (bl : UInt64) : UInt64 :=
  if u64Eq bl 0 then 1
  else if u64Lt64 maxAcceptQueue bl then maxAcceptQueue
  else bl

private def lookupOwnedSock (socks : List VirtSock) (capId sockId : UInt64) :
    Option VirtSock × UInt64 :=
  match findSockById socks sockId with
  | none => (none, errBadf)
  | some s =>
    if u64Eq s.ownerCapId capId then (some s, 0) else (none, errPerm)

/-- Pure state-machine transition handling all 17 `NetReq` constructors (`tags 0..16`).
Every validation check fails closed with the exact POSIX errno matching `virt_net_sip.c`
and `linux_net_sip.c`. -/
def virtStepReq (st0 : VirtNetState) (capId : UInt64) (req : NetReq) : VirtReqOutcome :=
  let st := { st0 with totalOps := st0.totalOps + 1 }
  match findCapById st.caps capId with
  | none => VirtReqOutcome.reply st (NetResp.err errPerm)
  | some cap =>
    match req with
    | NetReq.getInfo _ =>
      let active := if cap.isRoot then listLenU64 st.socks else cap.activeSockets
      VirtReqOutcome.reply st
        (NetResp.okInfo backendKindVirt cap.allowMask cap.portMin cap.portMax cap.maxSockets active)

    | NetReq.tcpListen ip4 port backlog =>
      if !hasCapBits cap.allowMask capTcpListen then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else if !u64Eq (ip4 >>> (32 : UInt64)) 0 then
        VirtReqOutcome.reply st (NetResp.err errInval)
      else if !virtCapAllowsAddr4 cap ip4 || !virtCapAllowsPort cap port true then
        VirtReqOutcome.reply st (NetResp.err errAcces)
      else if !u64Lt64 cap.activeSockets cap.maxSockets ||
              !u64Lt64 (listLenU64 st.socks) maxTotalSockets then
        VirtReqOutcome.reply st (NetResp.err errMfile)
      else
        let (bport, nextEph) :=
          if u64Eq port 0 then
            allocBindPort st cap (fun p => tcp4PortInUse st.socks ip4 p)
          else if tcp4PortInUse st.socks ip4 port then
            (0, st.nextEphemPort)
          else
            (port, st.nextEphemPort)
        if u64Eq bport 0 then
          VirtReqOutcome.reply st (NetResp.err errAddrInUse)
        else
          let sid := st.nextSockId
          let bl := clampBacklog backlog
          let sock : VirtSock :=
            { sockId := sid, ownerCapId := cap.id, kind := .tcpListen4 ip4 bport bl [] }
          let st' :=
            { st with
              caps := incCapSockets cap.id st.caps
              socks := listSnoc st.socks sock
              nextSockId := sid + 1
              nextEphemPort := nextEph }
          VirtReqOutcome.reply st' (NetResp.okSocket sid ip4 bport)

    | NetReq.tcpAccept listenId =>
      let (ms, lerr) := lookupOwnedSock st.socks cap.id listenId
      match ms with
      | none => VirtReqOutcome.reply st (NetResp.err lerr)
      | some ls =>
        if !hasCapBits cap.allowMask capTcpListen then
          VirtReqOutcome.reply st (NetResp.err errPerm)
        else if !u64Lt64 cap.activeSockets cap.maxSockets ||
                !u64Lt64 (listLenU64 st.socks) maxTotalSockets then
          VirtReqOutcome.reply st (NetResp.err errMfile)
        else
          match ls.kind with
          | .tcpListen4 ip4 port bl q =>
            match q with
            | [] => VirtReqOutcome.reply st (NetResp.err errAgain)
            | pc :: restQ =>
              let socks1 := updateSockById listenId
                (fun s => { s with kind := .tcpListen4 ip4 port bl restQ }) st.socks
              let connSock : VirtSock :=
                { sockId := pc.serverSockId
                  ownerCapId := cap.id
                  kind := .tcpConn pc.clientSockId pc.isV6 pc.rxQueue pc.peerClosed }
              let st' :=
                { st with
                  caps := incCapSockets cap.id st.caps
                  socks := listSnoc socks1 connSock }
              VirtReqOutcome.reply st' (NetResp.okAccept pc.serverSockId pc.peerIp4 pc.peerPort)
          | .tcpListen6 a b c d port bl q =>
            match q with
            | [] => VirtReqOutcome.reply st (NetResp.err errAgain)
            | pc :: restQ =>
              let socks1 := updateSockById listenId
                (fun s => { s with kind := .tcpListen6 a b c d port bl restQ }) st.socks
              let connSock : VirtSock :=
                { sockId := pc.serverSockId
                  ownerCapId := cap.id
                  kind := .tcpConn pc.clientSockId pc.isV6 pc.rxQueue pc.peerClosed }
              let st' :=
                { st with
                  caps := incCapSockets cap.id st.caps
                  socks := listSnoc socks1 connSock }
              VirtReqOutcome.reply st' (NetResp.okAccept pc.serverSockId pc.peerIp4 pc.peerPort)
          | _ => VirtReqOutcome.reply st (NetResp.err errInval)

    | NetReq.tcpConnect ip4 port =>
      if !hasCapBits cap.allowMask capTcpConnect then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else if !u64Eq (ip4 >>> (32 : UInt64)) 0 then
        VirtReqOutcome.reply st (NetResp.err errInval)
      else if !virtCapAllowsAddr4 cap ip4 || !virtCapAllowsPort cap port false then
        VirtReqOutcome.reply st (NetResp.err errAcces)
      else if !u64Lt64 cap.activeSockets cap.maxSockets ||
              !u64Lt64 (listLenU64 st.socks) maxTotalSockets then
        VirtReqOutcome.reply st (NetResp.err errMfile)
      else
        match findTcp4Listener st.socks ip4 port with
        | none => VirtReqOutcome.reply st (NetResp.err errConnRefused)
        | some (listenSid, bl, q) =>
          if !u64Lt64 (listLenU64 q) bl then
            VirtReqOutcome.reply st (NetResp.err errAgain)
          else
            let clientSid := st.nextSockId
            let serverSid := clientSid + 1
            let cport := st.nextEphemPort
            let nextEph := advanceEphem cport
            let pc : VirtPendingConn :=
              { serverSockId := serverSid
                clientSockId := clientSid
                isV6 := false
                peerIp4 := ipv4Loopback
                peerPort := cport
                rxQueue := []
                peerClosed := false }
            let socks1 := enqueuePending listenSid pc st.socks
            let clientSock : VirtSock :=
              { sockId := clientSid
                ownerCapId := cap.id
                kind := .tcpConn serverSid false [] false }
            let st' :=
              { st with
                caps := incCapSockets cap.id st.caps
                socks := listSnoc socks1 clientSock
                nextSockId := serverSid + 1
                nextEphemPort := nextEph }
            VirtReqOutcome.reply st' (NetResp.okSocket clientSid ipv4Loopback cport)

    | NetReq.send sockId _flags data =>
      let (ms, serr) := lookupOwnedSock st.socks cap.id sockId
      match ms with
      | none => VirtReqOutcome.reply st (NetResp.err serr)
      | some s =>
        match s.kind with
        | .tcpConn peerSid _ _ peerClosed =>
          if peerClosed then
            VirtReqOutcome.reply st (NetResp.err errPipe)
          else
            let (payload, wlen) := cloneCappedBytes data maxNetChunkBytes
            let hasData := !u64Eq wlen 0
            match deliverTcpBytes st.socks peerSid wlen payload hasData with
            | TcpDeliverRes.delivered socks' =>
              VirtReqOutcome.reply { st with socks := socks' } (NetResp.okSent wlen)
            | TcpDeliverRes.full =>
              VirtReqOutcome.reply st (NetResp.err errAgain)
            | TcpDeliverRes.notFound =>
              VirtReqOutcome.reply st (NetResp.err errPipe)
        | _ => VirtReqOutcome.reply st (NetResp.err errInval)

    | NetReq.recv sockId maxLen _flags =>
      let (ms, serr) := lookupOwnedSock st.socks cap.id sockId
      match ms with
      | none => VirtReqOutcome.reply st (NetResp.err serr)
      | some s =>
        match s.kind with
        | .tcpConn peerSid isV6 rxQ peerClosed =>
          let want := u64Min maxLen maxNetChunkBytes
          if u64Eq want 0 then
            VirtReqOutcome.reply st (NetResp.okBytes 0 ByteArray.empty)
          else
            match rxQ with
            | [] =>
              if peerClosed then
                VirtReqOutcome.reply st (NetResp.okBytes 1 ByteArray.empty)
              else
                VirtReqOutcome.reply st (NetResp.err errAgain)
            | _ :: _ =>
              let (chunk, rxQ') := drainRxQueue want rxQ
              let socks' := updateSockById sockId
                (fun sk => { sk with kind := .tcpConn peerSid isV6 rxQ' peerClosed }) st.socks
              VirtReqOutcome.reply { st with socks := socks' } (NetResp.okBytes 0 chunk)
        | _ => VirtReqOutcome.reply st (NetResp.err errInval)

    | NetReq.udpBind ip4 port =>
      if !hasCapBits cap.allowMask capUdp then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else if !u64Eq (ip4 >>> (32 : UInt64)) 0 then
        VirtReqOutcome.reply st (NetResp.err errInval)
      else if !virtCapAllowsAddr4 cap ip4 || !virtCapAllowsPort cap port true then
        VirtReqOutcome.reply st (NetResp.err errAcces)
      else if !u64Lt64 cap.activeSockets cap.maxSockets ||
              !u64Lt64 (listLenU64 st.socks) maxTotalSockets then
        VirtReqOutcome.reply st (NetResp.err errMfile)
      else
        let (bport, nextEph) :=
          if u64Eq port 0 then
            allocBindPort st cap (fun p => udp4PortInUse st.socks ip4 p)
          else if udp4PortInUse st.socks ip4 port then
            (0, st.nextEphemPort)
          else
            (port, st.nextEphemPort)
        if u64Eq bport 0 then
          VirtReqOutcome.reply st (NetResp.err errAddrInUse)
        else
          let sid := st.nextSockId
          let sock : VirtSock :=
            { sockId := sid, ownerCapId := cap.id, kind := .udp4 ip4 bport [] }
          let st' :=
            { st with
              caps := incCapSockets cap.id st.caps
              socks := listSnoc st.socks sock
              nextSockId := sid + 1
              nextEphemPort := nextEph }
          VirtReqOutcome.reply st' (NetResp.okSocket sid ip4 bport)

    | NetReq.udpSendTo sockId dstIp4 dstPort data =>
      if !hasCapBits cap.allowMask capUdp then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else
        let (ms, serr) := lookupOwnedSock st.socks cap.id sockId
        match ms with
        | none => VirtReqOutcome.reply st (NetResp.err serr)
        | some s =>
          match s.kind with
          | .udp4 srcIp4 srcPort _ =>
            if !u64Eq (dstIp4 >>> (32 : UInt64)) 0 then
              VirtReqOutcome.reply st (NetResp.err errInval)
            else if !virtCapAllowsAddr4 cap dstIp4 || !virtCapAllowsPort cap dstPort false then
              VirtReqOutcome.reply st (NetResp.err errAcces)
            else
              let wlen := byteArrayLenU64 data
              if u64Lt64 maxNetChunkBytes wlen then
                VirtReqOutcome.reply st (NetResp.err errMsgSize)
              else
                let (payload, _) := cloneCappedBytes data maxNetChunkBytes
                let dg : VirtDgram :=
                  { srcIp4 := srcIp4, src6a := 0, src6b := 0, src6c := 0, src6d := 0
                    srcPort := srcPort, data := payload }
                let socks' := deliverUdp4 dstIp4 dstPort dg st.socks
                VirtReqOutcome.reply { st with socks := socks' } (NetResp.okSent wlen)
          | _ => VirtReqOutcome.reply st (NetResp.err errInval)

    | NetReq.udpRecvFrom sockId maxLen =>
      if !hasCapBits cap.allowMask capUdp then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else
        let (ms, serr) := lookupOwnedSock st.socks cap.id sockId
        match ms with
        | none => VirtReqOutcome.reply st (NetResp.err serr)
        | some s =>
          match s.kind with
          | .udp4 boundIp4 boundPort q =>
            match q with
            | [] => VirtReqOutcome.reply st (NetResp.err errAgain)
            | dg :: restQ =>
              let want := u64Min maxLen maxNetChunkBytes
              let (outBa, _) := cloneCappedBytes dg.data want
              let socks' := updateSockById sockId
                (fun sk => { sk with kind := .udp4 boundIp4 boundPort restQ }) st.socks
              VirtReqOutcome.reply { st with socks := socks' }
                (NetResp.okDatagram dg.srcIp4 dg.srcPort outBa)
          | _ => VirtReqOutcome.reply st (NetResp.err errInval)

    | NetReq.close sockId =>
      let (ms, serr) := lookupOwnedSock st.socks cap.id sockId
      match ms with
      | none => VirtReqOutcome.reply st (NetResp.err serr)
      | some _ =>
        VirtReqOutcome.reply (virtCloseSock st sockId) (NetResp.okUnit 0)

    | NetReq.mintCap allowMask portMin portMax maxSocks =>
      if !virtMintNonAmplifying cap allowMask portMin portMax maxSocks then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else if !u64Lt64 (listLenU64 st.caps) maxCapSlots then
        VirtReqOutcome.reply st (NetResp.err errMfile)
      else
        VirtReqOutcome.mintCap st allowMask portMin portMax maxSocks

    | NetReq.quit code =>
      if !cap.isRoot then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else
        VirtReqOutcome.quitRoot (virtCloseAllSockets st) code

    | NetReq.tcp6Listen a b c d port backlog =>
      if !hasCapBits cap.allowMask (capIpv6 ||| capTcpListen) then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else if !virtValidIp6Lanes a b c d then
        VirtReqOutcome.reply st (NetResp.err errInval)
      else if !virtCapAllowsAddr6 cap a b c d || !virtCapAllowsPort cap port true then
        VirtReqOutcome.reply st (NetResp.err errAcces)
      else if !u64Lt64 cap.activeSockets cap.maxSockets ||
              !u64Lt64 (listLenU64 st.socks) maxTotalSockets then
        VirtReqOutcome.reply st (NetResp.err errMfile)
      else
        let (bport, nextEph) :=
          if u64Eq port 0 then
            allocBindPort st cap (fun p => tcp6PortInUse st.socks a b c d p)
          else if tcp6PortInUse st.socks a b c d port then
            (0, st.nextEphemPort)
          else
            (port, st.nextEphemPort)
        if u64Eq bport 0 then
          VirtReqOutcome.reply st (NetResp.err errAddrInUse)
        else
          let sid := st.nextSockId
          let bl := clampBacklog backlog
          let sock : VirtSock :=
            { sockId := sid, ownerCapId := cap.id, kind := .tcpListen6 a b c d bport bl [] }
          let st' :=
            { st with
              caps := incCapSockets cap.id st.caps
              socks := listSnoc st.socks sock
              nextSockId := sid + 1
              nextEphemPort := nextEph }
          VirtReqOutcome.reply st' (NetResp.okSocket6 sid a b c d bport)

    | NetReq.tcp6Connect a b c d port =>
      if !hasCapBits cap.allowMask (capIpv6 ||| capTcpConnect) then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else if !virtValidIp6Lanes a b c d then
        VirtReqOutcome.reply st (NetResp.err errInval)
      else if !virtCapAllowsAddr6 cap a b c d || !virtCapAllowsPort cap port false then
        VirtReqOutcome.reply st (NetResp.err errAcces)
      else if !u64Lt64 cap.activeSockets cap.maxSockets ||
              !u64Lt64 (listLenU64 st.socks) maxTotalSockets then
        VirtReqOutcome.reply st (NetResp.err errMfile)
      else
        match findTcp6Listener st.socks a b c d port with
        | none => VirtReqOutcome.reply st (NetResp.err errConnRefused)
        | some (listenSid, bl, q) =>
          if !u64Lt64 (listLenU64 q) bl then
            VirtReqOutcome.reply st (NetResp.err errAgain)
          else
            let clientSid := st.nextSockId
            let serverSid := clientSid + 1
            let cport := st.nextEphemPort
            let nextEph := advanceEphem cport
            let pc : VirtPendingConn :=
              { serverSockId := serverSid
                clientSockId := clientSid
                isV6 := true
                peerIp4 := 0
                peerPort := cport
                rxQueue := []
                peerClosed := false }
            let socks1 := enqueuePending listenSid pc st.socks
            let clientSock : VirtSock :=
              { sockId := clientSid
                ownerCapId := cap.id
                kind := .tcpConn serverSid true [] false }
            let st' :=
              { st with
                caps := incCapSockets cap.id st.caps
                socks := listSnoc socks1 clientSock
                nextSockId := serverSid + 1
                nextEphemPort := nextEph }
            VirtReqOutcome.reply st' (NetResp.okSocket6 clientSid 0 0 0 1 cport)

    | NetReq.udp6Bind a b c d port =>
      if !hasCapBits cap.allowMask (capIpv6 ||| capUdp) then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else if !virtValidIp6Lanes a b c d then
        VirtReqOutcome.reply st (NetResp.err errInval)
      else if !virtCapAllowsAddr6 cap a b c d || !virtCapAllowsPort cap port true then
        VirtReqOutcome.reply st (NetResp.err errAcces)
      else if !u64Lt64 cap.activeSockets cap.maxSockets ||
              !u64Lt64 (listLenU64 st.socks) maxTotalSockets then
        VirtReqOutcome.reply st (NetResp.err errMfile)
      else
        let (bport, nextEph) :=
          if u64Eq port 0 then
            allocBindPort st cap (fun p => udp6PortInUse st.socks a b c d p)
          else if udp6PortInUse st.socks a b c d port then
            (0, st.nextEphemPort)
          else
            (port, st.nextEphemPort)
        if u64Eq bport 0 then
          VirtReqOutcome.reply st (NetResp.err errAddrInUse)
        else
          let sid := st.nextSockId
          let sock : VirtSock :=
            { sockId := sid, ownerCapId := cap.id, kind := .udp6 a b c d bport [] }
          let st' :=
            { st with
              caps := incCapSockets cap.id st.caps
              socks := listSnoc st.socks sock
              nextSockId := sid + 1
              nextEphemPort := nextEph }
          VirtReqOutcome.reply st' (NetResp.okSocket6 sid a b c d bport)

    | NetReq.udp6SendTo sockId da db dc dd dstPort data =>
      if !hasCapBits cap.allowMask (capIpv6 ||| capUdp) then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else
        let (ms, serr) := lookupOwnedSock st.socks cap.id sockId
        match ms with
        | none => VirtReqOutcome.reply st (NetResp.err serr)
        | some s =>
          match s.kind with
          | .udp6 sa sb sc sd srcPort _ =>
            if !virtValidIp6Lanes da db dc dd then
              VirtReqOutcome.reply st (NetResp.err errInval)
            else if !virtCapAllowsAddr6 cap da db dc dd || !virtCapAllowsPort cap dstPort false then
              VirtReqOutcome.reply st (NetResp.err errAcces)
            else
              let wlen := byteArrayLenU64 data
              if u64Lt64 maxNetChunkBytes wlen then
                VirtReqOutcome.reply st (NetResp.err errMsgSize)
              else
                let (payload, _) := cloneCappedBytes data maxNetChunkBytes
                let dg : VirtDgram :=
                  { srcIp4 := 0, src6a := sa, src6b := sb, src6c := sc, src6d := sd
                    srcPort := srcPort, data := payload }
                let socks' := deliverUdp6 da db dc dd dstPort dg st.socks
                VirtReqOutcome.reply { st with socks := socks' } (NetResp.okSent wlen)
          | _ => VirtReqOutcome.reply st (NetResp.err errInval)

    | NetReq.udp6RecvFrom sockId maxLen =>
      if !hasCapBits cap.allowMask (capIpv6 ||| capUdp) then
        VirtReqOutcome.reply st (NetResp.err errPerm)
      else
        let (ms, serr) := lookupOwnedSock st.socks cap.id sockId
        match ms with
        | none => VirtReqOutcome.reply st (NetResp.err serr)
        | some s =>
          match s.kind with
          | .udp6 sa sb sc sd boundPort q =>
            match q with
            | [] => VirtReqOutcome.reply st (NetResp.err errAgain)
            | dg :: restQ =>
              let want := u64Min maxLen maxNetChunkBytes
              let (outBa, _) := cloneCappedBytes dg.data want
              let socks' := updateSockById sockId
                (fun sk => { sk with kind := .udp6 sa sb sc sd boundPort restQ }) st.socks
              VirtReqOutcome.reply { st with socks := socks' }
                (NetResp.okDatagram6 dg.src6a dg.src6b dg.src6c dg.src6d dg.srcPort outBa)
          | _ => VirtReqOutcome.reply st (NetResp.err errInval)

/-! ## 7. Pure-Ix Multi-Client Virtual Switch Actor Driver (`runPureVirtNetActor`) -/

/-- Persistent actor state for `runPureVirtNetActor`. Constructor 0 (`init`) is nullary
(`ctor0Word 0 = 1`), matching `ixos_actor_entry`'s startup state word. -/
inductive VirtNetActorState where
  | init
  | waitBootInfo
  | waitReq      (st : VirtNetState)
  | waitReply    (st : VirtNetState)
  | waitMintReq  (st : VirtNetState)
                 (parentReqCid parentRespCid reqMask portMin portMax maxSocks : UInt64)
  | waitMintResp (st : VirtNetState)
                 (parentRespCid subReqCid reqMask portMin portMax maxSocks : UInt64)
  | waitQuitSend (totalOps : UInt64)
  | waitQuitLog

private def waitNextReq (st : VirtNetState) : VirtNetStep VirtNetActorState :=
  match st.caps with
  | [] => VirtNetStep.log virtQuitLogTag st.totalOps 0 VirtNetActorState.waitQuitLog
  | _ :: _ =>
    VirtNetStep.recvAnyChan (reqCidsOf st.caps) netReqHash 2 (VirtNetActorState.waitReq st)

/-- 100% pure-Ix, zero-`IoCap`, zero-`NatLib` virtual network switch SIP actor driver.
Multiplexes arbitrary attenuated `NetCap` clients with zero busy-wait via `recvAnyChan`
(`tag 28`), mints child channel pairs via `openChanPeer` (`tag 29`), cleans up killed
clients on EOF (`FsAbi.recvAnyEofBit` = `0x100000000`, `closedCid = code &&& 0xFFFFFFFF`),
and logs `actor-log tag=770 v0=totalOps v1=0` on clean exit. -/
def runPureVirtNetActor (ast : VirtNetActorState) (ev : VirtNetEvent) :
    VirtNetStep VirtNetActorState :=
  match ast with
  | VirtNetActorState.init =>
    VirtNetStep.getBootInfo VirtNetActorState.waitBootInfo

  | VirtNetActorState.waitBootInfo =>
    match ev with
    | VirtNetEvent.okWord packed =>
      let rootReqCid  := (packed >>> (32 : UInt64)) &&& (0xFFFF : UInt64)
      let rootRespCid := (packed >>> (16 : UInt64)) &&& (0xFFFF : UInt64)
      waitNextReq (initVirtNetState rootReqCid rootRespCid)
    | _ => VirtNetStep.exit 1

  | VirtNetActorState.waitReq st =>
    match ev with
    | VirtNetEvent.okObj req readyCid =>
      match findCapByReqCid st.caps readyCid with
      | none => waitNextReq st
      | some slot =>
        let stRot := { st with caps := rotateCapToBack slot.id st.caps }
        match virtStepReq stRot slot.id req with
        | VirtReqOutcome.reply st' resp =>
          VirtNetStep.sendChan slot.respCid netRespHash resp (VirtNetActorState.waitReply st')
        | VirtReqOutcome.mintCap st' reqMask portMin portMax maxSocks =>
          -- `senderIsCaller = 0`: child client (peer) sends `NetReq` to the virtual switch.
          VirtNetStep.openChanPeer slot.reqCid 0 netReqHash 4
            (VirtNetActorState.waitMintReq st' slot.reqCid slot.respCid
              reqMask portMin portMax maxSocks)
        | VirtReqOutcome.quitRoot st' code =>
          VirtNetStep.sendChan slot.respCid netRespHash (NetResp.okUnit code)
            (VirtNetActorState.waitQuitSend st'.totalOps)
    | VirtNetEvent.err code =>
      if u64Le64 recvAnyEofBit code then
        let closedCid := code &&& (0xFFFFFFFF : UInt64)
        match findCapByReqCid st.caps closedCid with
        | none => waitNextReq st
        | some slot =>
          let st' := virtRemoveCapSlot st slot.id
          if slot.isRoot then
            let stDone := virtCloseAllSockets st'
            VirtNetStep.log virtQuitLogTag stDone.totalOps 0 VirtNetActorState.waitQuitLog
          else
            waitNextReq st'
      else
        let stDone := virtCloseAllSockets st
        VirtNetStep.log virtQuitLogTag stDone.totalOps 0 VirtNetActorState.waitQuitLog
    | _ =>
      waitNextReq st

  | VirtNetActorState.waitReply st =>
    waitNextReq st

  | VirtNetActorState.waitMintReq st parentReqCid parentRespCid
      reqMask portMin portMax maxSocks =>
    match ev with
    | VirtNetEvent.okWord subReqCid =>
      -- `senderIsCaller = 1`: virtual switch (caller) sends `NetResp` to the child client.
      VirtNetStep.openChanPeer parentReqCid 1 netRespHash 4
        (VirtNetActorState.waitMintResp st parentRespCid subReqCid
          reqMask portMin portMax maxSocks)
    | _ =>
      VirtNetStep.sendChan parentRespCid netRespHash (NetResp.err errNoMem)
        (VirtNetActorState.waitReply st)

  | VirtNetActorState.waitMintResp st parentRespCid subReqCid
      reqMask portMin portMax maxSocks =>
    match ev with
    | VirtNetEvent.okWord subRespCid =>
      let st' := virtAddChildCap st subReqCid subRespCid reqMask portMin portMax maxSocks
      VirtNetStep.sendChan parentRespCid netRespHash (NetResp.okSubCap subReqCid subRespCid)
        (VirtNetActorState.waitReply st')
    | _ =>
      VirtNetStep.sendChan parentRespCid netRespHash (NetResp.err errNoMem)
        (VirtNetActorState.waitReply st)

  | VirtNetActorState.waitQuitSend totalOps =>
    VirtNetStep.log virtQuitLogTag totalOps 0 VirtNetActorState.waitQuitLog

  | VirtNetActorState.waitQuitLog =>
    VirtNetStep.exit 0

/-! ## 8. Machine-Checked Soundness Proofs (Standard Axioms Only, Zero `sorry`) -/

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
  unfold u64Eq
  by_cases h : a = b
  · subst h
    simp
  · have hne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply h
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      have htb : (a ^^^ b).toNat.testBit i = false := by simp [hz]
      rw [UInt64.toNat_xor, Nat.testBit_xor] at htb
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    cases hx : (a ^^^ b).toNat with
    | zero => exact absurd hx hne
    | succ _ => simp [h]

private theorem u64Lt_eq_decide {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    u64Lt a b = decide (a.toNat < b.toNat) := by
  unfold u64Lt
  rw [u64Eq_eq_decide, u64Eq_eq_decide]
  have hshift : ∀ x : UInt64, (x >>> (63 : UInt64)).toNat = x.toNat / 2 ^ 63 := by
    intro x
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h63, Nat.shiftRight_eq_div_pow]
  by_cases heq : a = b
  · subst heq; simp
  · have hneNat : a.toNat ≠ b.toNat := fun h => heq (UInt64.toNat_inj.mp h)
    by_cases hlt : a.toNat < b.toNat
    · have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
      have hsub : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le b a hle
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat = 0 := by
        rw [hshift, hsub]; exact Nat.div_eq_of_lt (by omega)
      have hzero : (b - a) >>> (63 : UInt64) = 0 := UInt64.toNat_inj.mp hdiv
      simp [heq, hlt, hzero]
    · have hgt : b.toNat < a.toNat := by omega
      have hsub : (b - a).toNat = 2 ^ 64 - a.toNat + b.toNat := by
        rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat ≠ 0 := by
        rw [hshift, hsub]
        have hpos : 1 ≤ (2 ^ 64 - a.toNat + b.toNat) / 2 ^ 63 :=
          (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63)).mpr (by omega)
        omega
      have hnz : (b - a) >>> (63 : UInt64) ≠ 0 := fun hz => hdiv (by rw [hz]; rfl)
      simp [heq, hlt, hnz]

private theorem u64_shr32_toNat (x : UInt64) :
    (x >>> (32 : UInt64)).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [h32, Nat.shiftRight_eq_div_pow]

private theorem u64_shr16_toNat (x : UInt64) :
    (x >>> (16 : UInt64)).toNat = x.toNat / 2 ^ 16 := by
  rw [UInt64.toNat_shiftRight]
  have h16 : (16 : UInt64).toNat % 64 = 16 := by decide
  rw [h16, Nat.shiftRight_eq_div_pow]

private theorem u64_and32_toNat (x : UInt64) :
    (x &&& (0xFFFFFFFF : UInt64)).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  have hM : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
  rw [hM, Nat.and_two_pow_sub_one_eq_mod]

private theorem u64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) :
    (UInt64.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

private theorem u64Lt64_eq_decide (a b : UInt64) :
    u64Lt64 a b = decide (a.toNat < b.toNat) := by
  unfold u64Lt64
  dsimp only
  have ha64 : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb64 : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have hahi : (a >>> (32 : UInt64)).toNat < 2 ^ 63 := by rw [u64_shr32_toNat]; omega
  have hbhi : (b >>> (32 : UInt64)).toNat < 2 ^ 63 := by rw [u64_shr32_toNat]; omega
  have halo : (a &&& (0xFFFFFFFF : UInt64)).toNat < 2 ^ 63 := by
    rw [u64_and32_toNat]
    have hlt : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hblo : (b &&& (0xFFFFFFFF : UInt64)).toNat < 2 ^ 63 := by
    rw [u64_and32_toNat]
    have hlt : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  rw [u64Eq_eq_decide, u64Lt_eq_decide halo hblo, u64Lt_eq_decide hahi hbhi]
  have hdivA : a.toNat = (a.toNat / 2 ^ 32) * 2 ^ 32 + a.toNat % 2 ^ 32 := by omega
  have hdivB : b.toNat = (b.toNat / 2 ^ 32) * 2 ^ 32 + b.toNat % 2 ^ 32 := by omega
  by_cases hhi : a >>> (32 : UInt64) = b >>> (32 : UInt64)
  · have hhiNat : a.toNat / 2 ^ 32 = b.toNat / 2 ^ 32 := by
      have := congrArg UInt64.toNat hhi
      rwa [u64_shr32_toNat, u64_shr32_toNat] at this
    simp only [hhi, decide_true, ↓reduceIte, u64_and32_toNat]
    by_cases hlo : a.toNat % 2 ^ 32 < b.toNat % 2 ^ 32
    · simp [hlo, show a.toNat < b.toNat by omega]
    · simp [hlo, show ¬ a.toNat < b.toNat by omega]
  · have hhiNe : a.toNat / 2 ^ 32 ≠ b.toNat / 2 ^ 32 := by
      intro hEq
      apply hhi
      apply UInt64.toNat_inj.mp
      rw [u64_shr32_toNat, u64_shr32_toNat]
      exact hEq
    simp only [hhi, decide_false, Bool.false_eq_true, ↓reduceIte, u64_shr32_toNat]
    by_cases hlt : a.toNat / 2 ^ 32 < b.toNat / 2 ^ 32
    · have hmodA : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      simp [hlt, show a.toNat < b.toNat by omega]
    · have hmodB : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      simp [hlt, show ¬ a.toNat < b.toNat by omega]

private theorem u64Le64_eq_decide (a b : UInt64) :
    u64Le64 a b = decide (a.toNat ≤ b.toNat) := by
  unfold u64Le64
  rw [u64Lt64_eq_decide, u64Eq_eq_decide]
  by_cases hlt : a.toNat < b.toNat
  · have hne : a ≠ b := fun h => by subst h; omega
    simp [hlt, hne, Nat.le_of_lt hlt]
  · by_cases heq : a = b
    · subst heq; simp
    · have hneNat : a.toNat ≠ b.toNat := fun h => heq (UInt64.toNat_inj.mp h)
      have hnotle : ¬ a.toNat ≤ b.toNat := by omega
      simp [hlt, heq, hnotle]

private theorem revAcc_eq {α : Type} (acc xs : List α) :
    revAcc acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [revAcc]
  | cons x rest ih => simp [revAcc, ih, List.reverse_cons, List.append_assoc]

private theorem listRev_eq {α : Type} (xs : List α) :
    listRev xs = xs.reverse := by
  simp [listRev, revAcc_eq]

private theorem byteArrayLenU64_go_eq (acc : UInt64) (bs : List UInt8) :
    byteArrayLenU64.go acc bs = acc + UInt64.ofNat bs.length := by
  induction bs generalizing acc with
  | nil => simp [byteArrayLenU64.go]
  | cons _ rest ih =>
    simp only [byteArrayLenU64.go, ih, List.length_cons]
    have h1 : UInt64.ofNat (rest.length + 1) = (1 : UInt64) + UInt64.ofNat rest.length := by
      rw [Nat.add_comm]
      exact UInt64.ofNat_add 1 rest.length
    rw [h1, UInt64.add_assoc]

private theorem byteArray_toList_length (bs : ByteArray) :
    bs.data.toList.length = bs.size := by
  cases bs with
  | mk arr =>
    cases arr with
    | mk l => rfl

private theorem byteArrayLenU64_eq (bs : ByteArray) :
    byteArrayLenU64 bs = UInt64.ofNat bs.size := by
  unfold byteArrayLenU64
  rw [byteArrayLenU64_go_eq, UInt64.zero_add, byteArray_toList_length]

private theorem takeBytesRevCount_all (rem taken : UInt64) (acc bs : List UInt8)
    (hrem : bs.length ≤ rem.toNat) (hfit : rem.toNat < 2 ^ 64) :
    takeBytesRevCount rem taken acc bs =
      (bs.reverse ++ acc, [], taken + UInt64.ofNat bs.length) := by
  induction bs generalizing rem taken acc with
  | nil =>
    simp [takeBytesRevCount]
  | cons b rest ih =>
    simp only [List.length_cons] at hrem
    have hremNe : rem ≠ 0 := by
      intro h0; subst h0; simp at hrem
    have hremEq : u64Eq rem 0 = false := by
      rw [u64Eq_eq_decide]; exact decide_eq_false hremNe
    have hle1 : (1 : UInt64) ≤ rem := UInt64.le_iff_toNat_le.mpr (by show 1 ≤ rem.toNat; omega)
    have hsub : (rem - 1).toNat = rem.toNat - 1 := UInt64.toNat_sub_of_le rem 1 hle1
    unfold takeBytesRevCount
    rw [hremEq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih (rem - 1) (taken + 1) (b :: acc) (by omega) (by omega)]
    have h1 : UInt64.ofNat (rest.length + 1) = (1 : UInt64) + UInt64.ofNat rest.length := by
      rw [Nat.add_comm]
      exact UInt64.ofNat_add 1 rest.length
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      h1, UInt64.add_assoc]

private theorem cloneCappedBytes_eq_of_le (bs : ByteArray) (maxLen : UInt64)
    (hle : bs.size ≤ maxLen.toNat) :
    cloneCappedBytes bs maxLen = (bs, UInt64.ofNat bs.size) := by
  unfold cloneCappedBytes
  have hlen : bs.data.toList.length ≤ maxLen.toNat := by
    rw [byteArray_toList_length]; exact hle
  rw [takeBytesRevCount_all maxLen 0 [] bs.data.toList hlen maxLen.toBitVec.isLt]
  simp only [List.append_nil, listRev_eq, List.reverse_reverse, UInt64.zero_add,
    byteArray_toList_length]

private theorem drainRxQueue_single_eq (bs : ByteArray) (maxLen : UInt64)
    (hpos : 0 < maxLen.toNat) (hle : bs.size ≤ maxLen.toNat) :
    drainRxQueue maxLen [bs] = (bs, []) := by
  unfold drainRxQueue drainRxRev
  have hne : maxLen ≠ 0 := by intro h0; subst h0; simp at hpos
  have heq : u64Eq maxLen 0 = false := by rw [u64Eq_eq_decide]; exact decide_eq_false hne
  have hlen : bs.data.toList.length ≤ maxLen.toNat := by
    rw [byteArray_toList_length]; exact hle
  rw [heq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [takeBytesRevCount_all maxLen 0 [] bs.data.toList hlen maxLen.toBitVec.isLt]
  simp only [List.append_nil, drainRxRev, listRev_eq, List.reverse_reverse]

/-- **IPv4 External Address Confinement Theorem:** when `capExternal` (`8`) is clear,
`virtCapAllowsAddr4` rejects every non-loopback IPv4 address (including `8.8.8.8`). -/
theorem virtCapAllowsAddr4_blocks_external (cap : VirtCapSlot) (ip4 : UInt64)
    (hNoExt : (cap.allowMask &&& capExternal) = 0)
    (hNotLoop : ((ip4 >>> (24 : UInt64)) &&& (0xFF : UInt64)) ≠ 127) :
    virtCapAllowsAddr4 cap ip4 = false := by
  unfold virtCapAllowsAddr4 virtIsLoopbackIp4
  simp only [u64Eq_eq_decide, hNoExt, hNotLoop, decide_true, decide_false,
    Bool.not_true, Bool.false_eq_true, Bool.and_false, ↓reduceIte, ite_self]

/-- Concrete specialization: `8.8.8.8` is always rejected when `capExternal` is clear. -/
theorem virtCapAllowsAddr4_blocks_8_8_8_8 (cap : VirtCapSlot)
    (hNoExt : (cap.allowMask &&& capExternal) = 0) :
    virtCapAllowsAddr4 cap (mkIpv4 8 8 8 8) = false :=
  virtCapAllowsAddr4_blocks_external cap (mkIpv4 8 8 8 8) hNoExt (by decide)

/-- **IPv4-Mapped IPv6 Anti-Bypass Theorem:** when `capExternal` (`8`) is clear,
`virtCapAllowsAddr6` rejects every IPv4-mapped IPv6 address `::ffff:0:0/96`
(including `::ffff:8.8.8.8` and `::ffff:127.0.0.1`). -/
theorem virtCapAllowsAddr6_blocks_ipv4_mapped (cap : VirtCapSlot) (d : UInt64)
    (hNoExt : (cap.allowMask &&& capExternal) = 0) :
    virtCapAllowsAddr6 cap 0 0 (0xFFFF : UInt64) d = false := by
  unfold virtCapAllowsAddr6 virtValidIp6Lanes virtIsIpv4MappedIp6
  simp only [u64Eq_eq_decide, hNoExt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · simp

/-- Concrete specialization: `::ffff:8.8.8.8` is rejected when `capExternal` is clear. -/
theorem virtCapAllowsAddr6_blocks_ipv4_mapped_8_8_8_8 (cap : VirtCapSlot)
    (hNoExt : (cap.allowMask &&& capExternal) = 0) :
    virtCapAllowsAddr6 cap 0 0 (0xFFFF : UInt64) (mkIpv4 8 8 8 8) = false :=
  virtCapAllowsAddr6_blocks_ipv4_mapped cap (mkIpv4 8 8 8 8) hNoExt

/-- **IPv6 Loopback Admission Theorem:** `::1` (`0, 0, 0, 1`) is permitted for every
capability slot whose `capIpv6` (`16`) bit is set. -/
theorem virtCapAllowsAddr6_allows_loopback (cap : VirtCapSlot)
    (hV6 : (cap.allowMask &&& capIpv6) ≠ 0) :
    virtCapAllowsAddr6 cap 0 0 0 1 = true := by
  unfold virtCapAllowsAddr6 virtValidIp6Lanes virtIsIpv4MappedIp6 virtIsLoopbackIp6
  have h0s : (0 : UInt64) >>> (32 : UInt64) = 0 := by decide
  have h1s : (1 : UInt64) >>> (32 : UInt64) = 0 := by decide
  have h0ne : (0 : UInt64) ≠ (0xFFFF : UInt64) := by decide
  simp only [u64Eq_eq_decide, h0s, h1s, h0ne, hV6, decide_true, decide_false,
    Bool.not_true, Bool.false_eq_true, Bool.and_self, Bool.and_false, ↓reduceIte, ite_self]

/-- **Monotonic Non-Amplification Theorem:** `virtMintNonAmplifying` fails closed whenever
a mint request tries to widen `allowMask`, lower `portMin`, raise `portMax`, pass an
inverted or out-of-range port bound (`> 65535`), or raise `maxSockets`. -/
theorem virtMintNonAmplifying_rejects_escalation (parent : VirtCapSlot)
    (reqMask reqPortMin reqPortMax reqMaxSocks : UInt64)
    (hEsc :
      (reqMask &&& parent.allowMask) ≠ reqMask ∨
      reqPortMin.toNat < parent.portMin.toNat ∨
      parent.portMax.toNat < reqPortMax.toNat ∨
      reqPortMax.toNat < reqPortMin.toNat ∨
      65535 < reqPortMax.toNat ∨
      parent.maxSockets.toNat < reqMaxSocks.toNat) :
    virtMintNonAmplifying parent reqMask reqPortMin reqPortMax reqMaxSocks = false := by
  unfold virtMintNonAmplifying
  rw [u64Eq_eq_decide, u64Eq_eq_decide, u64Eq_eq_decide,
      u64Le64_eq_decide, u64Le64_eq_decide, u64Le64_eq_decide, u64Le64_eq_decide]
  rcases hEsc with hMask | hLo | hHi | hInv | hRange | hQuota
  · simp [hMask]
  · have h : ¬ parent.portMin.toNat ≤ reqPortMin.toNat := by omega
    simp [h]
  · have h : ¬ reqPortMax.toNat ≤ parent.portMax.toNat := by omega
    simp [h]
  · have h : ¬ reqPortMin.toNat ≤ reqPortMax.toNat := by omega
    simp [h]
  · have hnz : reqPortMax >>> (16 : UInt64) ≠ 0 := by
      intro hz
      have hnat := congrArg UInt64.toNat hz
      rw [u64_shr16_toNat] at hnat
      have hdiv : 1 ≤ reqPortMax.toNat / 2 ^ 16 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 16)).mpr (by omega)
      simp at hnat
      omega
    simp [hnz]
  · have h : ¬ reqMaxSocks.toNat ≤ parent.maxSockets.toNat := by omega
    simp [h]

/-- **Fail-Closed `mintCap` Dispatch Theorem:** any escalating `NetReq.mintCap` request
handled by `virtStepReq` immediately replies `NetResp.err errPerm` without minting a slot. -/
theorem virtStepReq_mintCap_rejects_escalation (st : VirtNetState) (capId : UInt64)
    (parent : VirtCapSlot) (reqMask reqPortMin reqPortMax reqMaxSocks : UInt64)
    (hFind : findCapById st.caps capId = some parent)
    (hEsc :
      (reqMask &&& parent.allowMask) ≠ reqMask ∨
      reqPortMin.toNat < parent.portMin.toNat ∨
      parent.portMax.toNat < reqPortMax.toNat ∨
      reqPortMax.toNat < reqPortMin.toNat ∨
      65535 < reqPortMax.toNat ∨
      parent.maxSockets.toNat < reqMaxSocks.toNat) :
    virtStepReq st capId (NetReq.mintCap reqMask reqPortMin reqPortMax reqMaxSocks) =
      VirtReqOutcome.reply { st with totalOps := st.totalOps + 1 } (NetResp.err errPerm) := by
  unfold virtStepReq
  simp [hFind, virtMintNonAmplifying_rejects_escalation parent _ _ _ _ hEsc]

/-- **Pure-Ix UDP Roundtrip Soundness Theorem:** binding two loopback UDP sockets (`A`, `B`),
sending any `payload` of at most `maxNetChunkBytes` (`4093`) bytes from `A` to `B`'s bound
port, and receiving on `B` yields the exact `payload`, source address `127.0.0.1`, and `A`'s
bound source port. -/
theorem virtUdp_roundtrip (rootReqCid rootRespCid : UInt64) (payload : ByteArray)
    (hLen : payload.size ≤ 4093) :
    ∃ st1 st2 st3 st4 sockA portA sockB portB,
      virtStepReq (initVirtNetState rootReqCid rootRespCid) 1
        (NetReq.udpBind ipv4Loopback 0) =
          VirtReqOutcome.reply st1 (NetResp.okSocket sockA ipv4Loopback portA) ∧
      virtStepReq st1 1 (NetReq.udpBind ipv4Loopback 0) =
          VirtReqOutcome.reply st2 (NetResp.okSocket sockB ipv4Loopback portB) ∧
      virtStepReq st2 1 (NetReq.udpSendTo sockA ipv4Loopback portB payload) =
          VirtReqOutcome.reply st3 (NetResp.okSent (UInt64.ofNat payload.size)) ∧
      virtStepReq st3 1 (NetReq.udpRecvFrom sockB maxNetChunkBytes) =
          VirtReqOutcome.reply st4 (NetResp.okDatagram ipv4Loopback portA payload) := by
  let sockA : VirtSock := { sockId := 1, ownerCapId := 1, kind := .udp4 ipv4Loopback 40000 [] }
  let sockB0 : VirtSock := { sockId := 2, ownerCapId := 1, kind := .udp4 ipv4Loopback 40001 [] }
  let dg : VirtDgram :=
    { srcIp4 := ipv4Loopback, src6a := 0, src6b := 0, src6c := 0, src6d := 0
      srcPort := 40000, data := payload }
  let sockB1 : VirtSock := { sockId := 2, ownerCapId := 1, kind := .udp4 ipv4Loopback 40001 [dg] }
  let cap1 : VirtCapSlot :=
    { id := 1, isRoot := true, reqCid := rootReqCid, respCid := rootRespCid
      allowMask := rootAllowMask, portMin := rootPortMin, portMax := rootPortMax
      maxSockets := rootMaxSockets, activeSockets := 1 }
  let cap2 : VirtCapSlot := { cap1 with activeSockets := 2 }
  let st1 : VirtNetState :=
    { caps := [cap1], socks := [sockA], nextCapId := 2, nextSockId := 2
      nextEphemPort := 40001, totalOps := 1 }
  let st2 : VirtNetState :=
    { caps := [cap2], socks := [sockA, sockB0], nextCapId := 2, nextSockId := 3
      nextEphemPort := 40002, totalOps := 2 }
  let st3 : VirtNetState := { st2 with socks := [sockA, sockB1], totalOps := 3 }
  let st4 : VirtNetState := { st2 with socks := [sockA, sockB0], totalOps := 4 }
  have hMaxNat : maxNetChunkBytes.toNat = 4093 := by decide
  have hClone : cloneCappedBytes payload maxNetChunkBytes = (payload, UInt64.ofNat payload.size) :=
    cloneCappedBytes_eq_of_le payload maxNetChunkBytes (by omega)
  have hWlen : byteArrayLenU64 payload = UInt64.ofNat payload.size := byteArrayLenU64_eq payload
  have hNotBig : u64Lt64 maxNetChunkBytes (UInt64.ofNat payload.size) = false := by
    rw [u64Lt64_eq_decide, hMaxNat, u64_toNat_ofNat_lt (by omega)]
    exact decide_eq_false (by omega)
  have hMinMax : u64Min maxNetChunkBytes maxNetChunkBytes = maxNetChunkBytes := by decide
  have hMaskUdp : hasCapBits rootAllowMask capUdp = true := by decide
  have hIp4Valid : (ipv4Loopback >>> (32 : UInt64)) = 0 := by decide
  have hIp4Loop : ((ipv4Loopback >>> (24 : UInt64)) &&& (0xFF : UInt64)) = 127 := by decide
  have hNoExt : (rootAllowMask &&& capExternal) = 0 := by decide
  have hPort40001s : ((40001 : UInt64) >>> (16 : UInt64)) = 0 := by decide
  refine ⟨st1, st2, st3, st4, 1, 40000, 2, 40001, ?_, ?_, ?_, ?_⟩
  · dsimp only [st1, cap1, sockA, initVirtNetState]
    unfold virtStepReq
    simp [findCapById, hMaskUdp, virtCapAllowsAddr4, virtIsLoopbackIp4, virtCapAllowsPort,
      hIp4Valid, hIp4Loop, hNoExt, allocBindPort, findFreePortGo, udp4PortInUse, advanceEphem,
      incCapSockets, listLenU64, listLenU64Go, listSnoc, listApp, appRev, revAcc,
      u64Eq_eq_decide, u64Lt64_eq_decide, u64Le64_eq_decide,
      rootPortMin, rootPortMax, rootMaxSockets, ephemPortStart, ephemPortEnd, maxTotalSockets]
  · dsimp only [st1, st2, cap2, cap1, sockA, sockB0]
    unfold virtStepReq
    simp [findCapById, hMaskUdp, virtCapAllowsAddr4, virtIsLoopbackIp4, virtCapAllowsPort,
      hIp4Valid, hIp4Loop, hNoExt, allocBindPort, findFreePortGo, udp4PortInUse, ip4BindOverlap,
      advanceEphem, incCapSockets, listLenU64, listLenU64Go, listSnoc, listApp, appRev, revAcc,
      u64Eq_eq_decide, u64Lt64_eq_decide, u64Le64_eq_decide,
      rootPortMin, rootPortMax, rootMaxSockets, ephemPortStart, ephemPortEnd, maxTotalSockets]
  · dsimp only [st2, st3, cap2, cap1, sockA, sockB0, sockB1, dg]
    unfold virtStepReq
    simp [findCapById, hMaskUdp, lookupOwnedSock, findSockById,
      virtCapAllowsAddr4, virtIsLoopbackIp4, virtCapAllowsPort,
      hIp4Valid, hIp4Loop, hNoExt, hPort40001s, hWlen, hNotBig, hClone,
      deliverUdp4, ip4DestMatch, listLenU64, listLenU64Go, listSnoc, listApp, appRev, revAcc,
      u64Eq_eq_decide, u64Lt64_eq_decide, u64Le64_eq_decide,
      rootPortMin, rootPortMax, maxUdpQueue]
  · dsimp only [st3, st4, st2, cap2, cap1, sockA, sockB0, sockB1, dg]
    unfold virtStepReq
    simp [findCapById, hMaskUdp, lookupOwnedSock, findSockById,
      hMinMax, hClone, updateSockById, u64Eq_eq_decide]

/-- **Pure-Ix TCP Handshake & Stream Roundtrip Soundness Theorem:** listening on loopback,
connecting, accepting, sending any non-empty `payload` (`0 < payload.size ≤ 4093`), and
receiving on the accepted socket delivers `eof = 0` with the exact `payload` bytes. -/
theorem virtTcp_connect_accept_send_recv (rootReqCid rootRespCid : UInt64) (payload : ByteArray)
    (hPos : 0 < payload.size) (hLen : payload.size ≤ 4093) :
    ∃ st1 st2 st3 st4 st5 listenId port clientId serverId cport,
      virtStepReq (initVirtNetState rootReqCid rootRespCid) 1
        (NetReq.tcpListen ipv4Loopback 0 8) =
          VirtReqOutcome.reply st1 (NetResp.okSocket listenId ipv4Loopback port) ∧
      virtStepReq st1 1 (NetReq.tcpConnect ipv4Loopback port) =
          VirtReqOutcome.reply st2 (NetResp.okSocket clientId ipv4Loopback cport) ∧
      virtStepReq st2 1 (NetReq.tcpAccept listenId) =
          VirtReqOutcome.reply st3 (NetResp.okAccept serverId ipv4Loopback cport) ∧
      virtStepReq st3 1 (NetReq.send clientId 0 payload) =
          VirtReqOutcome.reply st4 (NetResp.okSent (UInt64.ofNat payload.size)) ∧
      virtStepReq st4 1 (NetReq.recv serverId maxNetChunkBytes 0) =
          VirtReqOutcome.reply st5 (NetResp.okBytes 0 payload) := by
  let cap1 : VirtCapSlot :=
    { id := 1, isRoot := true, reqCid := rootReqCid, respCid := rootRespCid
      allowMask := rootAllowMask, portMin := rootPortMin, portMax := rootPortMax
      maxSockets := rootMaxSockets, activeSockets := 1 }
  let cap2 : VirtCapSlot := { cap1 with activeSockets := 2 }
  let cap3 : VirtCapSlot := { cap1 with activeSockets := 3 }
  let lsEmpty : VirtSock :=
    { sockId := 1, ownerCapId := 1, kind := .tcpListen4 ipv4Loopback 40000 8 [] }
  let pc : VirtPendingConn :=
    { serverSockId := 3, clientSockId := 2, isV6 := false
      peerIp4 := ipv4Loopback, peerPort := 40001, rxQueue := [], peerClosed := false }
  let lsWithPc : VirtSock :=
    { sockId := 1, ownerCapId := 1, kind := .tcpListen4 ipv4Loopback 40000 8 [pc] }
  let cSock : VirtSock :=
    { sockId := 2, ownerCapId := 1, kind := .tcpConn 3 false [] false }
  let sSock0 : VirtSock :=
    { sockId := 3, ownerCapId := 1, kind := .tcpConn 2 false [] false }
  let sSock1 : VirtSock :=
    { sockId := 3, ownerCapId := 1, kind := .tcpConn 2 false [payload] false }
  let st1 : VirtNetState :=
    { caps := [cap1], socks := [lsEmpty], nextCapId := 2, nextSockId := 2
      nextEphemPort := 40001, totalOps := 1 }
  let st2 : VirtNetState :=
    { caps := [cap2], socks := [lsWithPc, cSock], nextCapId := 2, nextSockId := 4
      nextEphemPort := 40002, totalOps := 2 }
  let st3 : VirtNetState :=
    { caps := [cap3], socks := [lsEmpty, cSock, sSock0], nextCapId := 2, nextSockId := 4
      nextEphemPort := 40002, totalOps := 3 }
  let st4 : VirtNetState :=
    { st3 with socks := [lsEmpty, cSock, sSock1], totalOps := 4 }
  let st5 : VirtNetState :=
    { st3 with socks := [lsEmpty, cSock, sSock0], totalOps := 5 }
  have hMaxNat : maxNetChunkBytes.toNat = 4093 := by decide
  have hClone : cloneCappedBytes payload maxNetChunkBytes = (payload, UInt64.ofNat payload.size) :=
    cloneCappedBytes_eq_of_le payload maxNetChunkBytes (by omega)
  have hNz : u64Eq (UInt64.ofNat payload.size) 0 = false := by
    rw [u64Eq_eq_decide]
    apply decide_eq_false
    intro hz
    have hnat := congrArg UInt64.toNat hz
    rw [u64_toNat_ofNat_lt (by omega)] at hnat
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0] at hnat
    omega
  have hMinMax : u64Min maxNetChunkBytes maxNetChunkBytes = maxNetChunkBytes := by decide
  have hMaxNe0 : maxNetChunkBytes ≠ 0 := by decide
  have hDrain : drainRxQueue maxNetChunkBytes [payload] = (payload, []) :=
    drainRxQueue_single_eq payload maxNetChunkBytes (by omega) (by omega)
  have hMaskListen : hasCapBits rootAllowMask capTcpListen = true := by decide
  have hMaskConn : hasCapBits rootAllowMask capTcpConnect = true := by decide
  have hIp4Valid : (ipv4Loopback >>> (32 : UInt64)) = 0 := by decide
  have hIp4Loop : ((ipv4Loopback >>> (24 : UInt64)) &&& (0xFF : UInt64)) = 127 := by decide
  have hNoExt : (rootAllowMask &&& capExternal) = 0 := by decide
  have hPort40000s : ((40000 : UInt64) >>> (16 : UInt64)) = 0 := by decide
  refine ⟨st1, st2, st3, st4, st5, 1, 40000, 2, 3, 40001, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [st1, cap1, lsEmpty, initVirtNetState]
    unfold virtStepReq
    simp [findCapById, hMaskListen, virtCapAllowsAddr4, virtIsLoopbackIp4, virtCapAllowsPort,
      hIp4Valid, hIp4Loop, hNoExt, allocBindPort, findFreePortGo, tcp4PortInUse, advanceEphem,
      clampBacklog, incCapSockets, listLenU64, listLenU64Go, listSnoc, listApp, appRev, revAcc,
      u64Eq_eq_decide, u64Lt64_eq_decide, u64Le64_eq_decide,
      rootPortMin, rootPortMax, rootMaxSockets, ephemPortStart, ephemPortEnd,
      maxTotalSockets, maxAcceptQueue]
  · dsimp only [st1, st2, cap2, cap1, lsEmpty, lsWithPc, pc, cSock]
    unfold virtStepReq
    simp [findCapById, hMaskConn, virtCapAllowsAddr4, virtIsLoopbackIp4, virtCapAllowsPort,
      hIp4Valid, hIp4Loop, hNoExt, hPort40000s, findTcp4Listener, ip4DestMatch, enqueuePending,
      advanceEphem, incCapSockets, listLenU64, listLenU64Go, listSnoc, listApp, appRev, revAcc,
      u64Eq_eq_decide, u64Lt64_eq_decide, u64Le64_eq_decide,
      rootPortMin, rootPortMax, rootMaxSockets, ephemPortStart, ephemPortEnd, maxTotalSockets]
  · dsimp only [st2, st3, cap3, cap2, cap1, lsEmpty, lsWithPc, pc, cSock, sSock0]
    unfold virtStepReq
    simp [findCapById, hMaskListen, lookupOwnedSock, findSockById,
      updateSockById, incCapSockets, listLenU64, listLenU64Go, listSnoc, listApp, appRev, revAcc,
      u64Eq_eq_decide, u64Lt64_eq_decide, rootMaxSockets, maxTotalSockets]
  · dsimp only [st3, st4, cap3, cap1, lsEmpty, cSock, sSock0, sSock1]
    have hNotFull : u64Lt64 maxTcpRxBytes (UInt64.ofNat payload.size) = false := by
      rw [u64Lt64_eq_decide, u64_toNat_ofNat_lt (by omega)]
      have hCap : maxTcpRxBytes.toNat = 16384 := by decide
      rw [hCap]
      exact decide_eq_false (by omega)
    unfold virtStepReq
    simp [findCapById, lookupOwnedSock, findSockById, hClone, hNz,
      deliverTcpBytes, deliverToActiveTcp, rxQueueBytes, rxQueueBytesGo, hNotFull,
      listSnoc, listApp, appRev, revAcc, u64Eq_eq_decide]
  · dsimp only [st4, st5, st3, cap3, cap1, lsEmpty, cSock, sSock0, sSock1]
    unfold virtStepReq
    simp [findCapById, lookupOwnedSock, findSockById,
      hMinMax, hMaxNe0, hDrain, updateSockById, u64Eq_eq_decide]

private theorem cleanOwnerSocks_removes_owner (origSocks : List VirtSock) (ownerId : UInt64)
    (socks : List VirtSock) :
    ∀ s ∈ cleanOwnerSocks origSocks ownerId socks, s.ownerCapId ≠ ownerId := by
  induction socks with
  | nil =>
    intro s hs
    cases hs
  | cons hd tl ih =>
    intro s hs
    unfold cleanOwnerSocks at hs
    by_cases hOwn : hd.ownerCapId = ownerId
    · have hEq : u64Eq hd.ownerCapId ownerId = true := by
        rw [u64Eq_eq_decide]; exact decide_eq_true hOwn
      rw [hEq] at hs
      simp only [↓reduceIte] at hs
      exact ih s hs
    · have hNe : u64Eq hd.ownerCapId ownerId = false := by
        rw [u64Eq_eq_decide]; exact decide_eq_false hOwn
      rw [hNe] at hs
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hs
      rcases hs with rfl | htl
      · cases hd.kind <;> simpa using hOwn
      · exact ih s htl

private theorem zeroCapSockets_sets_zero (ownerId : UInt64) (caps : List VirtCapSlot) :
    ∀ c ∈ zeroCapSockets ownerId caps, c.id = ownerId → c.activeSockets = 0 := by
  induction caps with
  | nil =>
    intro c hc
    cases hc
  | cons hd tl ih =>
    intro c hc hid
    simp only [zeroCapSockets, List.mem_cons] at hc
    rcases hc with rfl | htl
    · by_cases hEqId : hd.id = ownerId
      · have hEq : u64Eq hd.id ownerId = true := by
          rw [u64Eq_eq_decide]; exact decide_eq_true hEqId
        simp [hEq]
      · have hNe : u64Eq hd.id ownerId = false := by
          rw [u64Eq_eq_decide]; exact decide_eq_false hEqId
        simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hid
        exact absurd hid hEqId
    · exact ih c htl hid

/-- **Bounded TCP `rxQueue` Backpressure Theorem:** whenever a connected peer's `rxQueue`
already holds `rxQueueBytes rxQ` bytes such that `rxQueueBytes rxQ + payload.size > maxTcpRxBytes`
(`16384` bytes), `virtStepReq` rejects `NetReq.send` with `NetResp.err errAgain` without
enqueuing `payload` or growing `rxQueue`. -/
theorem virtTcp_send_backpressures_full_rxQueue
    (cap : VirtCapSlot) (cSockId sSockId : UInt64)
    (rxQ : List ByteArray) (payload : ByteArray)
    (hNe : cSockId ≠ sSockId)
    (hPos : 0 < payload.size) (hLen : payload.size ≤ 4093)
    (hFull : maxTcpRxBytes.toNat < (rxQueueBytes rxQ + UInt64.ofNat payload.size).toNat) :
    let cSock : VirtSock := { sockId := cSockId, ownerCapId := cap.id, kind := .tcpConn sSockId false [] false }
    let sSock : VirtSock := { sockId := sSockId, ownerCapId := cap.id, kind := .tcpConn cSockId false rxQ false }
    let st : VirtNetState :=
      { caps := [cap], socks := [cSock, sSock], nextCapId := cap.id + 1,
        nextSockId := sSockId + 1, nextEphemPort := ephemPortStart, totalOps := 0 }
    virtStepReq st cap.id (NetReq.send cSockId 0 payload) =
      VirtReqOutcome.reply { st with totalOps := 1 } (NetResp.err errAgain) := by
  intro cSock sSock st
  have hMaxNat : maxNetChunkBytes.toNat = 4093 := by decide
  have hClone : cloneCappedBytes payload maxNetChunkBytes = (payload, UInt64.ofNat payload.size) :=
    cloneCappedBytes_eq_of_le payload maxNetChunkBytes (by omega)
  have hNz : u64Eq (UInt64.ofNat payload.size) 0 = false := by
    rw [u64Eq_eq_decide]
    apply decide_eq_false
    intro hz
    have hnat := congrArg UInt64.toNat hz
    rw [u64_toNat_ofNat_lt (by omega)] at hnat
    have h0 : (0 : UInt64).toNat = 0 := rfl
    rw [h0] at hnat
    omega
  have hGt : u64Lt64 maxTcpRxBytes (rxQueueBytes rxQ + UInt64.ofNat payload.size) = true := by
    rw [u64Lt64_eq_decide]; exact decide_eq_true hFull
  have hNeEq : u64Eq cSockId sSockId = false := by
    rw [u64Eq_eq_decide]; exact decide_eq_false hNe
  dsimp only [st, cSock, sSock]
  unfold virtStepReq
  simp [findCapById, lookupOwnedSock, findSockById, hClone, hNz, hNeEq,
    deliverTcpBytes, deliverToActiveTcp, hGt, u64Eq_eq_decide]

/-- **Dead Client Socket Reclamation Theorem:** closing a dead client slot (`ownerId`)
removes every socket owned by `ownerId` from `st.socks` and resets `ownerId`'s
`activeSockets` counter to `0`. -/
theorem virtClose_cleans_owner_sockets (st : VirtNetState) (ownerId : UInt64) :
    (∀ s ∈ (virtCloseOwnerSockets st ownerId).socks, s.ownerCapId ≠ ownerId) ∧
    (∀ c ∈ (virtCloseOwnerSockets st ownerId).caps, c.id = ownerId → c.activeSockets = 0) :=
  ⟨cleanOwnerSocks_removes_owner st.socks ownerId st.socks,
   zeroCapSockets_sets_zero ownerId st.caps⟩

end IxOS.NetVirtActor
