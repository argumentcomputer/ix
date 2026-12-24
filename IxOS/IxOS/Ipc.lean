import IxOS.Types

/-!
# Content-Addressed Zero-Copy Typed IPC Channels (`IxOS.Ipc`)

Models unidirectional typed channels `Chan a_T` connecting a sender SIP and a receiver SIP
inside the living IxOS runtime:
- Each channel pins a 256-bit Ixon v5 type address `typeAddr : Digest`;
- `enqueue` enforces sender identity, open status, bounded queue capacity, and exact
  `payload.typeAddr == ch.typeAddr` (eliminating serialization and nominal type mismatches);
- `dequeue` enforces receiver identity and guarantees the returned `Payload` carries
  `ch.typeAddr`;
- `closeSipChannels` closes every channel touching a terminated SIP and returns the
  channel IDs closed so the monitor can reclaim all in-flight exchange slabs and
  `.inChannel` arena references.
-/

set_option autoImplicit false

namespace IxOS

/-- A content-addressed typed IPC channel `Chan a_T`. -/
structure Channel where
  id           : ChanId
  typeAddr     : Digest
  sender       : SipId
  receiver     : SipId
  capacity     : Nat
  queue        : List Payload
  closed       : Bool := false
  senderClosed : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Table of all IPC channels managed by the IxOS monitor. -/
structure ChannelTable where
  channels   : List Channel
  nextChanId : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ChannelTable

/-- Empty channel table. -/
def empty : ChannelTable :=
  { channels := [], nextChanId := 0 }

/-- Look up a channel by `ChanId`. -/
def find? (tbl : ChannelTable) (cid : ChanId) : Option Channel :=
  tbl.channels.find? (fun ch => ch.id == cid)

/-- Open a fresh bounded channel typed by Ixon type address `typeAddr`.
Requires `capacity > 0`. -/
def openChannel (tbl : ChannelTable) (sender receiver : SipId) (typeAddr : Digest)
    (capacity : Nat) : Option (ChanId × ChannelTable) :=
  if capacity == 0 then none
  else
    let cid := tbl.nextChanId
    let ch : Channel :=
      { id := cid
        typeAddr := typeAddr
        sender := sender
        receiver := receiver
        capacity := capacity
        queue := []
        closed := false }
    some (cid, { channels := ch :: tbl.channels, nextChanId := cid + 1 })

/-- Enqueue a `Payload` onto channel `cid`, checking sender capability, open status,
queue capacity, and exact 256-bit type-address match (`payload.typeAddr == ch.typeAddr`). -/
def enqueue (tbl : ChannelTable) (sender : SipId) (cid : ChanId) (payload : Payload) :
    Option (Channel × ChannelTable) :=
  match tbl.find? cid with
  | none => none
  | some ch =>
    if ch.closed || ch.senderClosed || ch.sender != sender || payload.typeAddr != ch.typeAddr ||
        ch.queue.length ≥ ch.capacity then
      none
    else
      let ch' := { ch with queue := ch.queue ++ [payload] }
      let channels' := tbl.channels.map fun c => if c.id == cid then ch' else c
      some (ch', { tbl with channels := channels' })

/-- Result of attempting to receive from a channel. -/
inductive DequeueResult where
  | msg (payload : Payload) (tbl' : ChannelTable)
  | empty (closed : Bool)
  | badCapability
  deriving BEq, DecidableEq, Repr

/-- Attempt to dequeue the next `Payload` from channel `cid` as `receiver`.
When the sender has cleanly exited (`senderClosed = true`), the live receiver drains any
already-enqueued messages and receives `.empty true` (EOF) once `queue` is empty. -/
def dequeue (tbl : ChannelTable) (receiver : SipId) (cid : ChanId) : DequeueResult :=
  match tbl.find? cid with
  | none => .badCapability
  | some ch =>
    if ch.receiver != receiver then .badCapability
    else
      match ch.queue with
      | [] => .empty (ch.closed || ch.senderClosed)
      | p :: rest =>
        let ch' := { ch with queue := rest }
        let channels' := tbl.channels.map fun c => if c.id == cid then ch' else c
        .msg p { tbl with channels := channels' }

/-- Atomically transfer the send endpoint of an open channel `cid` from `fromSip` to `toSip`,
verifying exact 256-bit `typeAddr` match (used for capability delegation at `spawnEntry`). -/
def transferSender (tbl : ChannelTable) (fromSip toSip : SipId) (cid : ChanId)
    (typeAddr : Digest) : Option ChannelTable :=
  match tbl.find? cid with
  | none => none
  | some ch =>
    if ch.closed || ch.senderClosed || ch.sender != fromSip || ch.typeAddr != typeAddr then none
    else
      let channels' := tbl.channels.map fun c =>
        if c.id == cid then { c with sender := toSip } else c
      some { tbl with channels := channels' }

/-- Atomically transfer the receive endpoint of an open channel `cid` from `fromSip` to `toSip`,
verifying exact 256-bit `typeAddr` match (used for capability delegation at `spawnEntry`). -/
def transferReceiver (tbl : ChannelTable) (fromSip toSip : SipId) (cid : ChanId)
    (typeAddr : Digest) : Option ChannelTable :=
  match tbl.find? cid with
  | none => none
  | some ch =>
    if ch.closed || ch.receiver != fromSip || ch.typeAddr != typeAddr then none
    else
      let channels' := tbl.channels.map fun c =>
        if c.id == cid then { c with receiver := toSip } else c
      some { tbl with channels := channels' }

/-- Close a single channel `cid`, clearing its queue and returning the drained payloads
so the monitor can reclaim all in-transit slabs and `.inChannel` arena refs. -/
def closeChannel (tbl : ChannelTable) (cid : ChanId) : Option (List Payload × ChannelTable) :=
  match tbl.find? cid with
  | none => none
  | some ch =>
    let channels' := tbl.channels.map fun c =>
      if c.id == cid then { c with closed := true, senderClosed := true, queue := [] } else c
    some (ch.queue, { tbl with channels := channels' })

/-- Close every channel where `sip` is either sender or receiver, clearing their queues
and returning the list of affected `ChanId`s for immediate memory reclamation (`killSip`). -/
def closeSipChannels (tbl : ChannelTable) (sip : SipId) : List ChanId × ChannelTable :=
  let affected := (tbl.channels.filter fun c => c.sender == sip || c.receiver == sip).map (·.id)
  let channels' := tbl.channels.map fun c =>
    if c.sender == sip || c.receiver == sip then
      { c with closed := true, senderClosed := true, queue := [] }
    else c
  (affected, { tbl with channels := channels' })

/-- Clean-exit half-close for `exitSip`:
- Channels where `sip` is the receiver (or where `sip` is the sender and `queue` is already empty)
  are closed immediately and returned in `closedCids` for reclamation and blocked-waiter wakeup.
- Channels where `sip` is ONLY the sender and `queue` is non-empty are marked `senderClosed := true`
  so the still-live receiver can finish draining already-enqueued `WORD`/`FROZEN`/`OWNED` replies
  without race conditions. -/
def halfCloseSipChannels (tbl : ChannelTable) (sip : SipId) : List ChanId × ChannelTable :=
  let closedCids := (tbl.channels.filter fun c =>
    c.receiver == sip || (c.sender == sip && c.queue.isEmpty)).map (·.id)
  let channels' := tbl.channels.map fun c =>
    if c.receiver == sip || (c.sender == sip && c.queue.isEmpty) then
      { c with closed := true, senderClosed := true, queue := [] }
    else if c.sender == sip then
      { c with senderClosed := true }
    else c
  (closedCids, { tbl with channels := channels' })

/-! ## Typed Channel Invariant -/

/-- Every channel has a unique ID `< nextChanId`, bounded queue length, empty queue if closed,
and **exact type-address integrity**: every queued `Payload` has `p.typeAddr = ch.typeAddr`. -/
structure WellTyped (tbl : ChannelTable) : Prop where
  idsNodup : (tbl.channels.map (·.id)).Nodup
  idsLt : ∀ ch ∈ tbl.channels, ch.id < tbl.nextChanId
  capPos : ∀ ch ∈ tbl.channels, 0 < ch.capacity
  bounded : ∀ ch ∈ tbl.channels, ch.queue.length ≤ ch.capacity
  closedEmpty : ∀ ch ∈ tbl.channels, ch.closed = true → ch.queue = []
  typeMatch : ∀ ch ∈ tbl.channels, ∀ p ∈ ch.queue, p.typeAddr = ch.typeAddr

end ChannelTable

end IxOS
