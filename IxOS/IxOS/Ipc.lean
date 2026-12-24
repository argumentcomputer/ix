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
  id       : ChanId
  typeAddr : Digest
  sender   : SipId
  receiver : SipId
  capacity : Nat
  queue    : List Payload
  closed   : Bool := false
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
    if ch.closed || ch.sender != sender || payload.typeAddr != ch.typeAddr ||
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

/-- Attempt to dequeue the next `Payload` from channel `cid` as `receiver`. -/
def dequeue (tbl : ChannelTable) (receiver : SipId) (cid : ChanId) : DequeueResult :=
  match tbl.find? cid with
  | none => .badCapability
  | some ch =>
    if ch.receiver != receiver then .badCapability
    else
      match ch.queue with
      | [] => .empty ch.closed
      | p :: rest =>
        let ch' := { ch with queue := rest }
        let channels' := tbl.channels.map fun c => if c.id == cid then ch' else c
        .msg p { tbl with channels := channels' }

/-- Close a single channel `cid`, clearing its queue and returning the drained payloads
so the monitor can reclaim all in-transit slabs and `.inChannel` arena refs. -/
def closeChannel (tbl : ChannelTable) (cid : ChanId) : Option (List Payload × ChannelTable) :=
  match tbl.find? cid with
  | none => none
  | some ch =>
    let channels' := tbl.channels.map fun c =>
      if c.id == cid then { c with closed := true, queue := [] } else c
    some (ch.queue, { tbl with channels := channels' })

/-- Close every channel where `sip` is either sender or receiver, clearing their queues
and returning the list of affected `ChanId`s for memory reclamation. -/
def closeSipChannels (tbl : ChannelTable) (sip : SipId) : List ChanId × ChannelTable :=
  let affected := (tbl.channels.filter fun c => c.sender == sip || c.receiver == sip).map (·.id)
  let channels' := tbl.channels.map fun c =>
    if c.sender == sip || c.receiver == sip then { c with closed := true, queue := [] } else c
  (affected, { tbl with channels := channels' })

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
