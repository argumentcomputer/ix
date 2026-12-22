-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Lts
public import X86.Base.Address
public import X86.Config.Profile

/-! Shared memory with one buffer of pending stores per agent. A store joins its agent's buffer and
reaches memory in a later internal step. A load reads through its agent's buffer. An `rmw` is an
atomic read-modify-write. A processor may also copy code early, and run the copies later. -/

@[expose] public section
namespace X86

/-! ## Events -/

/-- `π` names the processors. Lean's compiled tables need some hash of agents. -/
inductive Agent (π : Type)
  | processor (i : π)
  | device (d : Nat)
  deriving DecidableEq

instance {π : Type} : Hashable (Agent π) := ⟨fun _ => 0⟩

variable {π : Type} [DecidableEq π]

def Agent.isProcessor : Agent π → Bool
  | .processor _ => true
  | .device _ => false

inductive StoreKind
  | plain | nonTemporal | string
  deriving DecidableEq

/-- A locked instruction, or the processor updating a structure that it keeps: a descriptor, a
`Lease` or the interrupt requests of a guest. -/
inductive RmwKind
  | lock | implicit
  deriving DecidableEq

/-- A fence that takes a place in the buffer. -/
inductive BufferedFence
  /-- Later stores wait for earlier stores. -/
  | sfence
  /-- Later loads and stores wait for earlier stores. -/
  | mfence
  /-- Separates the stores of two string instructions. -/
  | endString
  deriving DecidableEq

inductive Fence
  | buffered (m : BufferedFence)
  /-- Waits until no MFENCE is buffered, and orders nothing else. -/
  | lfence
  /-- Waits until the buffer is empty. -/
  | drain
  /-- Drops prefetched code. -/
  | discardPrefetch
  /-- Drops the prefetched code that the agent has rewritten. Every jump does this. -/
  | discardRewritten

/-- One indivisible exchange between an agent and the memory system. -/
inductive MemEvent
  | load (bytes : Bytes)
  | store (kind : StoreKind) (bytes : Bytes)
  | rmw (who : RmwKind) (changes : List ByteUpdate)
  | fence (f : Fence)
  /-- `none` if the fetch fails on an outdated copy. -/
  | fetch (loc : Loc) (val : Option (List Byte))
  | prefetch (a : PAddr)
  /-- The page walker reads an entry; `faults` if a data access faults on it. -/
  | walkRead (faults : Bool) (bytes : Bytes)
  /-- The page walker sets a flag in a table entry. Prefetched copies miss it. SDM 3A 5.8. -/
  | walkUpdate (changes : List ByteUpdate)

inductive DeviceAccess
  | load (bytes : Bytes)
  | store (kind : StoreKind) (bytes : Bytes)
  | rmw (changes : List ByteUpdate)
  | fence (f : Fence)

def DeviceAccess.event : DeviceAccess → MemEvent
  | .load bytes => .load bytes
  | .store kind bytes => .store kind bytes
  | .rmw changes => .rmw .lock changes
  | .fence f => .fence f

/-- A step serves an event for an agent, or is internal. An agent waits until it is served, so
the memory of a machine must serve every kind of event. -/
abbrev MemorySystem (π : Type) (State : Type) := Lts (Agent π × Option MemEvent) State

/-! ## State -/

inductive BufferEntry
  | write (kind : StoreKind) (bytes : Bytes)
  | fence (m : BufferedFence)

/-- A code byte fetched early. -/
structure Prefetched where
  addr : PAddr
  val : Byte
  /-- The bytes below it in its aligned 8, read with it, nearest first. -/
  below : Bytes
  /-- The agent holding the copy has since written this address. -/
  rewritten : Bool
  /-- A write that fetching may miss has since changed this address. -/
  missed : Bool
  /-- The agent's last write here, or one buffered when the copy was made, was non-temporal. -/
  streamed : Bool

structure Memory (π : Type) where
  contents : Contents
  /-- Oldest entry first. -/
  buffer : Table (Agent π) (List BufferEntry)
  /-- Newest copy first. -/
  prefetched : Table (Agent π) (List Prefetched)

/-- Memory with these contents, nothing buffered and nothing prefetched. -/
def Memory.initial (contents : Contents) : Memory π :=
  ⟨contents, Table.const [], Table.const []⟩

/-! ## Store buffers -/

def BufferEntry.bytes : BufferEntry → Bytes
  | .write _ bytes => bytes
  | .fence _ => []

def BufferEntry.isFence (m : BufferedFence) : BufferEntry → Bool
  | .write _ _ => false
  | .fence k => k == m

def BufferEntry.isWrite (kind : StoreKind) : BufferEntry → Bool
  | .write k _ => k == kind
  | .fence _ => false

/-- Fetches are sure to see the entry. SDM 1 10.4.6.2, APM 2 7.5.2. -/
def BufferEntry.snooped (e : BufferEntry) : Bool := !e.isWrite .nonTemporal

/-- Whether two kinds of entry may leave the buffer out of order. -/
def BufferEntry.unordered (p : Profile) : BufferEntry → BufferEntry → Bool
  | .fence .sfence, _ | _, .fence .sfence | .fence .mfence, _ | _, .fence .mfence => false
  | .write .nonTemporal _, _ | _, .write .nonTemporal _ => p.allows .nonTemporalStoresReorder
  | .write .string _, .write .string _ => p.allows .stringStoresReorder
  | .write .plain _, _ | _, .write .plain _ | .fence .endString, _ | _, .fence .endString => false

def BufferEntry.passes (p : Profile) (young old : BufferEntry) : Bool :=
  young.unordered p old && !overlap young.bytes.loc old.bytes.loc

/-- The newest of `stores` that overlaps `loc`, if any, covers all of it. -/
def forwardsWhole (stores : List Bytes) (loc : Loc) : Bool :=
  (stores.reverse.find? (overlap loc ·.loc)).all fun newest => loc.all (newest.loc.contains ·)

namespace Memory
variable (p : Profile) (m : Memory π) (i : Agent π)

def pending : List Bytes := (m.buffer.get i).map BufferEntry.bytes

/-- Memory as agent `i` sees it, through its own buffer. -/
def view : Contents := .ofFn fun a => (m.pending i).foldl (byteAfter a) (m.contents.get a)

def overwrite (bytes : Bytes) : Memory π := { m with contents := m.contents.write bytes }

def setBuffer (q : List BufferEntry) : Memory π := { m with buffer := m.buffer.set i q }

def enqueue (e : BufferEntry) : Memory π := m.setBuffer i (m.buffer.get i ++ [e])

def drained : Bool := (m.buffer.get i).isEmpty

def fenced : Bool := (m.buffer.get i).any (BufferEntry.isFence .mfence)

/-- No buffered store overlaps `loc`. -/
def avoids (loc : Loc) : Bool := !(m.pending i).any (overlap loc ·.loc)

def canLoad (loc : Loc) : Bool :=
  !m.fenced i && (p.allows .partialForwarding || forwardsWhole (m.pending i) loc)

def canRmw (loc : Loc) : RmwKind → Bool
  | .lock => m.drained i
  | .implicit => m.drained i || (p.allows .postingKeepsBuffer && m.avoids i loc)

def canWalkUpdate (loc : Loc) : Bool :=
  m.drained i ||
    (p.allows .markKeepsBuffer
      && (m.avoids i loc || (p.allows .markPassesStore && !m.fenced i)))

/-- Reads of the page walker are outside the ordering rules. SDM 3A 11.2.3.1, APM 2 7.3.1. -/
def skipChoice (faults : Bool) : Choice := if faults then .faultSkipsBuffer else .walkSkipsBuffer

end Memory

/-! ## Code fetched early -/

def Prefetched.bytes (x : Prefetched) : Bytes := (x.addr, x.val) :: x.below

/-- The copy after its own agent writes `loc`. -/
def Prefetched.note (x : Prefetched) (kind : StoreKind) (loc : Loc) : Prefetched :=
  { x with
    rewritten := x.rewritten || loc.contains x.addr
    missed := x.missed && !loc.contains x.addr
    streamed := if loc.contains x.addr then kind == .nonTemporal else x.streamed
    below := if overlap loc x.below.loc then [] else x.below }

def Prefetched.miss (x : Prefetched) (loc : Loc) : Prefetched :=
  { x with missed := x.missed || loc.contains x.addr }

/-- The bytes whose prefetched copies notice an update. Fetching may miss a descriptor's flags. -/
def RmwKind.noticed (changes : List ByteUpdate) : RmwKind → Loc
  | .lock => changes.map (·.addr)
  | .implicit => []

namespace Memory
variable (p : Profile) (m : Memory π) (i : Agent π)

def setPrefetched (copies : List Prefetched) : Memory π :=
  { m with prefetched := m.prefetched.set i copies }

/-- Memory through the buffered stores that fetches are sure to see. -/
def codeView : Contents :=
  let stores := ((m.buffer.get i).filter (·.snooped)).map BufferEntry.bytes
  .ofFn fun a => stores.foldl (byteAfter a) (m.contents.get a)

/-- A non-temporal store to `loc` is still buffered. -/
def unsettled (loc : Loc) : Bool :=
  (m.buffer.get i).any fun e => !e.snooped && overlap loc e.bytes.loc

def addPrefetched (a : PAddr) : Memory π :=
  let below := (List.range (a % 8)).map fun k => (a - 1 - k, (m.view i).get (a - 1 - k))
  let streamed := m.unsettled i [a]
  m.setPrefetched i
    ({ addr := a, val := (m.codeView i).get a, below := below
       rewritten := streamed, missed := false, streamed := streamed } :: m.prefetched.get i)

def noteWrites (kind : StoreKind) (loc : Loc) : Memory π :=
  m.setPrefetched i ((m.prefetched.get i).map (·.note kind loc))

/-- All copies, once `bytes` are written unnoticed. -/
def markMissed (bytes : Bytes) : Table (Agent π) (List Prefetched) :=
  let changed := Bytes.loc (bytes.filter fun y => y.2 != m.contents.get y.1)
  m.prefetched.map (·.map (·.miss changed))

/-- A write reaches memory. Unless it is `noticed`, the copies of the bytes it changes miss it. -/
def land (noticed : Bool) (bytes : Bytes) : Memory π :=
  { m.overwrite bytes with prefetched := if noticed then m.prefetched else m.markMissed bytes }

/-- The copies of byte `a` that differ from the `view`. -/
def stale (a : PAddr) : List Prefetched :=
  (m.prefetched.get i).filter fun x => x.addr == a && x.val != (m.view i).get a

/-- The bytes agent `i` fetches, or `none` if a copy missed a write. -/
def fetched (loc : Loc) : Option (List Byte) :=
  if (loc.flatMap (m.stale i)).any (·.missed) then none else some (loc.map (m.view i).get)

/-- After a fetch, `older` copies remain only if `rewritten` or `missed`. -/
abbrev afterFetch (newer older : List Prefetched) : Memory π :=
  m.setPrefetched i (newer ++ older.filter fun x => x.rewritten || x.missed)

/-- A jump drops the copies that its stores outdated, unless these were non-temporal.
SDM 1 10.4.6.2, 3A 11.1.3. -/
abbrev dropRewritten : Memory π :=
  m.setPrefetched i ((m.prefetched.get i).filter fun x => !x.rewritten || x.streamed)

/-! ## How memory answers events -/

/-- Memory `m` serves an event of agent `i`, with the memory after it. -/
inductive Serve : MemEvent → Memory π → Prop
  -- ## Data
  | load (bytes : Bytes) (ready : m.canLoad p i bytes.loc)
      (current : (m.view i).holds bytes) : Serve (.load bytes) m
  | store (kind : StoreKind) (bytes : Bytes) :
      Serve (.store kind bytes) ((m.enqueue i (.write kind bytes)).noteWrites i kind bytes.loc)
  | rmw (who : RmwKind) (changes : List ByteUpdate)
      (ready : m.canRmw p i (changes.map (·.addr)) who)
      (current : m.contents.holds (oldBytes changes)) :
      Serve (.rmw who changes)
        ((m.land (i.isProcessor && who == .lock) (newBytes changes)).noteWrites i .plain
          (who.noticed changes))
  | buffered (k : BufferedFence) : Serve (.fence (.buffered k)) (m.enqueue i (.fence k))
  | lfence (ready : m.fenced i = false) : Serve (.fence .lfence) m
  | drain (ready : m.drained i) : Serve (.fence .drain) m
  -- ## Code
  | discardPrefetch : Serve (.fence .discardPrefetch) (m.setPrefetched i [])
  | discardRewritten : Serve (.fence .discardRewritten) (m.dropRewritten i)
  /-- Fetch from memory, or fail if a copy of a fetched byte has missed a write. -/
  | fetch (loc : Loc) :
      Serve (.fetch loc (m.fetched i loc)) (m.afterFetch i [] (m.prefetched.get i))
  /-- Fetch from a copy that is not `rewritten`. It is dropped, as are older copies that are neither
  `rewritten` nor `missed`. -/
  | fetchEarly (newer : List Prefetched) (x : Prefetched) (older : List Prefetched) (bytes : Bytes)
      (held : m.prefetched.get i = newer ++ x :: older) (fresh : x.rewritten = false)
      (first : bytes = x.bytes.take bytes.length) :
      Serve (.fetch bytes.loc (some (bytes.map (·.2)))) (m.afterFetch i newer older)
  /-- As `fetch`, but no copy is dropped. -/
  | fetchKeeping (loc : Loc) (allowed : p.allows .patchUndefined) :
      Serve (.fetch loc (m.fetched i loc)) m
  /-- Fail on a stale copy that the agent has not rewritten. -/
  | fetchPatched (loc : Loc) (allowed : p.allows .patchUndefined)
      (kept : (loc.flatMap (m.stale i)).any (!·.rewritten)) : Serve (.fetch loc none) m
  /-- Fail on a stale copy that it has rewritten. -/
  | fetchRewritten (loc : Loc) (allowed : p.allows .staleOwnCode)
      (kept : (loc.flatMap (m.stale i)).any (·.rewritten)) : Serve (.fetch loc none) m
  /-- SDM 1 10.4.6.2, 3A 14.3.1, APM 2 7.5.2. -/
  | fetchUnsettled (loc : Loc) (allowed : p.allows .streamedCodeMissed)
      (kept : m.unsettled i loc || (loc.flatMap (m.stale i)).any (·.streamed)) :
      Serve (.fetch loc none) m
  | prefetch (a : PAddr) : Serve (.prefetch a) (m.addPrefetched i a)
  -- ## Page walks
  | walkRead {faults : Bool} (bytes : Bytes) (current : (m.view i).holds bytes) :
      Serve (.walkRead faults bytes) m
  /-- SDM 3A 11.2.3.1, APM 2 7.3.1. -/
  | walkReadPastBuffer {faults : Bool} (bytes : Bytes) (allowed : p.allows (skipChoice faults))
      (current : m.contents.holds bytes) : Serve (.walkRead faults bytes) m
  | walkUpdate (changes : List ByteUpdate) (ready : m.canWalkUpdate p i (changes.map (·.addr)))
      (current : m.contents.holds (oldBytes changes)) :
      Serve (.walkUpdate changes) (m.land (noticed := false) (newBytes changes))

inductive Internal : Memory π → Prop
  /-- An entry leaves the buffer. -/
  | propagate (older : List BufferEntry) (e : BufferEntry) (newer : List BufferEntry)
      (held : m.buffer.get i = older ++ e :: newer) (ready : older.all (e.passes p)) :
      Internal ((m.land i.isProcessor e.bytes).setBuffer i (older ++ newer))
  /-- A string store is written and stays in the buffer, to be written again. -/
  | repeatStore (older : List BufferEntry) (e : BufferEntry) (newer : List BufferEntry)
      (held : m.buffer.get i = older ++ e :: newer) (ready : older.all (e.passes p))
      (allowed : p.allows .repeatedStores) (string : e.isWrite .string) :
      Internal (m.land i.isProcessor e.bytes)

end Memory

def x86Memory (p : Profile) : MemorySystem π (Memory π)
  | m, (i, some e) => m.Serve p i e
  | m, (i, none) => m.Internal p i

end X86
