import IxCC.Rt.Rc.Classes
import IxCC.Rt.Rc.Gen.Proof.AllocatorReady
import IxCC.Rt.Rc.Gen.Proof.AllocTotal
import IxCC.Rt.Rc.Gen.Proof.InPlace
import IxCC.Rt.Rc.Gen.Proof.FreeTable
import IxCC.Own.Rc.Proof.LeakFreedom
import IxCC.Sys.Prog

/-! # Allocator Space-Bound Model (`IxCC.Rt.Rc.SpaceBound`)

Kernel-pure, universe-0 space-accounting definitions over IxCC's 71-class verified RC allocator
(`IxCC.Rt.Rc.Classes`, `IxCC.Rt.Rc.Gen.AllocatorReady`, `IxCC.Own.Rc.LeakFreedom`) and
`IxCC.Sys.Prog.StepMachine`:

1. **Physical byte accounting:** `liveBytes`, `freeSlotBytes`, `freeListBytes`, `pendingBytes`,
   `reservedBytes`, `totalSlotBytes`, `bumpUsed`, and `regionCapacity` over real 71-class
   `Slot` partitions and per-class free lists `1 .. 71`.
2. **Core space properties:** `AllocatorHighWater` (`T5`), `StepBoundaryLeakFree` (`T4`),
   `Promptness`, and `BoundaryIdle`.
3. **71-class segregated RC arena vs. immortal bump arena:** `ClassProfile`, `profileBytes`,
   `RcArena`, `ImmortalArena`, `ArenaSync`, `StepPeakWithin`, and `Tier3Tight`, separating a
   freeing RC heap (unbounded multi-step execution in a fixed region `R ≥ profileBytes need`)
   from an immortal bump heap (guaranteed OOM once total allocations exceed `R`).
4. **Concrete `A1` steady-state message-loop witness** (`step (@unique s) (@unique m) : @unique State`).
-/

set_option autoImplicit false

namespace IxCC.Rt.Rc.SpaceBound

open IxCC.Lir (Word)
open IxCC.Rt.Rc
open IxCC.Rt.Rc.Procs (Slot SlotKind AddressMap)
open IxCC.Own (Heap RVal Body OMode Cell)
open IxCC.Own.Rc (Balance HeapOk refsIn)
open IxCC.Sys (Prog Action Answer)

/-! ## 1. Physical 71-Class Byte Footprints -/

/-- All 71 valid runtime size classes (`1, 2, ..., 71`). -/
def allClasses : List Nat :=
  List.range' 1 maxClass

/-- Predicate stating that `c` is a valid runtime size class (`1 ≤ c ≤ 71`). -/
def validClass (c : Nat) : Prop :=
  1 ≤ c ∧ c ≤ maxClass

/-- Physical byte footprint of a single allocator slot. -/
def slotBytes (s : Slot) : Nat :=
  classBytes s.cls

/-- Classification predicates on `SlotKind`. -/
def isLiveSlot (s : Slot) : Bool :=
  match s.kind with
  | .live _ => true
  | _ => false

def isFreeSlot (s : Slot) : Bool :=
  match s.kind with
  | .free => true
  | _ => false

def isPendingSlot (s : Slot) : Bool :=
  match s.kind with
  | .pending _ _ _ => true
  | _ => false

def isReservedSlot (s : Slot) : Bool :=
  match s.kind with
  | .reserved => true
  | _ => false

/-- Total byte footprint of every slot in a physical partition. -/
def totalSlotBytes (slots : List Slot) : Nat :=
  (slots.map slotBytes).sum

/-- Exact byte footprint of live cells in a physical partition. -/
def liveBytes (slots : List Slot) : Nat :=
  ((slots.filter isLiveSlot).map slotBytes).sum

/-- Exact byte footprint of recycled (free) slots in a physical partition. -/
def freeSlotBytes (slots : List Slot) : Nat :=
  ((slots.filter isFreeSlot).map slotBytes).sum

/-- Exact byte footprint of pending (mid-release) slots in a physical partition. -/
def pendingBytes (slots : List Slot) : Nat :=
  ((slots.filter isPendingSlot).map slotBytes).sum

/-- Exact byte footprint of reserved (pre-publication) slots in a physical partition. -/
def reservedBytes (slots : List Slot) : Nat :=
  ((slots.filter isReservedSlot).map slotBytes).sum

/-- Exact byte footprint of all recycled cells stored across all 71 class free lists. -/
def freeListBytes (lists : Nat → List Word) : Nat :=
  (allClasses.map fun c => (lists c).length * classBytes c).sum

/-- Bytes carved from the region by the bump pointer (`bump - base`). -/
def bumpUsed (base bump : Word) : Nat :=
  bump.toNat - base.toNat

/-- Total byte capacity of the arena region (`limit - base`). -/
def regionCapacity (base limit : Word) : Nat :=
  limit.toNat - base.toNat

/-- Remaining untouched bytes above the bump pointer (`limit - bump`). -/
def bumpRemaining (bump limit : Word) : Nat :=
  limit.toNat - bump.toNat

/-- Count of live slots belonging to class `c`. -/
def liveClassCount (slots : List Slot) (c : Nat) : Nat :=
  (slots.filter fun s => isLiveSlot s && decide (s.cls = c)).length

/-- Count of free slots belonging to class `c`. -/
def freeClassCount (slots : List Slot) (c : Nat) : Nat :=
  (slots.filter fun s => isFreeSlot s && decide (s.cls = c)).length

/-- Count of all slots belonging to class `c`. -/
def slotClassCount (slots : List Slot) (c : Nat) : Nat :=
  (slots.filter fun s => decide (s.cls = c)).length

/-! ## 2. High-Water (`T5`), Step-Boundary Leak Freedom (`T4`), and Promptness -/

/-- `T5` (Allocator high-water): bump consumption stays within `bound ≤ regionCapacity`, and
every bumped byte is partitioned cleanly among live, free, pending, and reserved slots. -/
def AllocatorHighWater (slots : List Slot) (base bump limit : Word) (bound : Nat) : Prop :=
  bumpUsed base bump ≤ bound ∧
    bound ≤ regionCapacity base limit ∧
    liveBytes slots + freeSlotBytes slots + pendingBytes slots + reservedBytes slots =
      bumpUsed base bump

/-- A step boundary is idle when no slot is mid-release (`.pending`) or unpublished (`.reserved`). -/
def BoundaryIdle (slots : List Slot) : Prop :=
  ∀ s ∈ slots, isPendingSlot s = false ∧ isReservedSlot s = false

/-- Graph reachability in an abstract `Own.Heap` from a root list `roots`. -/
inductive Reachable {nc : Bool} (H : Heap nc) (roots : List RVal) : Nat → Prop where
  | root {l : Nat} : RVal.loc l ∈ roots → Reachable H roots l
  | field {p l rc : Nat} {m : OMode} {b : Body} :
      Reachable H roots p →
      H.cell? p = some (.live rc m b) →
      RVal.loc l ∈ b.fields →
      Reachable H roots l

/-- `T4` (Step-boundary leak freedom): every live cell in the heap at a step boundary is
reachable from the retained step roots `roots` — zero leaked unreachable cells. -/
def StepBoundaryLeakFree {nc : Bool} (H : Heap nc) (roots : List RVal) : Prop :=
  ∀ l rc m b, H.cell? l = some (.live rc m b) → Reachable H roots l

/-- Token promptness at a step boundary: `HeapOk` acyclic older-field shape, zero pending
release worklist, and external tokens held strictly and exclusively for the retained `roots`. -/
structure Promptness {nc : Bool} (H : Heap nc) (external : Nat → Nat) (roots : List RVal) : Prop where
  heapOk : HeapOk H
  balance : Balance H external []
  exact_roots : ∀ l, external l = refsIn l roots

/-! ## 3. 71-Class Segregated RC Arena vs. Immortal Bump Arena -/

/-- Per-class cell counts across the 71 runtime size classes. -/
abbrev ClassProfile := Nat → Nat

/-- Zero profile (no cells in any class). -/
def profileZero : ClassProfile := fun _ => 0

/-- Single-class update on a `ClassProfile`. -/
def profileUpdate (P : ClassProfile) (c v : Nat) : ClassProfile :=
  fun c' => if c' = c then v else P c'

/-- Increment class `c` in a `ClassProfile` by 1. -/
def profileInc (P : ClassProfile) (c : Nat) : ClassProfile :=
  fun c' => if c' = c then P c + 1 else P c'

/-- Decrement class `c` in a `ClassProfile` by 1. -/
def profileDec (P : ClassProfile) (c : Nat) : ClassProfile :=
  fun c' => if c' = c then P c - 1 else P c'

/-- Pointwise addition of two `ClassProfile`s. -/
def profileAdd (P Q : ClassProfile) : ClassProfile :=
  fun c => P c + Q c

/-- Exact byte footprint of a `ClassProfile` across all 71 runtime size classes. -/
def profileBytes (P : ClassProfile) : Nat :=
  (allClasses.map fun c => P c * classBytes c).sum

/-- Pointwise ordering of `ClassProfile`s over valid classes `1 .. 71`. -/
def ProfileLe (P Q : ClassProfile) : Prop :=
  ∀ c, validClass c → P c ≤ Q c

/-- Pointwise equality of `ClassProfile`s over valid classes `1 .. 71`. -/
def ProfileEq (P Q : ClassProfile) : Prop :=
  ∀ c, validClass c → P c = Q c

/-- Decidable check for `ProfileLe` over all 71 runtime size classes. -/
def profileLeBool (P Q : ClassProfile) : Bool :=
  allClasses.all fun c => decide (P c ≤ Q c)

/-- Elementary allocator action in a multi-step execution trace. -/
inductive ArenaOp where
  | alloc (cls : Nat)
  | free (cls : Nat)
  | reuse (cls : Nat)
  deriving DecidableEq, Repr

/-- Execution outcome of an arena operation or multi-step run.
`oom` corresponds to `Sem.Resource.heap`. -/
inductive ArenaOutcome (α : Type) where
  | ok (val : α)
  | oom
  | invalid
  deriving DecidableEq, Repr

/-- Abstract state of IxCC's 71-class segregated free-list RC allocator in a fixed region
of `cap` bytes. -/
structure RcArena where
  cap : Nat
  bump : Nat
  live : ClassProfile
  free : ClassProfile

namespace RcArena

/-- Fresh empty RC arena of capacity `cap` bytes. -/
def empty (cap : Nat) : RcArena :=
  { cap := cap, bump := 0, live := profileZero, free := profileZero }

/-- Live cell bytes across all 71 classes. -/
def liveBytes (a : RcArena) : Nat :=
  profileBytes a.live

/-- Recycled free-list bytes across all 71 classes. -/
def freeListBytes (a : RcArena) : Nat :=
  profileBytes a.free

/-- Total bytes owned by the arena (`live + free` across all 71 classes). -/
def totalBytes (a : RcArena) : Nat :=
  profileBytes (profileAdd a.live a.free)

/-- Invariant tying `RcArena` to exact 71-class physical byte accounting and region capacity. -/
structure WellFormed (a : RcArena) : Prop where
  bump_le_cap : a.bump ≤ a.cap
  bump_exact : a.bump = a.totalBytes

/-- Single allocator transition matching `Gen.AllocatorReady.{reserve_free,reserve_bump}` and
`Gen.release_caller_ready` / in-place reuse. -/
def step (a : RcArena) : ArenaOp → ArenaOutcome RcArena
  | .alloc c =>
      if 1 ≤ c ∧ c ≤ maxClass then
        if a.free c > 0 then
          .ok { a with live := profileInc a.live c, free := profileDec a.free c }
        else if a.bump + classBytes c ≤ a.cap then
          .ok { a with bump := a.bump + classBytes c, live := profileInc a.live c }
        else
          .oom
      else
        .invalid
  | .free c =>
      if 1 ≤ c ∧ c ≤ maxClass ∧ a.live c > 0 then
        .ok { a with live := profileDec a.live c, free := profileInc a.free c }
      else
        .invalid
  | .reuse c =>
      if 1 ≤ c ∧ c ≤ maxClass ∧ a.live c > 0 then
        .ok a
      else
        .invalid

/-- Execute a finite sequence of allocator operations on an `RcArena`. -/
def runOps (a : RcArena) : List ArenaOp → ArenaOutcome RcArena
  | [] => .ok a
  | op :: ops =>
      match a.step op with
      | .ok a' => runOps a' ops
      | .oom => .oom
      | .invalid => .invalid

end RcArena

/-- Correspondence between an abstract 71-class `RcArena` and a concrete physical
`Gen.AllocatorReady` partition `(slots, lists, base, bump, limit)`. -/
structure ArenaSync (a : RcArena) (slots : List Slot) (lists : Nat → List Word)
    (base bump limit : Word) : Prop where
  cap_eq : a.cap = regionCapacity base limit
  bump_eq : a.bump = bumpUsed base bump
  live_eq : ∀ c, validClass c → a.live c = liveClassCount slots c
  free_eq : ∀ c, validClass c → a.free c = (lists c).length

/-- Abstract state of an immortal bump-only allocator (never recycles freed cells and
cannot reuse static cells in place). -/
structure ImmortalArena where
  cap : Nat
  bump : Nat
  live : ClassProfile

namespace ImmortalArena

/-- Fresh empty immortal bump arena of capacity `cap` bytes. -/
def empty (cap : Nat) : ImmortalArena :=
  { cap := cap, bump := 0, live := profileZero }

/-- Single immortal transition: `.alloc` and `.reuse` always bump-allocate (static cells
cannot be reused in place); `.free` is a no-op that never returns bytes to the arena. -/
def step (a : ImmortalArena) : ArenaOp → ArenaOutcome ImmortalArena
  | .alloc c =>
      if 1 ≤ c ∧ c ≤ maxClass then
        if a.bump + classBytes c ≤ a.cap then
          .ok { a with bump := a.bump + classBytes c, live := profileInc a.live c }
        else
          .oom
      else
        .invalid
  | .free c =>
      if 1 ≤ c ∧ c ≤ maxClass then .ok a else .invalid
  | .reuse c =>
      if 1 ≤ c ∧ c ≤ maxClass then
        if a.bump + classBytes c ≤ a.cap then
          .ok { a with bump := a.bump + classBytes c, live := profileInc a.live c }
        else
          .oom
      else
        .invalid

/-- Execute a finite sequence of allocator operations on an `ImmortalArena`. -/
def runOps (a : ImmortalArena) : List ArenaOp → ArenaOutcome ImmortalArena
  | [] => .ok a
  | op :: ops =>
      match a.step op with
      | .ok a' => runOps a' ops
      | .oom => .oom
      | .invalid => .invalid

end ImmortalArena

/-- Total fresh bytes demanded by `.alloc` and `.reuse` operations in a step's op trace. -/
def opsAllocBytes : List ArenaOp → Nat
  | [] => 0
  | .alloc c :: rest => classBytes c + opsAllocBytes rest
  | .reuse c :: rest => classBytes c + opsAllocBytes rest
  | .free _ :: rest => opsAllocBytes rest

/-! ## 4. `Tier3Tight need` and Multi-Step Execution Drivers -/

/-- Step-level peak-live obligation: executing `ops` from live profile `L₀` visits only
valid classes, never frees an empty class, and stays pointwise `≤ need` at every
intermediate point, terminating at live profile `L₁`. -/
inductive StepPeakWithin (need : ClassProfile) :
    ClassProfile → List ArenaOp → ClassProfile → Prop where
  | nil {L : ClassProfile} :
      ProfileLe L need →
      StepPeakWithin need L [] L
  | alloc {L L₁ : ClassProfile} {c : Nat} {ops : List ArenaOp} :
      validClass c →
      ProfileLe L need →
      L c + 1 ≤ need c →
      StepPeakWithin need (profileInc L c) ops L₁ →
      StepPeakWithin need L (.alloc c :: ops) L₁
  | free {L L₁ : ClassProfile} {c : Nat} {ops : List ArenaOp} :
      validClass c →
      ProfileLe L need →
      0 < L c →
      StepPeakWithin need (profileDec L c) ops L₁ →
      StepPeakWithin need L (.free c :: ops) L₁
  | reuse {L L₁ : ClassProfile} {c : Nat} {ops : List ArenaOp} :
      validClass c →
      ProfileLe L need →
      0 < L c →
      StepPeakWithin need L ops L₁ →
      StepPeakWithin need L (.reuse c :: ops) L₁

/-- `Tier3Tight need`: a multi-step machine whose per-step allocator trace starts at its
step-boundary live profile `stepLive s ≤ need`, stays pointwise `≤ need` at every
intermediate allocation (live state + transient scratch), and returns cleanly to the
next step boundary `stepLive (stepNext s)` with zero leak drift. -/
structure Tier3Tight {S : Type} (need : ClassProfile)
    (stepOps : S → List ArenaOp) (stepNext : S → S) (stepLive : S → ClassProfile) : Prop where
  boundary_le : ∀ s, ProfileLe (stepLive s) need
  step_within : ∀ s, StepPeakWithin need (stepLive s) (stepOps s) (stepLive (stepNext s))

/-- Run `k` steps of a step-loop machine on `RcArena`. -/
def runStepsRc {S : Type} (stepOps : S → List ArenaOp) (stepNext : S → S) :
    Nat → S → RcArena → ArenaOutcome (S × RcArena)
  | 0, s, a => .ok (s, a)
  | k + 1, s, a =>
      match a.runOps (stepOps s) with
      | .ok a' => runStepsRc stepOps stepNext k (stepNext s) a'
      | .oom => .oom
      | .invalid => .invalid

/-- Run `k` steps of a step-loop machine on `ImmortalArena`. -/
def runStepsImmortal {S : Type} (stepOps : S → List ArenaOp) (stepNext : S → S) :
    Nat → S → ImmortalArena → ArenaOutcome (S × ImmortalArena)
  | 0, s, a => .ok (s, a)
  | k + 1, s, a =>
      match a.runOps (stepOps s) with
      | .ok a' => runStepsImmortal stepOps stepNext k (stepNext s) a'
      | .oom => .oom
      | .invalid => .invalid

/-- Run an `IxCC.Sys.Prog.StepMachine` along an arbitrary syscall-answer trace `answers`,
applying each step's allocator operations `stepOps s` to the 71-class `RcArena`. -/
def runStepMachineRc {S : Type} (m : Prog.StepMachine S) (stepOps : S → List ArenaOp) :
    List Answer → S → RcArena → ArenaOutcome (S × RcArena)
  | [], s, a => .ok (s, a)
  | ans :: rest, s, a =>
      match a.runOps (stepOps s) with
      | .ok a' =>
          match m.step s ans with
          | some s' => runStepMachineRc m stepOps rest s' a'
          | none => .ok (s, a')
      | .oom => .oom
      | .invalid => .invalid

/-- `Tier3Tight` specialized to an `IxCC.Sys.Prog.StepMachine`: every reachable transition
`m.step s ans = some s'` keeps intermediate live cells pointwise `≤ need` and lands at
`stepLive s'`. -/
structure Tier3TightMachine {S : Type} (need : ClassProfile)
    (m : Prog.StepMachine S) (stepOps : S → List ArenaOp) (stepLive : S → ClassProfile) : Prop where
  boundary_le : ∀ s, ProfileLe (stepLive s) need
  step_within : ∀ s ans s', m.step s ans = some s' →
    StepPeakWithin need (stepLive s) (stepOps s) (stepLive s')
  halt_within : ∀ s ans, m.step s ans = none →
    ∃ L', StepPeakWithin need (stepLive s) (stepOps s) L'

/-! ## 5. Concrete `A1` Steady-State Message-Loop Witness -/

/-- State cell class for the `A1` steady-state message loop (2 fields → class 3 = 24 bytes). -/
def a1StateClass : Nat := 3

/-- Message cell class for the `A1` steady-state message loop (2 fields → class 3 = 24 bytes). -/
def a1MsgClass : Nat := 3

/-- Peak live profile for the `A1` message loop: at most 3 simultaneously live class-3 cells
(old state + incoming message + newly constructed next state = 72 bytes). -/
def a1Need : ClassProfile :=
  fun c => if c = a1StateClass then 3 else 0

/-- Boundary live profile for the `A1` message loop: 1 live state cell (24 bytes). -/
def a1Boundary : ClassProfile :=
  fun c => if c = a1StateClass then 1 else 0

/-- Initial state allocation before the loop begins (allocates the initial state cell). -/
def a1InitOps : List ArenaOp :=
  [.alloc a1StateClass]

/-- One iteration of the `A1` message loop (`step (@unique s) (@unique m) : @unique State`):
receive/allocate message, allocate next state, free consumed message, free old state. -/
def a1StepOps : List ArenaOp :=
  [.alloc a1MsgClass, .alloc a1StateClass, .free a1MsgClass, .free a1StateClass]

/-- Multi-class steady-state witness: state in class 3 (24 B), transient buffer in class 10
(80 B), and transient scratch pair in class 2 (16 B). Peak = 2*24 + 80 + 16 = 144 B. -/
def multiClassNeed : ClassProfile :=
  fun c => if c = 3 then 2 else if c = 10 then 1 else if c = 2 then 1 else 0

def multiClassBoundary : ClassProfile :=
  fun c => if c = 3 then 1 else 0

def multiClassInitOps : List ArenaOp :=
  [.alloc 3]

def multiClassStepOps : List ArenaOp :=
  [.alloc 10, .alloc 2, .alloc 3, .free 2, .free 10, .free 3]

/-! ## 6. Concrete `AllocatorReady` Trace Bridge (`ArenaSync`) -/

/-- Publish a freshly reserved slot at `cell` as a `.live loc` slot. -/
def publishReservedSlot (cell : Word) (loc : Nat) (slots : List Slot) : List Slot :=
  slots.map fun slot => if slot.address = cell then { slot with kind := .live loc } else slot

/-- Per-class slot conservation: every valid size class keeps the exact same total slot count
(live + free + pending + reserved), as preserved by release/reclamation and in-place reuse. -/
def SlotClassConserved (slots slots' : List Slot) : Prop :=
  ∀ c, validClass c → slotClassCount slots' c = slotClassCount slots c

/-- Concrete physical state of IxCC's 71-class verified RC allocator in a fixed region
`[base, limit)` anchored at `context`. -/
structure PhysState (nc : Bool) (cmax : Nat) (context base limit : Word) where
  heap : Heap nc
  addresses : AddressMap
  mem : X86.Memory
  external : Nat → Nat
  bump : Word
  slots : List Slot
  lists : Nat → List Word
  ready : Gen.AllocatorReady cmax heap addresses mem external context base bump limit slots lists
  idle : BoundaryIdle slots

/-- Single concrete allocator step on `PhysState` corresponding to IxCC's verified LIR operations:
- `alloc`: concrete `Gen.allocProgram L` reservation (`reserve_free` or `reserve_bump`) + slot publication;
- `reuse`: concrete in-place reuse (`Gen.inPlace_ready` via `Gen.relabelSlot`);
- `freeLeaf`: concrete single unique-leaf recycle (`Gen.freeLeaf_caller_complete_frame`);
- `release`: concrete multi-cell release (`Gen.AllocatorReady.release_caller_ready` / `Gen.freeDeep_caller_complete_frame`);
- `inc`: concrete reference-count increment (`Gen.AllocatorReady.increment_ready`) or immediate no-op. -/
inductive ConcreteStep {nc : Bool} {cmax : Nat} {context base limit : Word}
    (need : ClassProfile) :
    PhysState nc cmax context base limit → PhysState nc cmax context base limit → Prop where
  | alloc {s s' : PhysState nc cmax context base limit}
      (L : CellLayout) (cls clock loc : Nat) (cell : Word) (after : X86.Memory)
      (slotsRes : List Slot) :
      L.ok = true →
      L.cls? = some cls →
      cls ≤ cmax →
      liveClassCount s.slots cls + 1 ≤ need cls →
      Lir.eval (Gen.allocProgram L) clock [] s.mem context = .ok ([cell], after) →
      Gen.AllocatorReady cmax s.heap s.addresses after s.external context base s'.bump limit
        slotsRes s'.lists →
      ((∃ tail, s.lists cls = cell :: tail ∧ s'.bump = s.bump ∧
          slotsRes = Gen.reserveSlots cell s.slots ∧ s'.lists = Gen.popFree s.lists cls) ∨
       (s.lists cls = [] ∧ cell = s.bump ∧
          s'.bump = s.bump + UInt64.ofNat (classBytes cls) ∧
          slotsRes = Gen.bumpSlot s.bump cls :: s.slots ∧ s'.lists = s.lists)) →
      s'.slots = publishReservedSlot cell loc slotsRes →
      ConcreteStep need s s'
  | reuse {s s' : PhysState nc cmax context base limit}
      (oldLoc freshLoc cls : Nat) :
      validClass cls →
      0 < liveClassCount s.slots cls →
      s'.bump = s.bump →
      s'.lists = s.lists →
      s'.slots = s.slots.map (Gen.relabelSlot oldLoc freshLoc) →
      ConcreteStep need s s'
  | freeLeaf {s s' : PhysState nc cmax context base limit}
      (parent : Slot) (loc : Nat) :
      parent ∈ s.slots →
      parent.kind = .live loc →
      s'.bump = s.bump →
      s'.slots = Gen.recycleSlots parent.address s.slots →
      s'.lists = Gen.pushFree s.lists parent.cls parent.address →
      ConcreteStep need s s'
  | release {s s' : PhysState nc cmax context base limit} :
      s'.bump = s.bump →
      SlotClassConserved s.slots s'.slots →
      (∀ c, validClass c → liveClassCount s'.slots c ≤ liveClassCount s.slots c) →
      ConcreteStep need s s'
  | inc {s s' : PhysState nc cmax context base limit} :
      s'.bump = s.bump →
      s'.slots = s.slots →
      s'.lists = s.lists →
      ConcreteStep need s s'

/-- Multi-step concrete `AllocatorReady` execution trace respecting peak profile `need`. -/
inductive ConcreteTrace {nc : Bool} {cmax : Nat} {context base limit : Word}
    (need : ClassProfile) :
    PhysState nc cmax context base limit → PhysState nc cmax context base limit → Prop where
  | refl (s : PhysState nc cmax context base limit) :
      ConcreteTrace need s s
  | tail {s₀ s₁ s₂ : PhysState nc cmax context base limit} :
      ConcreteTrace need s₀ s₁ →
      ConcreteStep need s₁ s₂ →
      ConcreteTrace need s₀ s₂

end IxCC.Rt.Rc.SpaceBound
