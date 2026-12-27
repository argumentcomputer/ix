import IxOS.Types

/-!
# Unified OS Slab & Frozen/Exchange Arena Manager (`IxOS.Memory`)

Pure-Lean formal model of IxOS's single shared memory manager across all coexisting
Software-Isolated Processes (SIPs), solving cross-class and cross-SIP fragmentation
**without a tracing garbage collector**:

1. **Single OS Slab Pool (`MemPool.slabs`)**:
   - Every slab has a fixed, pairwise-disjoint address interval `[base, base + byteSize)`
     with zero `2^64` wraparound.
   - A slab is in one of six mutually exclusive ownership states (`SlabOwner`):
     - `.free`: available in the global OS pool for *any* SIP and *any* valid size class `1..71`;
     - `.sipPrivate owner cls`: exclusively writable by `owner` for size class `cls`
       (Perceus RC + FBIP runs lock-free inside `owner`'s `ctx`; when `usedCells = 0`,
       `releasePrivateSlab` returns the slab immediately to `.free`);
     - `.inTransit cid`: uniquely owned (`!`) exchange slab currently queued inside channel `cid`
       (non-writable by both sender and receiver until received);
     - `.frozenArena aid`: immutable read-only (`rc < 0`, `PF_R`) backing slab of arena `aid`;
     - `.netDma owner cls ring`: exclusively pinned for zero-race NIC TX/RX DMA under `ring`
       (non-writable by every CPU SIP while pinned);
     - `.gpuDma owner cls job`: slab pinned for exclusive zero-race CPU↔GPU DMA under `job`
       (non-writable by all CPU SIPs until unpinned by the unique GPU driver SIP).
2. **Frozen Immutable Arenas (`FrozenArena`)**:
   - Reference-counted by `ArenaRef` (`.sip sipId` handles held by live SIPs and
     `.inChannel cid` handles held by unread IPC messages in channel queues).
   - Zero-copy sharing across any number of SIPs and CPU cores with zero atomic RC writes
     inside cell headers (`rc := INT32_MIN`).
   - Dropping the final `ArenaRef` automatically reclaims every backing slab back to `.free`.
3. **Complete Teardown (`reclaimSip`)**:
   - When a SIP exits or is killed, all its `.sipPrivate` slabs return to `.free` and all
     its `.sip` arena references are dropped (reclaiming any arena whose ref list empties).
-/

set_option autoImplicit false

namespace IxOS

/-! ## Slab Ownership & Address Geometry -/

/-- Mutually exclusive ownership state of a physical slab in the shared address space. -/
inductive SlabOwner where
  /-- Available in the global OS slab pool for any SIP and any size class. -/
  | free
  /-- Private Perceus/FBIP slab exclusively writable by `owner` for size class `cls`. -/
  | sipPrivate (owner : SipId) (cls : Nat)
  /-- Exchange slab in flight inside typed channel `chan` (linear `!` transfer). -/
  | inTransit (chan : ChanId)
  /-- Immutable read-only backing slab (`rc < 0`, `PF_R`) of frozen arena `arena`. -/
  | frozenArena (arena : ArenaId)
  /-- Slab pinned for exclusive zero-race NIC TX/RX DMA under `ring`, originally owned by
  `owner` under size class `cls` (non-writable by every CPU SIP while DMA is active). -/
  | netDma (owner : SipId) (cls : Nat) (ring : NetRingId)
  /-- Slab pinned for exclusive GPU DMA transfer under `job` (originally owned by `owner`
  under size class `cls`). Non-writable by all CPU SIPs until unpinned by the GPU driver. -/
  | gpuDma (owner : SipId) (cls : Nat) (job : GpuJobId)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- A physical memory slab managed by the IxOS runtime. -/
structure Slab where
  id        : SlabId
  base      : UInt64
  byteSize  : Nat
  owner     : SlabOwner
  usedCells : Nat := 0
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Whether `sip` currently holds write permission on slab `s`. -/
def Slab.writableBy (s : Slab) (sip : SipId) : Bool :=
  match s.owner with
  | .sipPrivate o _ => o == sip
  | _ => false

/-- Two half-open byte intervals `[a, a + la)` and `[b, b + lb)` are disjoint. -/
def IntervalDisjoint (a la b lb : Nat) : Prop :=
  a + la ≤ b ∨ b + lb ≤ a

/-- A slab's address interval is non-empty and does not wrap `2^64`. -/
def Slab.RangeOk (s : Slab) : Prop :=
  0 < s.byteSize ∧ s.base.toNat + s.byteSize ≤ 2 ^ 64

/-- Two slabs occupy disjoint virtual address intervals. -/
def Slab.Disjoint (s₁ s₂ : Slab) : Prop :=
  IntervalDisjoint s₁.base.toNat s₁.byteSize s₂.base.toNat s₂.byteSize

/-! ## Frozen Immutable Arenas (`rc < 0`, `PF_R`) -/

/-- A reference keeping a `FrozenArena` alive: either a live SIP holding a handle,
or an unread `.frozen` message queued in a typed IPC channel. -/
inductive ArenaRef where
  | sip (id : SipId)
  | inChannel (cid : ChanId)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Read-only frozen immutable arena shared zero-copy across SIPs and cores. -/
structure FrozenArena where
  id       : ArenaId
  slabs    : List SlabId
  typeAddr : Digest
  refs     : List ArenaRef
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Remove the first occurrence of `x` from `xs` (multiset decrement). -/
def eraseFirst {α : Type} [BEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y == x then ys else y :: eraseFirst x ys

/-- Count occurrences of `x` in `xs`. -/
def countOf {α : Type} [BEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => (if y == x then 1 else 0) + countOf x ys

/-! ## Unified OS Memory Pool (`MemPool`) -/

/-- Global OS slab and frozen-arena manager shared across all running SIPs. -/
structure MemPool where
  slabs       : List Slab
  arenas      : List FrozenArena
  nextArenaId : Nat
  sipQuota    : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

namespace MemPool

/-- Construct an empty memory pool backed by `n` contiguous non-overlapping slabs of
`slabBytes` starting at `baseAddr`. -/
def mkUniform (baseAddr : UInt64) (slabBytes : Nat) (n : Nat) (sipQuota : Nat) : MemPool :=
  let slabs := (List.range n).map fun i =>
    { id := i
      base := baseAddr + UInt64.ofNat (i * slabBytes)
      byteSize := slabBytes
      owner := .free
      usedCells := 0 }
  { slabs := slabs, arenas := [], nextArenaId := 0, sipQuota := sipQuota }

/-- Look up a slab by `SlabId`. -/
def findSlab? (pool : MemPool) (sid : SlabId) : Option Slab :=
  pool.slabs.find? (fun s => s.id == sid)

/-- Look up a live frozen arena by `ArenaId`. -/
def findArena? (pool : MemPool) (aid : ArenaId) : Option FrozenArena :=
  pool.arenas.find? (fun a => a.id == aid)

/-- Count how many private slabs `sip` currently owns. -/
def privateSlabCount (pool : MemPool) (sip : SipId) : Nat :=
  (pool.slabs.filter fun s => s.writableBy sip).length

/-- Count how many slabs are currently `.free` in the global OS pool. -/
def freeSlabCount (pool : MemPool) : Nat :=
  (pool.slabs.filter fun s => s.owner == .free).length

/-- Update the single slab with `id == sid` in place (preserving list length and geometry). -/
def updateSlab (slabs : List Slab) (sid : SlabId) (f : Slab → Slab) : List Slab :=
  slabs.map fun s => if s.id == sid then f s else s

/-- Return every slab belonging to frozen arena `aid` back to `.free`. -/
def freeArenaSlabs (slabs : List Slab) (aid : ArenaId) : List Slab :=
  slabs.map fun s =>
    if s.owner == .frozenArena aid then { s with owner := .free, usedCells := 0 } else s

/-- Allocate a `.free` slab for `sip` and size class `cls` (`1..71`), respecting `sipQuota`. -/
def allocPrivateSlab (pool : MemPool) (sip : SipId) (cls : Nat) : Option (SlabId × MemPool) :=
  if !isValidSizeClass cls then none
  else if pool.privateSlabCount sip ≥ pool.sipQuota then none
  else
    match pool.slabs.find? (fun s => s.owner == .free) with
    | none => none
    | some freeSlab =>
      let slabs' := updateSlab pool.slabs freeSlab.id fun s =>
        { s with owner := .sipPrivate sip cls, usedCells := 0 }
      some (freeSlab.id, { pool with slabs := slabs' })

/-- Update the live cell count of a private slab owned by `sip` (modeled for `alloc`/`dec`). -/
def setSlabUsedCells (pool : MemPool) (sip : SipId) (sid : SlabId) (used : Nat) : Option MemPool :=
  match pool.findSlab? sid with
  | some s =>
    if s.writableBy sip then
      some { pool with slabs := updateSlab pool.slabs sid fun s => { s with usedCells := used } }
    else none
  | none => none

/-- Return an empty (`usedCells = 0`) private slab owned by `sip` back to the global `.free` pool,
where any other size class or any other SIP can immediately allocate it. -/
def releasePrivateSlab (pool : MemPool) (sip : SipId) (sid : SlabId) : Option MemPool :=
  match pool.findSlab? sid with
  | some s =>
    if s.writableBy sip && s.usedCells == 0 then
      let slabs' := updateSlab pool.slabs sid fun s => { s with owner := .free, usedCells := 0 }
      some { pool with slabs := slabs' }
    else none
  | none => none

/-- Seal a private slab owned by `sip` into a read-only `FrozenArena` (`rc < 0`, `PF_R`)
carrying canonical Ixon type address `typeAddr`. The caller starts as the sole holder. -/
def freezeSlabToArena (pool : MemPool) (sip : SipId) (sid : SlabId) (typeAddr : Digest) :
    Option (ArenaId × MemPool) :=
  match pool.findSlab? sid with
  | some s =>
    if s.writableBy sip then
      let aid := pool.nextArenaId
      let slabs' := updateSlab pool.slabs sid fun s => { s with owner := .frozenArena aid }
      let arena : FrozenArena :=
        { id := aid, slabs := [sid], typeAddr := typeAddr, refs := [.sip sip] }
      some (aid, { pool with
        slabs := slabs'
        arenas := arena :: pool.arenas
        nextArenaId := aid + 1 })
    else none
  | none => none

/-- Add an `ArenaRef` to an existing frozen arena `aid` (used on zero-copy `sendFrozen` /
`recvMsg`). -/
def addArenaRef (pool : MemPool) (aid : ArenaId) (ref : ArenaRef) : Option MemPool :=
  match pool.findArena? aid with
  | none => none
  | some _ =>
    let arenas' := pool.arenas.map fun a =>
      if a.id == aid then { a with refs := ref :: a.refs } else a
    some { pool with arenas := arenas' }

/-- Drop one `ArenaRef` from frozen arena `aid`. If `refs` becomes empty, removes `aid`
and immediately reclaims all backing slabs back to `.free`. -/
def releaseArenaRef (pool : MemPool) (aid : ArenaId) (ref : ArenaRef) : Option MemPool :=
  match pool.findArena? aid with
  | none => none
  | some arena =>
    if !arena.refs.contains ref then none
    else
      let refs' := eraseFirst ref arena.refs
      if refs'.isEmpty then
        let arenas' := pool.arenas.filter fun a => a.id != aid
        let slabs' := freeArenaSlabs pool.slabs aid
        some { pool with slabs := slabs', arenas := arenas' }
      else
        let arenas' := pool.arenas.map fun a =>
          if a.id == aid then { a with refs := eraseFirst ref a.refs } else a
        some { pool with arenas := arenas' }

/-- Transfer an `ArenaRef` atomically from `oldRef` to `newRef` (used when `recvMsg` moves
a `.frozen` message from `.inChannel cid` to `.sip receiver`, never dropping the ref count
to zero mid-transfer). -/
def moveArenaRef (pool : MemPool) (aid : ArenaId) (oldRef newRef : ArenaRef) : Option MemPool :=
  match pool.findArena? aid with
  | none => none
  | some arena =>
    if !arena.refs.contains oldRef then none
    else
      let arenas' := pool.arenas.map fun a =>
        if a.id == aid then { a with refs := newRef :: eraseFirst oldRef a.refs } else a
      some { pool with arenas := arenas' }

/-- Sender half of unique (`!`) zero-copy ownership transfer: detaches `sid` from `fromSip`
into `.inTransit cid`. Immediately revokes `fromSip`'s write permission. -/
def detachForChannel (pool : MemPool) (fromSip : SipId) (sid : SlabId) (cid : ChanId) :
    Option MemPool :=
  match pool.findSlab? sid with
  | some s =>
    if s.writableBy fromSip then
      let slabs' := updateSlab pool.slabs sid fun s => { s with owner := .inTransit cid }
      some { pool with slabs := slabs' }
    else none
  | none => none

/-- Receiver half of unique (`!`) zero-copy ownership transfer: attaches an `.inTransit cid`
slab exclusively to `toSip` under size class `cls`, enforcing `sipQuota`. -/
def attachFromChannel (pool : MemPool) (toSip : SipId) (sid : SlabId) (cid : ChanId) (cls : Nat) :
    Option MemPool :=
  if !isValidSizeClass cls then none
  else if pool.privateSlabCount toSip ≥ pool.sipQuota then none
  else
    match pool.findSlab? sid with
    | some s =>
      if s.owner == .inTransit cid then
        let slabs' := updateSlab pool.slabs sid fun s => { s with owner := .sipPrivate toSip cls }
        some { pool with slabs := slabs' }
      else none
    | none => none

/-- Direct zero-copy ownership transfer of a private slab `sid` from `fromSip` to `toSip`
under size class `cls` (used when passing an `.owned` argument directly at `spawnEntry`). -/
def transferPrivateSlab (pool : MemPool) (fromSip toSip : SipId) (sid : SlabId) (cls : Nat) :
    Option MemPool :=
  if !isValidSizeClass cls then none
  else if pool.privateSlabCount toSip ≥ pool.sipQuota then none
  else
    match pool.findSlab? sid with
    | some s =>
      if s.writableBy fromSip then
        let slabs' := updateSlab pool.slabs sid fun s => { s with owner := .sipPrivate toSip cls }
        some { pool with slabs := slabs' }
      else none
    | none => none

/-- Reclaim every `.inTransit cid` slab (used when channel `cid` closes with unread owned
messages) and drop every `.inChannel cid` arena reference for `cid`. -/
def reclaimChannel (pool : MemPool) (cid : ChanId) : MemPool :=
  let slabsAfterTransit := pool.slabs.map fun s =>
    if s.owner == .inTransit cid then { s with owner := .free, usedCells := 0 } else s
  let updatedArenas := pool.arenas.map fun a =>
    { a with refs := a.refs.filter fun r => r != .inChannel cid }
  let deadIds := (updatedArenas.filter fun a => a.refs.isEmpty).map (·.id)
  let liveArenas := updatedArenas.filter fun a => !a.refs.isEmpty
  let finalSlabs := slabsAfterTransit.map fun s =>
    match s.owner with
    | .frozenArena aid =>
      if deadIds.contains aid then { s with owner := .free, usedCells := 0 } else s
    | _ => s
  { pool with slabs := finalSlabs, arenas := liveArenas }

/-- Pin a private slab owned by `sip` for exclusive zero-race NIC TX/RX DMA under `ring`.
Immediately revokes CPU write permission (`Slab.writableBy` becomes `false`) while preserving
`owner`, `cls`, and `usedCells` so `unpinSlabFromNet` can restore exclusive ownership. -/
def pinSlabForNet (pool : MemPool) (sip : SipId) (sid : SlabId) (ring : NetRingId) :
    Option MemPool :=
  match pool.findSlab? sid with
  | some s =>
    match s.owner with
    | .sipPrivate owner cls =>
      if owner == sip then
        let slabs' := updateSlab pool.slabs sid fun s =>
          { s with owner := .netDma owner cls ring }
        some { pool with slabs := slabs' }
      else none
    | _ => none
  | none => none

/-- Unpin a `.netDma` slab from NIC ring `ring`: if `ownerLive = true`, restores exclusive
`.sipPrivate owner cls` ownership (preserving `usedCells`); otherwise reclaims the slab to
`.free` (`usedCells := 0`). Fails closed (`none`) on unknown slab, non-DMA state, or ring
mismatch. -/
def unpinSlabFromNet (pool : MemPool) (sid : SlabId) (ring : NetRingId) (ownerLive : Bool) :
    Option (SipId × MemPool) :=
  match pool.findSlab? sid with
  | some s =>
    match s.owner with
    | .netDma owner cls ring' =>
      if ring' == ring then
        let slabs' := updateSlab pool.slabs sid fun s =>
          if ownerLive then { s with owner := .sipPrivate owner cls }
          else { s with owner := .free, usedCells := 0 }
        some (owner, { pool with slabs := slabs' })
      else none
    | _ => none
  | none => none

/-- Reclaim all `.netDma` slabs when the network driver SIP exits or is killed:
slabs whose original `owner` is still live (`isLive owner = true`) are restored to
`.sipPrivate owner cls` (preserving `usedCells`); slabs whose original owner is dead are
returned to `.free` (`usedCells := 0`). All other slabs are left unchanged. -/
def reclaimNetDma (pool : MemPool) (isLive : SipId → Bool) : MemPool :=
  let slabs' := pool.slabs.map fun s =>
    match s.owner with
    | .netDma owner cls _ =>
      if isLive owner then { s with owner := .sipPrivate owner cls }
      else { s with owner := .free, usedCells := 0 }
    | _ => s
  { pool with slabs := slabs' }

/-- Pin a private slab owned by `sip` for exclusive GPU DMA transfer under `job`.
Checks `s.owner = .sipPrivate owner cls` with `owner == sip`, transitions the slab to
`.gpuDma owner cls job` (preserving `usedCells` and revoking CPU write permission),
and fails closed (`none`) otherwise. -/
def pinSlabForGpu (pool : MemPool) (sip : SipId) (sid : SlabId) (job : GpuJobId) :
    Option MemPool :=
  match pool.findSlab? sid with
  | some s =>
    match s.owner with
    | .sipPrivate owner cls =>
      if owner == sip then
        let slabs' := updateSlab pool.slabs sid fun s =>
          { s with owner := .gpuDma owner cls job }
        some { pool with slabs := slabs' }
      else none
    | _ => none
  | none => none

/-- Unpin a `.gpuDma owner cls job` slab after GPU DMA completion.
Checks `s.owner = .gpuDma owner cls job'` with `job' == job`; restores `.sipPrivate owner cls`
(preserving `usedCells`) if `ownerLive = true`, or reclaims directly to `.free`
(`usedCells := 0`) if `ownerLive = false` (owning SIP exited or was killed during DMA).
Returns `some (owner, pool')`, or fails closed (`none`) otherwise. -/
def unpinSlabFromGpu (pool : MemPool) (sid : SlabId) (job : GpuJobId) (ownerLive : Bool) :
    Option (SipId × MemPool) :=
  match pool.findSlab? sid with
  | some s =>
    match s.owner with
    | .gpuDma owner cls job' =>
      if job' == job then
        let slabs' := updateSlab pool.slabs sid fun s =>
          if ownerLive then { s with owner := .sipPrivate owner cls }
          else { s with owner := .free, usedCells := 0 }
        some (owner, { pool with slabs := slabs' })
      else none
    | _ => none
  | none => none

/-- Reclaim every `.gpuDma` slab back to `.free` with `usedCells := 0` (used when the unique
GPU driver SIP holding `gpuHolder` exits or is killed and hardware DMA queues are reset).
All non-DMA slabs and all frozen arenas remain untouched. -/
def reclaimAllGpuDma (pool : MemPool) : MemPool :=
  let slabs' := pool.slabs.map fun s =>
    match s.owner with
    | .gpuDma _ _ _ => { s with owner := .free, usedCells := 0 }
    | _ => s
  { pool with slabs := slabs' }

/-- Complete teardown reclamation when `sip` exits or is killed:
1. Returns every `.sipPrivate sip _` slab immediately to `.free`;
2. Removes every `.sip sip` reference from every `FrozenArena`;
3. Reclaims all backing slabs of any `FrozenArena` whose `refs` become empty.

**Zero-DMA-UAF design:** slabs pinned in `.netDma sip _ _` or `.gpuDma sip _ _` are
intentionally NOT freed here (`s.writableBy sip = false`), preventing a NIC or GPU DMA
engine from writing into a recycled physical slab after the owning SIP dies. Such slabs
remain non-writable by all CPUs until the driver unpins them with `ownerLive = false`
(reclaiming them to `.free`), or until the driver itself terminates and reclaims all DMA slabs. -/
def reclaimSip (pool : MemPool) (sip : SipId) : MemPool :=
  let slabsAfterPrivate := pool.slabs.map fun s =>
    if s.writableBy sip then { s with owner := .free, usedCells := 0 } else s
  let updatedArenas := pool.arenas.map fun a =>
    { a with refs := a.refs.filter fun r => r != .sip sip }
  let deadIds := (updatedArenas.filter fun a => a.refs.isEmpty).map (·.id)
  let liveArenas := updatedArenas.filter fun a => !a.refs.isEmpty
  let finalSlabs := slabsAfterPrivate.map fun s =>
    match s.owner with
    | .frozenArena aid =>
      if deadIds.contains aid then { s with owner := .free, usedCells := 0 } else s
    | _ => s
  { pool with slabs := finalSlabs, arenas := liveArenas }

/-! ## Structural & Isolation Invariants -/

/-- Slab table geometry invariant: unique IDs, valid non-wrapping address ranges, and
pairwise disjoint address intervals across the entire shared address space. -/
structure SlabsGeometryOk (slabs : List Slab) : Prop where
  idsNodup : (slabs.map (·.id)).Nodup
  rangesOk : ∀ s ∈ slabs, s.RangeOk
  disjoint : ∀ (i j : Nat) (hi : i < slabs.length) (hj : j < slabs.length),
    i ≠ j → slabs[i].Disjoint slabs[j]

/-- Well-formedness of the unified OS memory pool:
1. All physical slabs have unique IDs and pairwise disjoint non-wrapping address intervals;
2. Every private, `.netDma`-pinned, and `.gpuDma`-pinned slab carries a valid size class `1..71`;
3. Live frozen arenas have unique IDs `< nextArenaId` and non-empty `refs`;
4. Exact bidirectional slab↔arena consistency: a slab is `.frozenArena aid` iff `aid` is a
   live arena listing that slab's ID (guaranteeing no frozen slab is writable and no two
   arenas alias a slab). -/
structure WellFormed (pool : MemPool) : Prop where
  geom : SlabsGeometryOk pool.slabs
  validPrivateCls : ∀ s ∈ pool.slabs, ∀ o cls, s.owner = .sipPrivate o cls →
    isValidSizeClass cls = true
  validNetDmaCls : ∀ s ∈ pool.slabs, ∀ o cls r, s.owner = .netDma o cls r →
    isValidSizeClass cls = true
  validGpuDmaClass : ∀ s ∈ pool.slabs, ∀ sip cls job, s.owner = .gpuDma sip cls job →
    isValidSizeClass cls = true
  arenaIdsNodup : (pool.arenas.map (·.id)).Nodup
  arenaIdsLt : ∀ a ∈ pool.arenas, a.id < pool.nextArenaId
  arenasLive : ∀ a ∈ pool.arenas, a.refs ≠ []
  slabToArena : ∀ s ∈ pool.slabs, ∀ aid, s.owner = .frozenArena aid →
    ∃ a ∈ pool.arenas, a.id = aid ∧ s.id ∈ a.slabs
  arenaToSlab : ∀ a ∈ pool.arenas, ∀ sid ∈ a.slabs,
    ∃ s ∈ pool.slabs, s.id = sid ∧ s.owner = .frozenArena a.id

/-- **Exclusive Write Ownership (structural consequence of `SlabOwner`)**:
no slab can ever be writable by two distinct SIPs simultaneously. -/
theorem Slab.exclusive_write {s : Slab} {sip₁ sip₂ : SipId}
    (h₁ : s.writableBy sip₁ = true) (h₂ : s.writableBy sip₂ = true) :
    sip₁ = sip₂ := by
  unfold Slab.writableBy at h₁ h₂
  cases h : s.owner with
  | sipPrivate o cls =>
    rw [h] at h₁ h₂
    simp only [beq_iff_eq] at h₁ h₂
    exact h₁.symm.trans h₂
  | free | inTransit _ | frozenArena _ | netDma _ _ _ | gpuDma _ _ _ =>
    rw [h] at h₁; cases h₁

/-- A frozen arena slab is strictly read-only: non-writable by every SIP. -/
theorem Slab.frozen_not_writable {s : Slab} {aid : ArenaId}
    (h : s.owner = .frozenArena aid) (sip : SipId) :
    s.writableBy sip = false := by
  simp [Slab.writableBy, h]

/-- An in-transit exchange slab is non-writable by every SIP until received. -/
theorem Slab.inTransit_not_writable {s : Slab} {cid : ChanId}
    (h : s.owner = .inTransit cid) (sip : SipId) :
    s.writableBy sip = false := by
  simp [Slab.writableBy, h]

/-- A slab pinned for NIC TX/RX DMA is non-writable by every CPU SIP until unpinned. -/
theorem Slab.netDma_not_writable {s : Slab} {owner : SipId} {cls : Nat} {ring : NetRingId}
    (h : s.owner = .netDma owner cls ring) (sip : SipId) :
    s.writableBy sip = false := by
  simp [Slab.writableBy, h]

/-- A GPU-DMA-pinned slab is non-writable by every CPU SIP until unpinned by the GPU driver. -/
theorem Slab.gpuDma_not_writable {s : Slab} {o : SipId} {cls : Nat} {job : GpuJobId}
    (h : s.owner = .gpuDma o cls job) (sip : SipId) :
    s.writableBy sip = false := by
  simp [Slab.writableBy, h]

end MemPool

end IxOS
