import IxOS.Types
import IxOS.GpuIR

/-!
# Vendor-Agnostic GPU Command Queue, Buffer Residency & Timeline Fence Model (`IxOS.GpuQueue`)

Pure-`Init` formal state machine modeling the IxOS GPU compute command queue, buffer residency
and in-flight pin counting, capability-attenuated sub-contexts, and monotonic timeline fences:

- **Contexts (`GpuCtx`)**: capability-scoped execution and VRAM quota domains with 3 flag bits
  matching `IxOS.Gpu` (`bit 0 = compute (1)`, `bit 1 = alloc (2)`, `bit 2 = mint (4)`).
  Sub-contexts minted via `mintSubCtx` strictly attenuate quota and permission flags
  (`flagsSubset child.flags parent.flags = true`).
- **Buffers (`GpuBuf`)**: context-owned device allocations carrying `readOnly` protection and
  an exact `pinnedCount` tracking how many in-flight command references across currently
  `.pending` timeline fences retain the buffer. In-flight buffers (`pinnedCount > 0`) cannot be
  freed, eliminating GPU VRAM use-after-free.
- **Programs (`GpuProg`)**: context-owned `"IXGP"` v1 compute kernels admitted strictly after
  passing `IxOS.GpuIR.validateKernel`.
- **Command Batches (`GpuCmd`) & Monotonic Timeline Fences (`TimelineFence`)**: atomic batch
  validation (ownership, bounds, read-only enforcement, kernel binding checks), multi-reference
  buffer pinning, strictly monotonic `timelineSeq` assignment, and deferred reclamation of
  revoked contexts' buffers upon `retireFence`.
- **Structural Invariant (`GpuQueueState.WellFormed`)**: unique bounded IDs, exact per-context
  VRAM quota conservation, kernel static validity, monotonic timeline fence bounds, and exact
  in-flight buffer pin accounting.
-/

set_option autoImplicit false

namespace IxOS.GpuQueue

/-! ## 1. Identifiers & Context Capability Flags -/

/-- Unique identifier of a GPU execution and quota context (`0` = root context). -/
abbrev GpuCtxId := Nat

/-- Unique identifier of a statically validated GPU compute program. -/
abbrev GpuProgId := Nat

/-- Unique identifier of a GPU timeline fence associated with a submitted command batch. -/
abbrev GpuFenceId := Nat

/-- Context permission bit 0: allow `createProg` / `submitBatch` compute execution
(matches `IXOS_GPU_CTX_COMPUTE` in `IxOS/tender/ixos_gpu_abi.h` and `gpu_driver_sip.c`). -/
def ctxFlagCompute : Nat := 1

/-- Context permission bit 1: allow `allocBuf` / `freeBuf` VRAM management
(matches `IXOS_GPU_CTX_ALLOC` in `IxOS/tender/ixos_gpu_abi.h` and `gpu_driver_sip.c`). -/
def ctxFlagAlloc : Nat := 2

/-- Context permission bit 2: allow `mintSubCtx` child context creation. -/
def ctxFlagMint : Nat := 4

/-- Full root context capability mask (`compute | alloc | mint = 7`). -/
def ctxFlagsAll : Nat := 7

/-- Returns `true` iff bit 0 (compute) is set in `flags`. -/
def hasComputeFlag (flags : Nat) : Bool :=
  (flags % 2) == 1

/-- Returns `true` iff bit 1 (alloc) is set in `flags`. -/
def hasAllocFlag (flags : Nat) : Bool :=
  ((flags / 2) % 2) == 1

/-- Returns `true` iff bit 2 (mint) is set in `flags`. -/
def hasMintFlag (flags : Nat) : Bool :=
  ((flags / 4) % 2) == 1

/-- Monotonic capability flag attenuation check: returns `true` iff every bit set in `sub`
is also set in `sup` (equivalently `(sub &&& sup) == sub`, forbidding any bit escalation). -/
def flagsSubset (sub sup : Nat) : Bool :=
  (sub &&& sup) == sub

/-! ## 2. Core State Machine Data Types -/

/-- A GPU execution and memory-quota context. -/
structure GpuCtx where
  id         : GpuCtxId
  parent     : Option GpuCtxId := none
  quotaBytes : Nat
  usedBytes  : Nat
  flags      : Nat
  active     : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- A context-owned GPU device buffer allocation with in-flight batch pin tracking. -/
structure GpuBuf where
  id          : GpuBufId
  owner       : GpuCtxId
  sizeBytes   : Nat
  readOnly    : Bool
  pinnedCount : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- A context-owned GPU compute program carrying a statically validated `"IXGP"` v1 kernel. -/
structure GpuProg where
  id     : GpuProgId
  owner  : GpuCtxId
  kernel : IxOS.GpuIR.GpuKernel
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Vendor-agnostic GPU command recorded inside a submitted batch. -/
inductive GpuCmd where
  | copyBuf  (src dst : GpuBufId) (srcOff dstOff len : Nat)
  | fillBuf  (dst : GpuBufId) (off len : Nat) (word32 : UInt32)
  | dispatch (prog : GpuProgId) (gridX : Nat) (bindings : List GpuBufId)
  | barrier
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Lifecycle state of a GPU timeline fence. -/
inductive FenceState where
  | pending
  | signaled
  | faulted
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- A timeline fence tracking one submitted command batch and the exact multiset of
buffer IDs pinned while the batch remains `.pending`. -/
structure TimelineFence where
  id         : GpuFenceId
  owner      : GpuCtxId
  seqVal     : Nat
  state      : FenceState
  pinnedBufs : List GpuBufId
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Global GPU command queue, buffer residency, program table, and timeline fence state. -/
structure GpuQueueState where
  ctxs        : List GpuCtx
  bufs        : List GpuBuf
  progs       : List GpuProg
  fences      : List TimelineFence
  nextCtxId   : Nat
  nextBufId   : Nat
  nextProgId  : Nat
  nextFenceId : Nat
  timelineSeq : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Initialize the GPU queue with root context `0` (`quotaBytes := rootQuota`, `flags := 7`,
`active := true`) and empty buffer, program, and fence tables. -/
def GpuQueueState.init (rootQuota : Nat) : GpuQueueState :=
  { ctxs        := [{ id := 0
                      parent := none
                      quotaBytes := rootQuota
                      usedBytes := 0
                      flags := ctxFlagsAll
                      active := true }]
    bufs        := []
    progs       := []
    fences      := []
    nextCtxId   := 1
    nextBufId   := 0
    nextProgId  := 0
    nextFenceId := 0
    timelineSeq := 0 }

/-- Request accepted by `GpuQueueState.step`. -/
inductive GpuQueueReq where
  | allocBuf    (ctx : GpuCtxId) (sizeBytes : Nat) (readOnly : Bool)
  | freeBuf     (ctx : GpuCtxId) (bufId : GpuBufId)
  | createProg  (ctx : GpuCtxId) (kernel : IxOS.GpuIR.GpuKernel)
  | submitBatch (ctx : GpuCtxId) (cmds : List GpuCmd)
  | retireFence (fenceId : GpuFenceId) (ok : Bool)
  | mintSubCtx  (parent : GpuCtxId) (quotaBytes : Nat) (flags : Nat)
  | revokeCtx   (ctx : GpuCtxId)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Response returned by `GpuQueueState.step`. -/
inductive GpuQueueResp where
  | okBuf    (id : GpuBufId)
  | okProg   (id : GpuProgId)
  | okFence  (id : GpuFenceId) (seqVal : Nat)
  | okCtx    (id : GpuCtxId)
  | ok
  | rejected (reason : String)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-! ## 3. Lookup, Accounting & Command Validation Helpers -/

/-- Look up a context by ID. -/
def GpuQueueState.findCtx? (st : GpuQueueState) (cid : GpuCtxId) : Option GpuCtx :=
  st.ctxs.find? (fun c => c.id == cid)

/-- Look up a buffer by ID. -/
def GpuQueueState.findBuf? (st : GpuQueueState) (bid : GpuBufId) : Option GpuBuf :=
  st.bufs.find? (fun b => b.id == bid)

/-- Look up a validated program by ID. -/
def GpuQueueState.findProg? (st : GpuQueueState) (pid : GpuProgId) : Option GpuProg :=
  st.progs.find? (fun p => p.id == pid)

/-- Look up a timeline fence by ID. -/
def GpuQueueState.findFence? (st : GpuQueueState) (fid : GpuFenceId) : Option TimelineFence :=
  st.fences.find? (fun f => f.id == fid)

/-- Returns `true` iff context `cid` exists in `ctxs` and is currently `active`. -/
def ctxActive (ctxs : List GpuCtx) (cid : GpuCtxId) : Bool :=
  match ctxs.find? (fun c => c.id == cid) with
  | none => false
  | some c => c.active

/-- Exact total byte footprint of all buffers in `bufs` owned by context `cid`. -/
def ctxUsedBytes (bufs : List GpuBuf) (cid : GpuCtxId) : Nat :=
  (bufs.filter (fun b => b.owner == cid)).foldl (fun acc b => acc + b.sizeBytes) 0

/-- Total VRAM quota budget summed across all contexts in `ctxs`. -/
def totalQuotaBytes (ctxs : List GpuCtx) : Nat :=
  ctxs.foldl (fun acc c => acc + c.quotaBytes) 0

/-- Total VRAM bytes currently allocated across all contexts in `ctxs`. -/
def totalUsedBytes (ctxs : List GpuCtx) : Nat :=
  ctxs.foldl (fun acc c => acc + c.usedBytes) 0

/-- Count occurrences of buffer ID `bid` in `ids`. -/
def countBufId (bid : GpuBufId) : List GpuBufId → Nat
  | [] => 0
  | x :: xs => (if x == bid then 1 else 0) + countBufId bid xs

/-- Total number of in-flight references to `bid` across all `.pending` fences in `fences`. -/
def pendingPinCount (fences : List TimelineFence) (bid : GpuBufId) : Nat :=
  match fences with
  | [] => 0
  | f :: rest =>
    (if f.state == .pending then countBufId bid f.pinnedBufs else 0) +
      pendingPinCount rest bid

/-- Update the context matching `cid` in place via `f`. -/
def updateCtx (ctxs : List GpuCtx) (cid : GpuCtxId) (f : GpuCtx → GpuCtx) : List GpuCtx :=
  ctxs.map (fun c => if c.id == cid then f c else c)

/-- Transition the fence matching `fid` to `newState` in place. -/
def updateFenceState (fences : List TimelineFence) (fid : GpuFenceId)
    (newState : FenceState) : List TimelineFence :=
  fences.map (fun f => if f.id == fid then { f with state := newState } else f)

/-- Buffer IDs referenced by a single command (preserving multiplicity for exact pin accounting). -/
def cmdPinnedBufs : GpuCmd → List GpuBufId
  | .copyBuf src dst _ _ _ => [src, dst]
  | .fillBuf dst _ _ _     => [dst]
  | .dispatch _ _ bindings => bindings
  | .barrier               => []

/-- All buffer IDs referenced by a command batch (preserving multiplicity). -/
def batchPinnedBufs (cmds : List GpuCmd) : List GpuBufId :=
  cmds.flatMap cmdPinnedBufs

/-- Increment `pinnedCount` on every buffer by its reference multiplicity in `ids`. -/
def pinBufs (bufs : List GpuBuf) (ids : List GpuBufId) : List GpuBuf :=
  bufs.map (fun b => { b with pinnedCount := b.pinnedCount + countBufId b.id ids })

/-- Decrement `pinnedCount` on every buffer by its reference multiplicity in `ids`. -/
def unpinBufs (bufs : List GpuBuf) (ids : List GpuBufId) : List GpuBuf :=
  bufs.map (fun b => { b with pinnedCount := b.pinnedCount - countBufId b.id ids })

/-- Validate dispatch buffer bindings starting at slot `idx`: every binding must exist, be
owned by `ctx`, and be writable (`!readOnly`) whenever `rwMask` marks slot `idx` read-write. -/
def validateBindingsAux (st : GpuQueueState) (ctx : GpuCtxId) (rwMask : UInt32)
    (idx : Nat) : List GpuBufId → Bool
  | [] => true
  | bid :: rest =>
    match st.findBuf? bid with
    | none => false
    | some b =>
      (b.owner == ctx) &&
      (!(IxOS.GpuIR.bindingIsRw rwMask (UInt8.ofNat idx)) || !b.readOnly) &&
      validateBindingsAux st ctx rwMask (idx + 1) rest

/-- Validate a single command submitted by context `ctx` against ownership, bounds, read-only,
and validated-kernel binding constraints. -/
def validateCmd (st : GpuQueueState) (ctx : GpuCtxId) (cmd : GpuCmd) : Bool :=
  match cmd with
  | .copyBuf src dst srcOff dstOff len =>
    match st.findBuf? src, st.findBuf? dst with
    | some s, some d =>
      (s.owner == ctx) && (d.owner == ctx) && (!d.readOnly) &&
      decide (srcOff + len ≤ s.sizeBytes) && decide (dstOff + len ≤ d.sizeBytes)
    | _, _ => false
  | .fillBuf dst off len _ =>
    match st.findBuf? dst with
    | some d =>
      (d.owner == ctx) && (!d.readOnly) && decide (off + len ≤ d.sizeBytes)
    | none => false
  | .dispatch progId gridX bindings =>
    match st.findProg? progId with
    | some p =>
      (p.owner == ctx) && decide (0 < gridX) &&
      (bindings.length == p.kernel.numBindings.toNat) &&
      validateBindingsAux st ctx p.kernel.bindingRwMask 0 bindings
    | none => false
  | .barrier => true

/-! ## 4. Total Fail-Closed Transition Function (`GpuQueueState.step`) -/

/-- Execute one GPU queue request with strict fail-closed validation: any rejected request
leaves `st` completely unchanged. -/
def GpuQueueState.step (st : GpuQueueState) (req : GpuQueueReq) : GpuQueueState × GpuQueueResp :=
  match req with
  | .allocBuf ctx sizeBytes readOnly =>
    match st.findCtx? ctx with
    | none => (st, .rejected "unknown context")
    | some c =>
      if !c.active then
        (st, .rejected "context inactive")
      else if !hasAllocFlag c.flags then
        (st, .rejected "missing alloc flag")
      else if sizeBytes == 0 then
        (st, .rejected "zero buffer size")
      else if ¬(c.usedBytes + sizeBytes ≤ c.quotaBytes) then
        (st, .rejected "context quota exceeded")
      else
        let bid := st.nextBufId
        let newBuf : GpuBuf :=
          { id := bid
            owner := ctx
            sizeBytes := sizeBytes
            readOnly := readOnly
            pinnedCount := 0 }
        let ctxs' := updateCtx st.ctxs ctx (fun x => { x with usedBytes := x.usedBytes + sizeBytes })
        let st' :=
          { st with
            ctxs := ctxs'
            bufs := newBuf :: st.bufs
            nextBufId := st.nextBufId + 1 }
        (st', .okBuf bid)

  | .freeBuf ctx bufId =>
    match st.findCtx? ctx with
    | none => (st, .rejected "unknown context")
    | some c =>
      if !c.active then
        (st, .rejected "context inactive")
      else if !hasAllocFlag c.flags then
        (st, .rejected "missing alloc flag")
      else
        match st.findBuf? bufId with
        | none => (st, .rejected "unknown buffer")
        | some b =>
          if b.owner != ctx then
            (st, .rejected "buffer not owned by context")
          else if b.pinnedCount != 0 then
            (st, .rejected "buffer pinned by in-flight batch")
          else
            let bufs' := st.bufs.filter (fun x => x.id != bufId)
            let ctxs' := updateCtx st.ctxs ctx (fun x => { x with usedBytes := x.usedBytes - b.sizeBytes })
            let st' := { st with ctxs := ctxs', bufs := bufs' }
            (st', .ok)

  | .createProg ctx kernel =>
    match st.findCtx? ctx with
    | none => (st, .rejected "unknown context")
    | some c =>
      if !c.active then
        (st, .rejected "context inactive")
      else if !hasComputeFlag c.flags then
        (st, .rejected "missing compute flag")
      else if !IxOS.GpuIR.validateKernel kernel then
        (st, .rejected "invalid GPU kernel")
      else
        let pid := st.nextProgId
        let newProg : GpuProg := { id := pid, owner := ctx, kernel := kernel }
        let st' :=
          { st with
            progs := newProg :: st.progs
            nextProgId := st.nextProgId + 1 }
        (st', .okProg pid)

  | .submitBatch ctx cmds =>
    match st.findCtx? ctx with
    | none => (st, .rejected "unknown context")
    | some c =>
      if !c.active then
        (st, .rejected "context inactive")
      else if !hasComputeFlag c.flags then
        (st, .rejected "missing compute flag")
      else if cmds.isEmpty then
        (st, .rejected "empty command batch")
      else if !cmds.all (validateCmd st ctx) then
        (st, .rejected "invalid command in batch")
      else
        let pinned := batchPinnedBufs cmds
        let bufs' := pinBufs st.bufs pinned
        let seq' := st.timelineSeq + 1
        let fid := st.nextFenceId
        let newFence : TimelineFence :=
          { id := fid
            owner := ctx
            seqVal := seq'
            state := .pending
            pinnedBufs := pinned }
        let st' :=
          { st with
            bufs := bufs'
            fences := newFence :: st.fences
            nextFenceId := st.nextFenceId + 1
            timelineSeq := seq' }
        (st', .okFence fid seq')

  | .retireFence fenceId ok =>
    match st.findFence? fenceId with
    | none => (st, .rejected "unknown fence")
    | some f =>
      if f.state != .pending then
        (st, .rejected "fence not pending")
      else
        let newState : FenceState := if ok then .signaled else .faulted
        let fences' := updateFenceState st.fences fenceId newState
        let bufsUnpinned := unpinBufs st.bufs f.pinnedBufs
        let bufs' := bufsUnpinned.filter (fun b => ctxActive st.ctxs b.owner || b.pinnedCount != 0)
        let ctxs' := st.ctxs.map (fun c => { c with usedBytes := ctxUsedBytes bufs' c.id })
        let st' := { st with ctxs := ctxs', bufs := bufs', fences := fences' }
        (st', .ok)

  | .mintSubCtx parent quotaBytes flags =>
    match st.findCtx? parent with
    | none => (st, .rejected "unknown parent context")
    | some p =>
      if !p.active then
        (st, .rejected "parent context inactive")
      else if !hasMintFlag p.flags then
        (st, .rejected "missing mint flag")
      else if quotaBytes == 0 then
        (st, .rejected "zero sub-context quota")
      else if ¬(p.usedBytes + quotaBytes ≤ p.quotaBytes) then
        (st, .rejected "sub-context quota exceeds parent remaining quota")
      else if !flagsSubset flags p.flags then
        (st, .rejected "sub-context flag amplification refused")
      else
        let cid := st.nextCtxId
        let child : GpuCtx :=
          { id := cid
            parent := some parent
            quotaBytes := quotaBytes
            usedBytes := 0
            flags := flags
            active := true }
        let ctxsParent := updateCtx st.ctxs parent (fun x =>
          { x with quotaBytes := x.quotaBytes - quotaBytes })
        let st' :=
          { st with
            ctxs := child :: ctxsParent
            nextCtxId := st.nextCtxId + 1 }
        (st', .okCtx cid)

  | .revokeCtx ctx =>
    match st.findCtx? ctx with
    | none => (st, .rejected "unknown context")
    | some c =>
      if !c.active then
        (st, .rejected "context already inactive")
      else
        let bufs' := st.bufs.filter (fun b => !(b.owner == ctx && b.pinnedCount == 0))
        let remUsed := ctxUsedBytes bufs' ctx
        let ctxs' :=
          match c.parent with
          | some pid =>
            if pid != ctx && (st.findCtx? pid).isSome && decide (remUsed ≤ c.quotaBytes) then
              let returned := c.quotaBytes - remUsed
              let ctxs1 := updateCtx st.ctxs ctx (fun x =>
                { x with active := false, usedBytes := remUsed, quotaBytes := remUsed })
              updateCtx ctxs1 pid (fun x =>
                { x with quotaBytes := x.quotaBytes + returned })
            else
              updateCtx st.ctxs ctx (fun x =>
                { x with active := false, usedBytes := remUsed })
          | none =>
            updateCtx st.ctxs ctx (fun x =>
              { x with active := false, usedBytes := remUsed })
        let st' := { st with ctxs := ctxs', bufs := bufs' }
        (st', .ok)

/-! ## 5. Structural Invariant (`GpuQueueState.WellFormed`) -/

/-- Structural well-formedness invariant preserved by `GpuQueueState.init` and every
`GpuQueueState.step`:
- Unique bounded IDs for contexts, buffers, programs, and timeline fences;
- All buffer owners are `< nextCtxId` and all fence-pinned buffer IDs are `< nextBufId`;
- Exact per-context VRAM quota conservation (`usedBytes ≤ quotaBytes` and equals the exact
  byte sum of live buffers owned by that context);
- Every admitted program holds a statically validated `"IXGP"` v1 kernel;
- Every timeline fence sequence number is bounded by `timelineSeq`;
- Every live buffer's `pinnedCount` equals the exact count of references to it across all
  currently `.pending` timeline fences. -/
structure GpuQueueState.WellFormed (st : GpuQueueState) : Prop where
  ctxsNodup      : (st.ctxs.map (·.id)).Nodup
  ctxsIdLt       : ∀ c ∈ st.ctxs, c.id < st.nextCtxId
  bufsNodup      : (st.bufs.map (·.id)).Nodup
  bufsIdLt       : ∀ b ∈ st.bufs, b.id < st.nextBufId
  bufOwnersLt    : ∀ b ∈ st.bufs, b.owner < st.nextCtxId
  progsNodup     : (st.progs.map (·.id)).Nodup
  progsIdLt      : ∀ p ∈ st.progs, p.id < st.nextProgId
  fencesNodup    : (st.fences.map (·.id)).Nodup
  fencesIdLt     : ∀ f ∈ st.fences, f.id < st.nextFenceId
  fencesPinnedLt : ∀ f ∈ st.fences, ∀ bid ∈ f.pinnedBufs, bid < st.nextBufId
  ctxQuotaBound  : ∀ c ∈ st.ctxs, c.usedBytes ≤ c.quotaBytes
  ctxQuotaExact  : ∀ c ∈ st.ctxs, c.usedBytes = ctxUsedBytes st.bufs c.id
  progsValid     : ∀ p ∈ st.progs, IxOS.GpuIR.validateKernel p.kernel = true
  fencesSeqLe    : ∀ f ∈ st.fences, f.seqVal ≤ st.timelineSeq
  bufPinsExact   : ∀ b ∈ st.bufs, b.pinnedCount = pendingPinCount st.fences b.id

end IxOS.GpuQueue
