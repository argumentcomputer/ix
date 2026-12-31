import IxOS.Types
import IxOS.Memory
import IxOS.Ipc
import IxOS.Scheduler
import IxOS.ResourceCap

/-!
# IxOS Living-Runtime Monitor State Machine (`IxOS.Monitor`)

Pure, total, universe-0 (`Type 0`, `Init`-only) state machine of the **IxOS Monitor**
(`step : MonitorState → MonitorReq → MonitorState × MonitorResp`), designed to be compiled
directly by `IxCC` (`IxOS-2`) and driven by a tiny swappable platform tender (Linux `mmap` /
`mprotect` / `clone` / `futex` / `epoll` in Stage 1; bare-metal Ring-0 tender in Stage 3).

Coordinates all four living-runtime subsystems under one master invariant (`WellFormed`):
1. **Ring-0 code admission & `elfHash` deduplication** (`admitCode`): refuses any module
   with `ring0Admitted = false` or `textSize = 0`; shares one `.text` mapping across all
   SIP instances running the same `elfHash`.
2. **Unified OS slab & arena allocator** (`allocSlab`, `freeSlab`, `freezeSlab`, `dropArena`):
   eliminates cross-class and cross-SIP fragmentation without a tracing GC.
3. **Content-addressed zero-copy typed IPC** (`openChannel`, `sendFrozen`, `sendOwned`,
   `recvMsg`, `closeChannel`): checks 256-bit Ixon type addresses `a_T` on every send,
   supporting both zero-copy shared frozen arenas (`rc < 0`, `PF_R`) and zero-copy unique
   (`!`) exchange-slab ownership transfers.
4. **Cooperative M:N fuel-metered scheduling & isolated teardown** (`spawnSip`, `dispatch`,
   `yieldFuel`, `exitSip`, `killSip`): enforces round-robin fairness via compiler fuel
   safepoints and reclaims 100% of a terminated SIP's private slabs, channel-in-flight
   exchange slabs, and arena references without disturbing any peer SIP.
-/

set_option autoImplicit false

namespace IxOS

/-! ## Monitor State, Requests & Responses -/

/-- Complete state of the living IxOS runtime monitor. -/
structure MonitorState where
  codeModules   : List CodeModule
  nextCodeId    : Nat
  sched         : SchedState
  mem           : MemPool
  ipc           : ChannelTable
  accounts      : List Account := []
  nextAccountId : Nat := 0
  /-- Unique Stage 1 host-mount filesystem driver SIP holding Linux `--mount` `IoCap`.
  All other SIPs are unconditionally refused host-FS `ixos_io` operations (`-EPERM`). -/
  fsMountHolder : Option SipId := none
  /-- Unique Stage 1 host-network / Stage 3 NIC driver SIP holding the network `IoCap`.
  All other SIPs are unconditionally refused network DMA pinning/unpinning operations. -/
  netHolder     : Option SipId := none
  /-- Unique GPU hardware device driver SIP holding the GPU hardware device capability.
  All other SIPs are unconditionally refused GPU DMA pin/unpin and hardware driver operations. -/
  gpuHolder     : Option SipId := none
  /-- Unique hardware resource capabilities, revocable `(LeaseCap, RevokeCap)` leases,
  housekeeping/compute core partitions, quiet-machine bench mode, and capability-carrying mail. -/
  resCaps       : ResourceCapState := ResourceCapState.empty 1
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Requests delivered by the platform tender (from CLI/control socket or from running SIPs
via direct `call rel32` runtime service stubs). -/
inductive MonitorReq where
  /-- Admit a verified Ring-0 `.text` module into the 2 GiB code window (dedup by `elfHash`). -/
  | admitCode (mod : CodeModule)
  /-- Spawn a new runnable SIP running an already-admitted `CodeId`. -/
  | spawnSip (codeId : CodeId) (fuelBudget : Nat) (stackBase : UInt64) (stackSize : Nat)
  /-- Allocate a `.free` slab for `sip` and size class `cls` (`1..71`). -/
  | allocSlab (sip : SipId) (cls : Nat)
  /-- Return an empty (`usedCells = 0`) private slab back to the global `.free` pool. -/
  | freeSlab (sip : SipId) (sid : SlabId)
  /-- Update tracked `usedCells` on a private slab owned by `sip`. -/
  | setSlabUsed (sip : SipId) (sid : SlabId) (used : Nat)
  /-- Seal a private slab into a read-only `FrozenArena` (`rc < 0`, `PF_R`) of type `typeAddr`. -/
  | freezeSlab (sip : SipId) (sid : SlabId) (typeAddr : Digest)
  /-- Drop one read-only reference to `aid` held by `sip` (reclaims slabs when last ref drops). -/
  | dropArena (sip : SipId) (aid : ArenaId)
  /-- Open a content-addressed typed channel `Chan a_T` between two live SIPs. -/
  | openChannel (sender receiver : SipId) (typeAddr : Digest) (capacity : Nat)
  /-- Zero-copy send of a read-only frozen pointer (`rc < 0`) over channel `cid`. -/
  | sendFrozen (sender : SipId) (cid : ChanId) (aid : ArenaId) (offset : Nat) (typeAddr : Digest)
  /-- Zero-copy unique (`!`) ownership transfer of an exchange slab over channel `cid`. -/
  | sendOwned (sender : SipId) (cid : ChanId) (sid : SlabId) (offset : Nat) (typeAddr : Digest)
  /-- Zero-copy inline scalar send over channel `cid`. -/
  | sendWord (sender : SipId) (cid : ChanId) (val : UInt64) (typeAddr : Digest)
  /-- Receive next message from `cid` (attaching any `.owned` slab to `receiver` under `recvCls`,
  or moving `.frozen` arena ref from `.inChannel cid` to `.sip receiver`). -/
  | recvMsg (receiver : SipId) (cid : ChanId) (recvCls : Nat)
  /-- Close channel `cid`, reclaiming any unread in-transit slabs and `.inChannel` arena refs. -/
  | closeChannel (cid : ChanId)
  /-- Dispatch the head of `runQueue` onto idle worker `core`. -/
  | dispatch (core : CoreId)
  /-- Handle a compiler-inserted prologue/back-edge fuel safepoint yield. -/
  | yieldFuel (core : CoreId) (sip : SipId)
  /-- Clean SIP exit with full memory & channel reclamation. -/
  | exitSip (sip : SipId) (code : UInt8)
  /-- Forcible SIP termination (fault / OOM / kill) with full memory & channel reclamation. -/
  | killSip (sip : SipId) (reason : KillReason)
  /-- Create a hierarchical resource-accounting scope for `principal` (zero ambient authority). -/
  | createAccount (principal : PrincipalId) (principalKey : Digest)
      (parent? : Option AccountId) (slabQuota : Nat) (fuelWeight : Nat)
  /-- Query the living runtime's Function Registry for a loaded `targetAddr`. -/
  | lookupEntry (targetAddr : Digest)
  /-- Spawn a SIP from any loaded function `targetAddr` in the Function Registry, checking
  typed `SpawnArg`s against `EntrySpec.params` and atomically transferring frozen/owned refs. -/
  | spawnEntry (caller? : Option SipId) (account : AccountId) (targetAddr : Digest)
      (args : List SpawnArg) (fuelBudget : Nat) (stackBase : UInt64) (stackSize : Nat)
  /-- Tear down every live SIP belonging to `account` and reclaim all of their slabs/refs. -/
  | killAccount (account : AccountId) (reason : KillReason)
  /-- Bootstrap-only grant of the unique Stage 1 host-mount `IoCap` (`fsMountHolder`) to a
  live FS Driver SIP. Fails closed if already held or if `sip` is not live. -/
  | grantFsMount (sip : SipId)
  /-- Open a typed channel between `caller` and the peer SIP on the opposite end of existing
  open channel `viaChan` — without ever disclosing either SIP's `SipId`!
  When `senderIsCaller = true`, opens `caller → peer`; otherwise opens `peer → caller`. -/
  | openChanToPeer (caller : SipId) (viaChan : ChanId) (senderIsCaller : Bool)
      (typeAddr : Digest) (capacity : Nat)
  /-- Multi-channel receive/multiplex across `cids` (all owned by `receiver`): returns the
  first ready message, or the first closed-empty channel, or parks `receiver` in
  `SipState.blockedRecvAny cids`. -/
  | recvAny (receiver : SipId) (cids : List ChanId) (recvCls : Nat)
  /-- Capability-checked code admission by a live SIP holding `SipCap.load`. -/
  | admitCodeBy (caller : SipId) (mod : CodeModule)
  /-- Capability-checked Function Registry query by a live SIP holding `SipCap.lookup`. -/
  | lookupEntryBy (caller : SipId) (targetAddr : Digest)
  /-- Capability-checked spawn delegating an explicit subset `childCaps` of the caller's caps. -/
  | spawnEntryWithCaps (caller? : Option SipId) (account : AccountId) (targetAddr : Digest)
      (args : List SpawnArg) (childCaps : List SipCap)
      (fuelBudget : Nat) (stackBase : UInt64) (stackSize : Nat)
  /-- Capability-checked SIP termination by a live SIP holding `SipCap.kill target.account`. -/
  | killSipBy (caller : SipId) (target : SipId) (reason : KillReason)
  /-- Capability-checked account teardown by a live SIP holding `SipCap.kill account`. -/
  | killAccountBy (caller : SipId) (account : AccountId) (reason : KillReason)
  /-- Permanent self-attenuation: remove `dropList` from `sip`'s own `caps`. -/
  | dropCaps (sip : SipId) (dropList : List SipCap)
  /-- Capability-checked read-only Monitor introspection (`SipCap.monitorView`). -/
  | queryMonitorStats (caller : SipId)
  /-- Bootstrap-only grant of the unique Stage 1 host-network / Stage 3 NIC driver `IoCap`
  (`netHolder`) to a live network driver SIP. Fails closed if already held or not live. -/
  | grantNetDriver (sip : SipId)
  /-- Pin a private slab owned by the network driver `caller` for exclusive zero-race NIC
  TX/RX DMA under `ring`, revoking CPU write permission while DMA is active. -/
  | pinSlabForNet (caller : SipId) (sid : SlabId) (ring : NetRingId)
  /-- Unpin a `.netDma` slab from NIC ring `ring`, restoring `.sipPrivate` ownership if the
  original owner is live or reclaiming to `.free` otherwise. -/
  | unpinSlabFromNet (caller : SipId) (sid : SlabId) (ring : NetRingId)
  /-- Bootstrap-only grant of the unique GPU hardware device capability (`gpuHolder`) to a
  live GPU driver SIP. Fails closed if already held or if `sip` is not live. -/
  | grantGpuDevice (sip : SipId)
  /-- Pin a private slab owned by the unique live GPU driver `caller` into `.gpuDma` for
  zero-race CPU↔GPU DMA under `job`, revoking CPU write permission while DMA is in flight. -/
  | pinSlabForGpu (caller : SipId) (sid : SlabId) (job : GpuJobId)
  /-- Unpin a `.gpuDma` slab upon DMA completion (callable exclusively by the live `gpuHolder`).
  Restores exclusive CPU write ownership if the original SIP is still live, or reclaims to
  `.free` if the original SIP exited or was killed during DMA. -/
  | unpinSlabFromGpu (driver : SipId) (sid : SlabId) (job : GpuJobId)
  /-- Initialize the resource-capability state (`hkCount` housekeeping cores, `numGpus` GPUs,
  all root capabilities assigned to live `rootSip`). -/
  | initResourceCaps (hkCount numGpus : Nat) (rootSip : SipId)
  /-- Partition a non-leased compute `CoreSetToken` owned by `caller` into two disjoint tokens. -/
  | splitCoreSet (caller : SipId) (tokId : CoreTokId) (subMask : Nat)
  /-- Coalesce two disjoint non-leased compute `CoreSetToken`s owned by `caller`. -/
  | mergeCoreSet (caller : SipId) (idA idB : CoreTokId)
  /-- Activate quiet-machine benchmark mode on `exclusiveCoreMask` (disjoint from housekeeping). -/
  | activateBench (caller : SipId) (exclusiveCoreMask : Nat)
  /-- Deactivate quiet-machine benchmark mode. -/
  | deactivateBench (caller : SipId)
  /-- Mint a direct revocable TTL lease `(LeaseId, RevokeCap)` for `res` from `lender` to `borrower`. -/
  | mintResourceLease (lender borrower : SipId) (res : ResourceId) (ttlTicks : Nat)
  /-- Voluntarily return an active borrowed resource lease (with mandatory GPU scrub / bench reset). -/
  | returnResourceLease (borrower : SipId) (leaseId : LeaseId)
  /-- Forcibly revoke a live resource lease using `caller`'s lender revocation authority. -/
  | revokeResourceLease (caller : SipId) (leaseId : LeaseId) (reason : String)
  /-- Advance the resource lease clock by `delta` ticks, expiring and scrubbing all due leases. -/
  | tickResources (delta : Nat)
  /-- Atomically create an in-transit `.inMail` lease offer in the capability-carrying mailbox. -/
  | sendCapMailOffer (lender borrower : SipId) (res : ResourceId) (ttlTicks : Nat)
  /-- Send a lease-request message to the resource holder via the capability-carrying mailbox. -/
  | sendCapMailRequest (requester holder : SipId) (res : ResourceId) (ttlTicks : Nat) (reason : String)
  /-- Claim an unread lease offer from the capability-carrying mailbox, activating the lease. -/
  | claimCapMailLease (receiver : SipId) (mailId : MailId)
  deriving BEq, DecidableEq, Repr

/-- Typed monitor responses returned to the tender / calling SIP. -/
inductive MonitorResp where
  | codeAdmitted (codeId : CodeId) (deduplicated : Bool)
  | accountCreated (accountId : AccountId)
  | entryFound (codeId : CodeId) (entry : EntrySpec)
  | entryNotFound
  | sipSpawned (sipId : SipId)
  | slabAllocated (sid : SlabId)
  | arenaFrozen (aid : ArenaId)
  | chanOpened (cid : ChanId)
  | msgReceived (payload : Payload)
  | msgReceivedFrom (cid : ChanId) (payload : Payload)
  | blocked (cid : ChanId)
  | blockedAny
  | chanClosedEmpty
  | chanClosedFrom (cid : ChanId)
  | dispatched (sipId : SipId)
  | ok
  | rejected (reason : String)
  | capsUpdated (remaining : List SipCap)
  | monitorStats (stats : MonitorStats)
  | coreSetSplit (idA idB : CoreTokId)
  | coreSetMerged (id : CoreTokId)
  | benchActivated (attestation : BenchAttestation)
  | leaseMinted (leaseId : LeaseId) (revoke : RevokeCap)
  | capMailSent (mailId : MailId) (leaseId? : Option LeaseId)
  | capMailClaimed (leaseId : LeaseId)
  deriving BEq, DecidableEq, Repr

namespace MonitorState

/-- Initialize a fresh living IxOS monitor with `numCores` worker cores and `mem` slab pool. -/
def init (numCores : Nat) (mem : MemPool) : MonitorState :=
  { codeModules := []
    nextCodeId := 0
    sched := SchedState.empty numCores
    mem := mem
    ipc := ChannelTable.empty
    resCaps := ResourceCapState.empty (max 1 numCores) }

/-- Look up an admitted code module by `CodeId`. -/
def findCode? (st : MonitorState) (cid : CodeId) : Option CodeModule :=
  st.codeModules.find? (fun m => m.id == cid)

/-- Look up an admitted code module by its 256-bit `elfHash` (for `.text` deduplication). -/
def findCodeByHash? (st : MonitorState) (h : Digest) : Option CodeModule :=
  st.codeModules.find? (fun m => m.elfHash == h)

/-- Look up an exported function in the living runtime's Function Registry by its 256-bit
Ixon content address `targetAddr`. Populated strictly by `admitCode` (`load`). -/
def lookupEntry? (st : MonitorState) (targetAddr : Digest) : Option (CodeModule × EntrySpec) :=
  st.codeModules.findSome? fun m =>
    (m.entries.find? fun e => e.targetAddr == targetAddr).map fun e => (m, e)

/-- Look up a resource account by `AccountId`. -/
def findAccount? (st : MonitorState) (aid : AccountId) : Option Account :=
  st.accounts.find? (fun a => a.id == aid)

/-- Whether `parent?` refers to an existing account (or `none` for a root account). -/
def parentAccountOk (st : MonitorState) : Option AccountId → Bool
  | none => true
  | some pid => (st.findAccount? pid).isSome

/-- List all currently live SIPs charged to `aid`. -/
def liveAccountSips (st : MonitorState) (aid : AccountId) : List SipId :=
  (st.sched.sips.filter fun r => r.account == aid && !r.state.isTerminal).map (·.id)

/-- Total number of private slabs currently owned by all live SIPs charged to `aid`. -/
def accountPrivateSlabCount (st : MonitorState) (aid : AccountId) : Nat :=
  (st.liveAccountSips aid).foldl (fun acc sid => acc + st.mem.privateSlabCount sid) 0

/-- Whether `sip` is permitted by its owning `Account.slabQuota` (when spawned under a
registered account) to acquire one more private slab. Un-accounted legacy host SIPs defer
to `MemPool.sipQuota`. -/
def accountQuotaAllows (st : MonitorState) (sip : SipId) : Bool :=
  match st.sched.findSip? sip with
  | none => false
  | some r =>
    match st.findAccount? r.account with
    | none => true
    | some acc => decide (st.accountPrivateSlabCount acc.id < acc.slabQuota)

/-- Validate typed `SpawnArg`s against `EntrySpec.params` and atomically apply zero-copy
frozen-arena reference additions, unique-slab ownership transfers, and channel-endpoint
delegations (`transferSender` / `transferReceiver`) to `child`. -/
def applySpawnArgs (mem : MemPool) (ipc : ChannelTable) (caller? : Option SipId)
    (child : SipId) : List ParamSpec → List SpawnArg → Option (MemPool × ChannelTable)
  | [], [] => some (mem, ipc)
  | .inlineWord ta :: ps, .inlineWord _ ta' :: args =>
    if ta == ta' then applySpawnArgs mem ipc caller? child ps args else none
  | .frozen ta :: ps, .frozen aid _ ta' :: args =>
    if ta != ta' then none
    else
      match caller? with
      | none => none
      | some caller =>
        match mem.findArena? aid with
        | none => none
        | some arena =>
          if !arena.refs.contains (.sip caller) || arena.typeAddr != ta then none
          else
            match mem.addArenaRef aid (.sip child) with
            | none => none
            | some mem' => applySpawnArgs mem' ipc caller? child ps args
  | .owned ta :: ps, .owned sid _ ta' cls :: args =>
    if ta != ta' then none
    else
      match caller? with
      | none => none
      | some caller =>
        match mem.transferPrivateSlab caller child sid cls with
        | none => none
        | some mem' => applySpawnArgs mem' ipc caller? child ps args
  | .chanSend ta :: ps, .chanSend cid :: args =>
    match caller? with
    | some caller =>
      match ipc.transferSender caller child cid ta with
      | some ipc' => applySpawnArgs mem ipc' caller? child ps args
      | none => none
    | none =>
      match ipc.find? cid with
      | some ch =>
        if !ch.closed && !ch.senderClosed && ch.typeAddr == ta then
          applySpawnArgs mem ipc caller? child ps args
        else none
      | none => none
  | .chanRecv ta :: ps, .chanRecv cid :: args =>
    match caller? with
    | some caller =>
      match ipc.transferReceiver caller child cid ta with
      | some ipc' => applySpawnArgs mem ipc' caller? child ps args
      | none => none
    | none =>
      match ipc.find? cid with
      | some ch =>
        if !ch.closed && ch.typeAddr == ta then
          applySpawnArgs mem ipc caller? child ps args
        else none
      | none => none
  | _, _ => none

/-- Whether `sip` exists and is not in a terminal state (`.exited` / `.killed`). -/
def isLiveSip (st : MonitorState) (sip : SipId) : Bool :=
  match st.sched.findSip? sip with
  | some r => !r.state.isTerminal
  | none => false

/-- Whether `caller?` is authorized to initiate a spawn (`none` = host bootstrap,
`some c` = live SIP `c`). -/
def isLiveCaller (st : MonitorState) : Option SipId → Bool
  | none => true
  | some c => st.isLiveSip c

/-- Return the Monitor control-plane capability list held by `sid` (`[]` if unknown). -/
def sipCaps (st : MonitorState) (sid : SipId) : List SipCap :=
  match st.sched.findSip? sid with
  | some r => r.caps
  | none => []

/-- Whether `sid` is a live (non-terminal) SIP holding control-plane capability `cap`. -/
def sipHasCap (st : MonitorState) (sid : SipId) (cap : SipCap) : Bool :=
  match st.sched.findSip? sid with
  | some r => !r.state.isTerminal && r.caps.contains cap
  | none => false

/-- Whether `sid` is a live (non-terminal) SIP authorized to delegate every capability in
`childCaps` (strictly a subset of `sid`'s own capabilities — non-amplification). -/
def sipCanDelegate (st : MonitorState) (sid : SipId) (childCaps : List SipCap) : Bool :=
  match st.sched.findSip? sid with
  | some r => !r.state.isTerminal && SipCap.subset childCaps r.caps
  | none => false

/-- Compute a read-only aggregate snapshot of slab, arena, channel, code-module, and
live-SIP counts across the living runtime. -/
def computeStats (st : MonitorState) : MonitorStats :=
  let totalSlabs := st.mem.slabs.length
  let freeSlabs := st.mem.freeSlabCount
  let privateSlabs := (st.mem.slabs.filter fun s =>
    match s.owner with | .sipPrivate _ _ => true | _ => false).length
  let frozenSlabs := (st.mem.slabs.filter fun s =>
    match s.owner with | .frozenArena _ => true | _ => false).length
  let inTransitSlabs := (st.mem.slabs.filter fun s =>
    match s.owner with | .inTransit _ => true | _ => false).length
  let liveSipCount := (st.sched.sips.filter fun r => !r.state.isTerminal).length
  { totalSlabs := totalSlabs
    freeSlabs := freeSlabs
    privateSlabs := privateSlabs
    frozenSlabs := frozenSlabs
    inTransitSlabs := inTransitSlabs
    arenaCount := st.mem.arenas.length
    channelCount := st.ipc.channels.length
    moduleCount := st.codeModules.length
    liveSipCount := liveSipCount }

/-- Scan `cids` in order for the first channel owned by `receiver` with a queued message. -/
def findReadyChan? (ipc : ChannelTable) (receiver : SipId) :
    List ChanId → Option (ChanId × Payload × ChannelTable)
  | [] => none
  | cid :: rest =>
    match ipc.dequeue receiver cid with
    | .msg p ipc' => some (cid, p, ipc')
    | _ => findReadyChan? ipc receiver rest

/-- Scan `cids` in order for the first closed/EOF channel owned by `receiver`. -/
def findClosedChan? (ipc : ChannelTable) (receiver : SipId) : List ChanId → Option ChanId
  | [] => none
  | cid :: rest =>
    match ipc.dequeue receiver cid with
    | .empty true => some cid
    | _ => findClosedChan? ipc receiver rest

/-- Whether every `cid ∈ cids` is a valid channel whose receiver is `receiver`. -/
def allRecvOwned (ipc : ChannelTable) (receiver : SipId) (cids : List ChanId) : Bool :=
  cids.all fun cid =>
    match ipc.find? cid with
    | some ch => ch.receiver == receiver
    | none => false

/-- Cleanly exit `sip`, half-closing sender-only non-empty channels so still-live receivers
can drain already-enqueued replies (e.g. `.pure` typed return values), closing receiver and
empty channels, revoking any held `fsMountHolder`, `netHolder`, or `gpuHolder` capability
(reclaiming all `.netDma` / `.gpuDma` slabs when the corresponding driver exits), and
reclaiming all of `sip`'s private slabs and `.sip` arena refs. -/
def exitAndReclaim (st : MonitorState) (sip : SipId) (code : UInt8) :
    MonitorState × MonitorResp :=
  match st.sched.terminateSip sip (.exited code) with
  | none => (st, .rejected "invalid sip or terminal state")
  | some sched1 =>
    let (closedCids, ipc') := st.ipc.halfCloseSipChannels sip
    let sched2 := closedCids.foldl SchedState.wakeChannelClosed sched1
    let mem1 := closedCids.foldl MemPool.reclaimChannel st.mem
    let mem2 := mem1.reclaimSip sip
    let isNet := st.netHolder == some sip
    let mem3 :=
      if isNet then
        mem2.reclaimNetDma (fun o =>
          match sched2.findSip? o with
          | some r => !r.state.isTerminal
          | none => false)
      else mem2
    let isGpu := st.gpuHolder == some sip
    let mem4 := if isGpu then mem3.reclaimAllGpuDma else mem3
    let fs' := if st.fsMountHolder == some sip then none else st.fsMountHolder
    let net' := if isNet then none else st.netHolder
    let gpu' := if isGpu then none else st.gpuHolder
    ({ st with sched := sched2, mem := mem4, ipc := ipc',
               fsMountHolder := fs', netHolder := net', gpuHolder := gpu',
               resCaps := st.resCaps.reclaimSipResources sip }, .ok)

/-- Terminate `sip` into `finalState`, closing all its channels, revoking any held
`fsMountHolder`, `netHolder`, or `gpuHolder` capability (reclaiming all `.netDma` / `.gpuDma`
slabs when the corresponding driver is killed), reclaiming every in-flight exchange slab and
`.inChannel` arena ref on those channels, waking any peer SIPs blocked on those channels, and
reclaiming all private slabs, `.sip` arena refs, and borrowed hardware resource leases. -/
def terminateAndReclaim (st : MonitorState) (sip : SipId) (finalState : SipState) :
    MonitorState × MonitorResp :=
  match st.sched.terminateSip sip finalState with
  | none => (st, .rejected "invalid sip or terminal state")
  | some sched1 =>
    let (closedCids, ipc') := st.ipc.closeSipChannels sip
    let sched2 := closedCids.foldl SchedState.wakeChannelClosed sched1
    let mem1 := closedCids.foldl MemPool.reclaimChannel st.mem
    let mem2 := mem1.reclaimSip sip
    let isNet := st.netHolder == some sip
    let mem3 :=
      if isNet then
        mem2.reclaimNetDma (fun o =>
          match sched2.findSip? o with
          | some r => !r.state.isTerminal
          | none => false)
      else mem2
    let isGpu := st.gpuHolder == some sip
    let mem4 := if isGpu then mem3.reclaimAllGpuDma else mem3
    let fs' := if st.fsMountHolder == some sip then none else st.fsMountHolder
    let net' := if isNet then none else st.netHolder
    let gpu' := if isGpu then none else st.gpuHolder
    ({ st with sched := sched2, mem := mem4, ipc := ipc',
               fsMountHolder := fs', netHolder := net', gpuHolder := gpu',
               resCaps := st.resCaps.reclaimSipResources sip }, .ok)

/-- Core Ring-0 code admission logic shared by `admitCode` and `admitCodeBy`. -/
def admitCodeCore (st : MonitorState) (mod : CodeModule) : MonitorState × MonitorResp :=
  if !mod.ring0Admitted || mod.textSize == 0 then
    (st, .rejected "ring0 admission failed")
  else
    match st.findCodeByHash? mod.elfHash with
    | some existing =>
      -- Deduplicate identical `.text` images by `elfHash`.
      (st, .codeAdmitted existing.id true)
    | none =>
      let cid := st.nextCodeId
      let mod' := { mod with id := cid }
      ({ st with codeModules := mod' :: st.codeModules, nextCodeId := cid + 1 },
        .codeAdmitted cid false)

/-- Core Function Registry lookup logic shared by `lookupEntry` and `lookupEntryBy`. -/
def lookupEntryCore (st : MonitorState) (targetAddr : Digest) : MonitorState × MonitorResp :=
  match st.lookupEntry? targetAddr with
  | some (mod, entry) => (st, .entryFound mod.id entry)
  | none => (st, .entryNotFound)

/-- Core capability-checked Function Registry spawn logic shared by `spawnEntry` and
`spawnEntryWithCaps`. Enforces `SipCap.spawn account` and `SipCap.subset childCaps caller.caps`
for every SIP-initiated spawn (`caller? = some caller`). -/
def spawnEntryWithCapsCore (st : MonitorState) (caller? : Option SipId)
    (account : AccountId) (targetAddr : Digest) (args : List SpawnArg)
    (childCaps : List SipCap) (fuelBudget : Nat) (stackBase : UInt64)
    (stackSize : Nat) : MonitorState × MonitorResp :=
  let authErr? : Option String :=
    match caller? with
    | none => none
    | some caller =>
      if !st.sipHasCap caller (.spawn account) then
        some "missing spawn capability"
      else if !st.sipCanDelegate caller childCaps then
        some "capability amplification refused"
      else none
  match authErr? with
  | some msg => (st, .rejected msg)
  | none =>
    match st.lookupEntry? targetAddr with
    | none => (st, .rejected "entrypoint not loaded")
    | some (mod, entry) =>
      match st.sched.spawnInAccountWithCaps mod.id account targetAddr childCaps
          fuelBudget stackBase stackSize with
      | none => (st, .rejected "invalid fuelBudget or stackSize")
      | some (childSid, sched') =>
        match applySpawnArgs st.mem st.ipc caller? childSid entry.params args with
        | none => (st, .rejected "spawn argument type or capability mismatch")
        | some (mem', ipc') =>
          ({ st with sched := sched', mem := mem', ipc := ipc' }, .sipSpawned childSid)

/-- Core account teardown logic shared by `killAccount` and `killAccountBy`. -/
def killAccountCore (st : MonitorState) (account : AccountId) (reason : KillReason) :
    MonitorState × MonitorResp :=
  let targets := st.liveAccountSips account
  let st' := targets.foldl (fun accSt sid => (accSt.terminateAndReclaim sid (.killed reason)).1) st
  (st', .ok)

/-- **Executed IxOS Monitor Transition Function (`Monitor.step`)**:
total, pure, fail-closed state transition handling every runtime request. -/
def step (st : MonitorState) (req : MonitorReq) : MonitorState × MonitorResp :=
  match req with
  | .admitCode mod =>
    st.admitCodeCore mod

  | .spawnSip codeId fuelBudget stackBase stackSize =>
    match st.findCode? codeId with
    | none => (st, .rejected "unknown or unadmitted codeId")
    | some _ =>
      match st.sched.spawn codeId fuelBudget stackBase stackSize with
      | none => (st, .rejected "invalid fuelBudget or stackSize")
      | some (sid, sched') => ({ st with sched := sched' }, .sipSpawned sid)

  | .allocSlab sip cls =>
    if !st.isLiveSip sip then (st, .rejected "sip not live")
    else if !st.accountQuotaAllows sip then (st, .rejected "account slab quota exceeded")
    else
      match st.mem.allocPrivateSlab sip cls with
      | none => (st, .rejected "oom, quota exceeded, or invalid size class")
      | some (sid, mem') => ({ st with mem := mem' }, .slabAllocated sid)

  | .freeSlab sip sid =>
    if !st.isLiveSip sip then (st, .rejected "sip not live")
    else
      match st.mem.releasePrivateSlab sip sid with
      | none => (st, .rejected "slab not empty or not owned by sip")
      | some mem' => ({ st with mem := mem' }, .ok)

  | .setSlabUsed sip sid used =>
    if !st.isLiveSip sip then (st, .rejected "sip not live")
    else
      match st.mem.setSlabUsedCells sip sid used with
      | none => (st, .rejected "slab not owned by sip")
      | some mem' => ({ st with mem := mem' }, .ok)

  | .freezeSlab sip sid typeAddr =>
    if !st.isLiveSip sip then (st, .rejected "sip not live")
    else
      match st.mem.freezeSlabToArena sip sid typeAddr with
      | none => (st, .rejected "slab not owned by sip")
      | some (aid, mem') => ({ st with mem := mem' }, .arenaFrozen aid)

  | .dropArena sip aid =>
    if !st.isLiveSip sip then (st, .rejected "sip not live")
    else
      match st.mem.releaseArenaRef aid (.sip sip) with
      | none => (st, .rejected "sip does not hold arena")
      | some mem' => ({ st with mem := mem' }, .ok)

  | .openChannel sender receiver typeAddr cap =>
    if !st.isLiveSip sender || !st.isLiveSip receiver then
      (st, .rejected "endpoint sip not live")
    else
      match st.ipc.openChannel sender receiver typeAddr cap with
      | none => (st, .rejected "invalid channel capacity")
      | some (cid, ipc') => ({ st with ipc := ipc' }, .chanOpened cid)

  | .sendFrozen sender cid aid offset typeAddr =>
    if !st.isLiveSip sender then (st, .rejected "sender not live")
    else
      match st.mem.findArena? aid with
      | none => (st, .rejected "unknown frozen arena")
      | some arena =>
        if !arena.refs.contains (.sip sender) || arena.typeAddr != typeAddr then
          (st, .rejected "arena capability or typeAddr mismatch")
        else
          let payload : Payload := .frozen aid offset typeAddr
          match st.ipc.enqueue sender cid payload with
          | none => (st, .rejected "channel closed, full, wrong sender, or typeAddr mismatch")
          | some (ch', ipc') =>
            match st.mem.addArenaRef aid (.inChannel cid) with
            | none => (st, .rejected "arena disappeared")
            | some mem' =>
              let sched' := st.sched.wakeBlockedRecv ch'.receiver cid
              ({ st with mem := mem', ipc := ipc', sched := sched' }, .ok)

  | .sendOwned sender cid sid offset typeAddr =>
    if !st.isLiveSip sender then (st, .rejected "sender not live")
    else
      let payload : Payload := .owned sid offset typeAddr
      match st.ipc.enqueue sender cid payload with
      | none => (st, .rejected "channel closed, full, wrong sender, or typeAddr mismatch")
      | some (ch', ipc') =>
        match st.mem.detachForChannel sender sid cid with
        | none => (st, .rejected "slab not exclusively owned by sender")
        | some mem' =>
          let sched' := st.sched.wakeBlockedRecv ch'.receiver cid
          ({ st with mem := mem', ipc := ipc', sched := sched' }, .ok)

  | .sendWord sender cid val typeAddr =>
    if !st.isLiveSip sender then (st, .rejected "sender not live")
    else
      let payload : Payload := .inlineWord val typeAddr
      match st.ipc.enqueue sender cid payload with
      | none => (st, .rejected "channel closed, full, wrong sender, or typeAddr mismatch")
      | some (ch', ipc') =>
        let sched' := st.sched.wakeBlockedRecv ch'.receiver cid
        ({ st with ipc := ipc', sched := sched' }, .ok)

  | .recvMsg receiver cid recvCls =>
    if !st.isLiveSip receiver then (st, .rejected "receiver not live")
    else
      match st.ipc.dequeue receiver cid with
      | .badCapability => (st, .rejected "unknown channel or wrong receiver")
      | .empty true => (st, .chanClosedEmpty)
      | .empty false =>
        match st.sched.blockRecv receiver cid with
        | some sched' => ({ st with sched := sched' }, .blocked cid)
        | none => (st, .blocked cid)
      | .msg payload ipc' =>
        match payload with
        | .inlineWord _ _ =>
          ({ st with ipc := ipc' }, .msgReceived payload)
        | .frozen aid _ _ =>
          match st.mem.moveArenaRef aid (.inChannel cid) (.sip receiver) with
          | none => (st, .rejected "internal: missing channel arena ref")
          | some mem' => ({ st with mem := mem', ipc := ipc' }, .msgReceived payload)
        | .owned sid _ _ =>
          match st.mem.attachFromChannel receiver sid cid recvCls with
          | none => (st, .rejected "receiver quota exceeded, invalid class, or slab not in transit")
          | some mem' => ({ st with mem := mem', ipc := ipc' }, .msgReceived payload)

  | .closeChannel cid =>
    match st.ipc.closeChannel cid with
    | none => (st, .rejected "unknown channel")
    | some (_, ipc') =>
      let mem' := st.mem.reclaimChannel cid
      let sched' := st.sched.wakeChannelClosed cid
      ({ st with mem := mem', ipc := ipc', sched := sched' }, .ok)

  | .dispatch core =>
    match st.sched.dispatch core with
    | none => (st, .rejected "core busy, out of range, or empty runQueue")
    | some (sid, sched') => ({ st with sched := sched' }, .dispatched sid)

  | .yieldFuel core sip =>
    match st.sched.yieldFuel core sip with
    | none => (st, .rejected "sip not running on core")
    | some sched' => ({ st with sched := sched' }, .ok)

  | .exitSip sip code =>
    st.exitAndReclaim sip code

  | .killSip sip reason =>
    st.terminateAndReclaim sip (.killed reason)

  | .createAccount principal principalKey parent? slabQuota fuelWeight =>
    if fuelWeight == 0 || !st.parentAccountOk parent? then
      (st, .rejected "invalid fuelWeight or unknown parent account")
    else
      let aid := st.nextAccountId
      let acc : Account :=
        { id := aid
          principal := principal
          principalKey := principalKey
          parent? := parent?
          slabQuota := slabQuota
          fuelWeight := fuelWeight }
      ({ st with accounts := acc :: st.accounts, nextAccountId := aid + 1 },
        .accountCreated aid)

  | .lookupEntry targetAddr =>
    st.lookupEntryCore targetAddr

  | .spawnEntry caller? account targetAddr args fuelBudget stackBase stackSize =>
    let childCaps :=
      match caller? with
      | none => SipCap.rootAccountCaps account
      | some _ => []
    st.spawnEntryWithCapsCore caller? account targetAddr args childCaps
      fuelBudget stackBase stackSize

  | .killAccount account reason =>
    st.killAccountCore account reason

  | .grantFsMount sip =>
    if st.fsMountHolder.isSome || !st.isLiveSip sip then
      (st, .rejected "fs mount capability already held or sip not live")
    else
      ({ st with fsMountHolder := some sip }, .ok)

  | .openChanToPeer caller viaChan senderIsCaller typeAddr capacity =>
    if !st.isLiveSip caller then (st, .rejected "caller not live")
    else
      match st.ipc.find? viaChan with
      | none => (st, .rejected "unknown via channel")
      | some ch =>
        if ch.closed then (st, .rejected "via channel closed")
        else
          let peer? :=
            if ch.sender == caller then some ch.receiver
            else if ch.receiver == caller then some ch.sender
            else none
          match peer? with
          | none => (st, .rejected "caller does not hold via channel")
          | some peer =>
            if !st.isLiveSip peer then (st, .rejected "peer sip not live")
            else
              let s := if senderIsCaller then caller else peer
              let r := if senderIsCaller then peer else caller
              match st.ipc.openChannel s r typeAddr capacity with
              | none => (st, .rejected "invalid channel capacity")
              | some (cid, ipc') => ({ st with ipc := ipc' }, .chanOpened cid)

  | .recvAny receiver cids recvCls =>
    if !st.isLiveSip receiver || cids.isEmpty || !allRecvOwned st.ipc receiver cids then
      (st, .rejected "invalid receiver, empty list, or bad channel capability")
    else
      match findReadyChan? st.ipc receiver cids with
      | some (cid, payload, ipc') =>
        match payload with
        | .inlineWord _ _ =>
          ({ st with ipc := ipc' }, .msgReceivedFrom cid payload)
        | .frozen aid _ _ =>
          match st.mem.moveArenaRef aid (.inChannel cid) (.sip receiver) with
          | none => (st, .rejected "internal: missing channel arena ref")
          | some mem' => ({ st with mem := mem', ipc := ipc' }, .msgReceivedFrom cid payload)
        | .owned sid _ _ =>
          match st.mem.attachFromChannel receiver sid cid recvCls with
          | none => (st, .rejected "receiver quota exceeded, invalid class, or slab not in transit")
          | some mem' => ({ st with mem := mem', ipc := ipc' }, .msgReceivedFrom cid payload)
      | none =>
        match findClosedChan? st.ipc receiver cids with
        | some cid => (st, .chanClosedFrom cid)
        | none =>
          match st.sched.blockRecvAny receiver cids with
          | some sched' => ({ st with sched := sched' }, .blockedAny)
          | none => (st, .blockedAny)

  | .admitCodeBy caller mod =>
    if !st.sipHasCap caller .load then
      (st, .rejected "missing load capability")
    else
      st.admitCodeCore mod

  | .lookupEntryBy caller targetAddr =>
    if !st.sipHasCap caller .lookup then
      (st, .rejected "missing lookup capability")
    else
      st.lookupEntryCore targetAddr

  | .spawnEntryWithCaps caller? account targetAddr args childCaps
      fuelBudget stackBase stackSize =>
    st.spawnEntryWithCapsCore caller? account targetAddr args childCaps
      fuelBudget stackBase stackSize

  | .killSipBy caller target reason =>
    match st.sched.findSip? target with
    | none => (st, .rejected "invalid sip or terminal state")
    | some rec =>
      if !st.sipHasCap caller (.kill rec.account) then
        (st, .rejected "missing kill capability")
      else
        st.terminateAndReclaim target (.killed reason)

  | .killAccountBy caller account reason =>
    if !st.sipHasCap caller (.kill account) then
      (st, .rejected "missing kill capability")
    else
      st.killAccountCore account reason

  | .dropCaps sip dropList =>
    match st.sched.dropSipCaps sip dropList with
    | none => (st, .rejected "sip not live")
    | some (rem, sched') => ({ st with sched := sched' }, .capsUpdated rem)

  | .queryMonitorStats caller =>
    if !st.sipHasCap caller .monitorView then
      (st, .rejected "missing monitorView capability")
    else
      (st, .monitorStats st.computeStats)

  | .grantNetDriver sip =>
    if st.netHolder.isSome || !st.isLiveSip sip then
      (st, .rejected "net driver capability already held or sip not live")
    else
      ({ st with netHolder := some sip }, .ok)

  | .pinSlabForNet caller sid ring =>
    if st.netHolder != some caller || !st.isLiveSip caller then
      (st, .rejected "missing net driver capability")
    else
      match st.mem.pinSlabForNet caller sid ring with
      | none => (st, .rejected "slab not owned by net driver")
      | some mem' => ({ st with mem := mem' }, .ok)

  | .unpinSlabFromNet caller sid ring =>
    if st.netHolder != some caller || !st.isLiveSip caller then
      (st, .rejected "missing net driver capability")
    else
      match st.mem.findSlab? sid with
      | some s =>
        match s.owner with
        | .netDma owner _ ring' =>
          if ring' != ring then (st, .rejected "net dma ring mismatch")
          else
            match st.mem.unpinSlabFromNet sid ring (st.isLiveSip owner) with
            | none => (st, .rejected "slab not pinned for net dma")
            | some (_, mem') => ({ st with mem := mem' }, .ok)
        | _ => (st, .rejected "slab not pinned for net dma")
      | none => (st, .rejected "slab not pinned for net dma")

  | .grantGpuDevice sip =>
    if st.gpuHolder.isSome || !st.isLiveSip sip then
      (st, .rejected "gpu device capability already held or sip not live")
    else
      ({ st with gpuHolder := some sip }, .ok)

  | .pinSlabForGpu caller sid job =>
    if st.gpuHolder != some caller || !st.isLiveSip caller then
      (st, .rejected "caller does not hold gpu device capability")
    else
      match st.mem.pinSlabForGpu caller sid job with
      | none => (st, .rejected "slab not exclusively owned by gpu driver")
      | some mem' => ({ st with mem := mem' }, .ok)

  | .unpinSlabFromGpu driver sid job =>
    if st.gpuHolder != some driver || !st.isLiveSip driver then
      (st, .rejected "caller does not hold gpu device capability")
    else
      match st.mem.findSlab? sid with
      | none => (st, .rejected "unknown slab")
      | some s =>
        match s.owner with
        | .gpuDma owner _ job' =>
          if job' != job then
            (st, .rejected "gpu dma job mismatch")
          else
            match st.mem.unpinSlabFromGpu sid job (st.isLiveSip owner) with
            | none => (st, .rejected "slab not pinned for gpu dma")
            | some (_, mem') => ({ st with mem := mem' }, .ok)
        | _ => (st, .rejected "slab not pinned for gpu dma")

  | .initResourceCaps hkCount numGpus rootSip =>
    if !st.isLiveSip rootSip then
      (st, .rejected "root sip not live")
    else
      let rc := ResourceCapState.initRoot st.sched.numCores hkCount numGpus rootSip
      ({ st with resCaps := rc }, .ok)

  | .splitCoreSet caller tokId subMask =>
    if !st.isLiveSip caller then
      (st, .rejected "caller not live")
    else
      match st.resCaps.splitCoreSet caller tokId subMask with
      | .error msg => (st, .rejected msg)
      | .ok (idA, idB, rc') => ({ st with resCaps := rc' }, .coreSetSplit idA idB)

  | .mergeCoreSet caller idA idB =>
    if !st.isLiveSip caller then
      (st, .rejected "caller not live")
    else
      match st.resCaps.mergeCoreSet caller idA idB with
      | .error msg => (st, .rejected msg)
      | .ok (idM, rc') => ({ st with resCaps := rc' }, .coreSetMerged idM)

  | .activateBench caller exclusiveCoreMask =>
    if !st.isLiveSip caller then
      (st, .rejected "caller not live")
    else
      match st.resCaps.activateBench caller exclusiveCoreMask with
      | .error msg => (st, .rejected msg)
      | .ok (att, rc') => ({ st with resCaps := rc' }, .benchActivated att)

  | .deactivateBench caller =>
    if !st.isLiveSip caller then
      (st, .rejected "caller not live")
    else
      match st.resCaps.deactivateBench caller with
      | .error msg => (st, .rejected msg)
      | .ok rc' => ({ st with resCaps := rc' }, .ok)

  | .mintResourceLease lender borrower res ttlTicks =>
    if !st.isLiveSip lender || !st.isLiveSip borrower then
      (st, .rejected "lender or borrower not live")
    else
      match st.resCaps.mintLease lender borrower res ttlTicks with
      | .error msg => (st, .rejected msg)
      | .ok (lid, rev, rc') => ({ st with resCaps := rc' }, .leaseMinted lid rev)

  | .returnResourceLease borrower leaseId =>
    if !st.isLiveSip borrower then
      (st, .rejected "borrower not live")
    else
      match st.resCaps.returnLease borrower leaseId with
      | .error msg => (st, .rejected msg)
      | .ok rc' => ({ st with resCaps := rc' }, .ok)

  | .revokeResourceLease caller leaseId reason =>
    if !st.isLiveSip caller then
      (st, .rejected "caller not live")
    else
      match st.resCaps.revokeLease caller leaseId reason with
      | .error msg => (st, .rejected msg)
      | .ok rc' => ({ st with resCaps := rc' }, .ok)

  | .tickResources delta =>
    ({ st with resCaps := st.resCaps.advanceTick delta }, .ok)

  | .sendCapMailOffer lender borrower res ttlTicks =>
    if !st.isLiveSip lender || !st.isLiveSip borrower then
      (st, .rejected "lender or borrower not live")
    else
      match st.resCaps.sendLeaseOfferMail lender borrower res ttlTicks with
      | .error msg => (st, .rejected msg)
      | .ok (mid, lid, _rev, rc') => ({ st with resCaps := rc' }, .capMailSent mid (some lid))

  | .sendCapMailRequest requester holder res ttlTicks reason =>
    if !st.isLiveSip requester || !st.isLiveSip holder then
      (st, .rejected "requester or holder not live")
    else
      match st.resCaps.sendLeaseRequestMail requester holder res ttlTicks reason with
      | .error msg => (st, .rejected msg)
      | .ok (mid, rc') => ({ st with resCaps := rc' }, .capMailSent mid none)

  | .claimCapMailLease receiver mailId =>
    if !st.isLiveSip receiver then
      (st, .rejected "receiver not live")
    else
      match st.resCaps.claimLeaseMail receiver mailId with
      | .error msg => (st, .rejected msg)
      | .ok (lid, rc') => ({ st with resCaps := rc' }, .capMailClaimed lid)

/-- Execute a finite sequence of monitor requests, recording every response. -/
def steps (st : MonitorState) : List MonitorReq → MonitorState × List MonitorResp
  | [] => (st, [])
  | r :: rs =>
    let (st₁, resp) := st.step r
    let (st₂, resps) := st₁.steps rs
    (st₂, resp :: resps)

/-! ## Master System Invariant (`MonitorState.WellFormed`) -/

/-- Exact count of queued `.frozen aid` messages inside channel `ch`. -/
def queuedFrozenCount (ch : Channel) (aid : ArenaId) : Nat :=
  (ch.queue.filter fun p =>
    match p with
    | .frozen a _ _ => a == aid
    | _ => false).length

/-- Exact count of queued `.owned sid` messages across `ch.queue`. -/
def queuedOwnedCount (ch : Channel) (sid : SlabId) : Nat :=
  (ch.queue.filter fun p =>
    match p with
    | .owned s _ _ => s == sid
    | _ => false).length

/-- **Master System Invariant of the Living IxOS Runtime (`MonitorState.WellFormed`)**:
1. **Code admission safety:** every loaded `CodeModule` passed Ring-0 admission
   (`ring0Admitted = true`, `textSize > 0`), has unique `CodeId < nextCodeId`, and unique
   `elfHash` (deduplicated `.text`).
2. **SIP provenance:** every SIP runs an admitted `CodeId`, and scheduler well-formedness
   (`CoreExclusive`, unique IDs, runnable queue soundness) holds.
3. **Memory isolation:** `MemPool.WellFormed` holds (pairwise disjoint non-wrapping slabs,
   exclusive write ownership, valid size classes, exact slab↔arena consistency).
4. **Channel type safety:** `ChannelTable.WellTyped` holds (every queued payload carries
   exact `ch.typeAddr`).
5. **Cross-layer IPC↔Memory coherence (zero dangling pointers, zero double ownership):**
   - Every queued `.owned sid` payload in channel `ch` corresponds to a slab in `mem.slabs`
     with `owner = .inTransit ch.id` and appears at most once across all queues;
   - Conversely, every `.inTransit cid` slab belongs to some live channel;
   - Every queued `.frozen aid` payload in channel `ch` references a live `FrozenArena`
     whose `typeAddr = ch.typeAddr` and whose `.inChannel ch.id` ref count matches
     `queuedFrozenCount ch aid`;
   - Conversely, every `.inChannel cid` reference on any arena is backed by a queued
     `.frozen` message on an open channel `cid`.
6. **Network & GPU DMA driver coherence:** no slab is in `.netDma` state when `netHolder = none`,
   and no slab is in `.gpuDma` state when `gpuHolder = none` (revoking or terminating either
   unique hardware driver immediately reclaims all of its DMA pins). -/
structure WellFormed (st : MonitorState) : Prop where
  codeIdsNodup : (st.codeModules.map (·.id)).Nodup
  codeHashesNodup : (st.codeModules.map (·.elfHash)).Nodup
  codeIdsLt : ∀ m ∈ st.codeModules, m.id < st.nextCodeId
  codeAdmitted : ∀ m ∈ st.codeModules, m.ring0Admitted = true ∧ 0 < m.textSize
  sipCodeAdmitted : ∀ r ∈ st.sched.sips, ∃ m ∈ st.codeModules, m.id = r.codeId
  schedOk : st.sched.WellFormed
  memOk : st.mem.WellFormed
  ipcOk : st.ipc.WellTyped
  ownedInTransit : ∀ ch ∈ st.ipc.channels, ∀ sid off ta,
    Payload.owned sid off ta ∈ ch.queue →
    (∃ s ∈ st.mem.slabs, s.id = sid ∧ s.owner = .inTransit ch.id) ∧
    queuedOwnedCount ch sid = 1
  frozenInQueueLive : ∀ ch ∈ st.ipc.channels, ∀ aid off ta,
    Payload.frozen aid off ta ∈ ch.queue →
    ∃ a ∈ st.mem.arenas, a.id = aid ∧ a.typeAddr = ta
  arenaChanRefBalance : ∀ a ∈ st.mem.arenas, ∀ ch ∈ st.ipc.channels,
    countOf (.inChannel ch.id) a.refs = queuedFrozenCount ch a.id
  arenaChanRefExists : ∀ a ∈ st.mem.arenas, ∀ cid,
    .inChannel cid ∈ a.refs → ∃ ch ∈ st.ipc.channels, ch.id = cid
  netDmaRequiresHolder : st.netHolder = none → ∀ s ∈ st.mem.slabs, ∀ o c r, s.owner ≠ .netDma o c r
  gpuDmaRequiresHolder : st.gpuHolder = none → ∀ s ∈ st.mem.slabs, ∀ o c j, s.owner ≠ .gpuDma o c j

end MonitorState

end IxOS
