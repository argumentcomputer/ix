import IxOS.Types

/-!
# Unique Hardware Resource Capabilities, Revocable Leases & Capability-Carrying Mail (`IxOS.ResourceCap`)

Pure, total, universe-0 (`Type 0`, `Init`-only) state machine for Phase 3 hardware resource
capabilities in IxOS:
- **Housekeeping vs. compute core partitioning:** `CoreSetToken` bitmasks split and merge
  exclusively within `computeMask`, strictly disjoint from `housekeepingMask` so interactive
  housekeeping cores are never starved or throttled.
- **Quiet-machine benchmark mode (`BenchState`, `BenchAttestation`):** exclusive benchmark
  execution parks competing non-housekeeping compute SIPs (`effectiveFuelWeight = 0`) while
  preserving full fuel weight for both housekeeping SIPs and the active benchmark holder.
- **Unique revocable leases `(LeaseCap, RevokeCap)`:** at most one live lease (`.active` or
  `.inMail _`) may exist per `ResourceId` at any instant; every GPU handoff (mint, offer,
  return, revoke, expiry, or SIP exit/kill reclamation) scrubs GPU VRAM (`vramEpoch + 1`,
  `scrubCount + 1`, `quiesced := true`, `dirtyBy? := none`).
- **Capability-carrying mailbox (`CapMailMsg`):** atomic zero-race inter-SIP lease offers
  transition through `.inMail mailId` (where neither lender nor borrower may use or
  double-lend the resource) until claimed by the intended recipient or revoked/expired.
-/

set_option autoImplicit false

namespace IxOS

/-! ## Identifiers & Bitmask Helpers -/

/-- Unique identifier for a revocable hardware resource lease. -/
abbrev LeaseId := Nat

/-- Unique identifier for a capability-carrying mailbox message. -/
abbrev MailId := Nat

/-- Unique identifier for a partitionable compute core-set capability token. -/
abbrev CoreTokId := Nat

/-- Unique identifier for a physical GPU hardware device capability. -/
abbrev GpuDevId := Nat

/-- Bitmask with the lowest `n` core bits set (`2^n - 1`). -/
def bitMask (n : Nat) : Nat :=
  (1 <<< n) - 1

/-- Default housekeeping core reservation: 2 cores on ≥3-core machines, 1 on 2-core machines,
and 0 on single-core machines (leaving at least 1 compute core whenever `numCores ≥ 1`). -/
def defaultHousekeepingCount (numCores : Nat) : Nat :=
  if numCores ≥ 3 then 2
  else if numCores == 2 then 1
  else 0

/-- Bitmask of cores reserved for interactive housekeeping (never throttled in bench mode).
Always strictly a proper subset of `bitMask numCores` when `numCores ≥ 1` (`0` when `numCores ≤ 1`). -/
def housekeepingMaskOf (numCores hkCount : Nat) : Nat :=
  if numCores ≤ 1 then 0
  else bitMask (min hkCount (numCores - 1))

/-- Bitmask of compute cores available for `CoreSetToken` partitioning and leasing.
Strictly disjoint from `housekeepingMaskOf numCores hkCount` and whose bitwise OR with it
equals `bitMask numCores`. -/
def computeMaskOf (numCores hkCount : Nat) : Nat :=
  bitMask numCores ^^^ housekeepingMaskOf numCores hkCount

/-! ## Resource Capability Types -/

/-- Partitionable capability token representing exclusive ownership of a disjoint subset of
compute cores (`mask &&& housekeepingMask = 0`). -/
structure CoreSetToken where
  id        : CoreTokId
  rootOwner : SipId
  mask      : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Unique hardware GPU device capability tracking VRAM isolation epochs and scrub counts. -/
structure GpuDevice where
  gpuId      : GpuDevId
  rootOwner  : SipId
  vramEpoch  : Nat := 0
  scrubCount : Nat := 0
  quiesced   : Bool := true
  dirtyBy?   : Option SipId := none
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Unique quiet-machine benchmark coordinator capability state. -/
structure BenchState where
  rootOwner     : SipId
  active        : Bool := false
  activeHolder? : Option SipId := none
  benchEpoch    : Nat := 0
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Immutable attestation emitted when quiet-machine benchmark mode is activated. -/
structure BenchAttestation where
  holderSip          : SipId
  benchEpoch         : Nat
  exclusiveCoreMask  : Nat
  housekeepingMask   : Nat
  competingThrottled : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Canonical identifier of a unique leaseable hardware resource. -/
inductive ResourceId where
  | coreSet (tokId : CoreTokId)
  | bench
  | gpu (gpuId : GpuDevId)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Lifecycle state of a hardware resource lease. -/
inductive LeaseState where
  | active
  | inMail (mailId : MailId)
  | returned
  | revoked
  | expired
  | reclaimedOnExit
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Whether a lease currently occupies the unique resource slot (blocking double-lending). -/
def LeaseState.isLive : LeaseState → Bool
  | .active   => true
  | .inMail _ => true
  | _         => false

/-- Record of a revocable TTL-bounded hardware resource lease. -/
structure LeaseRecord where
  leaseId       : LeaseId
  resource      : ResourceId
  lender        : SipId
  borrower      : SipId
  issuedTick    : Nat
  expiresAtTick : Nat
  state         : LeaseState
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Unforgeable revocation handle returned exclusively to the lender upon lease mint/offer. -/
structure RevokeCap where
  leaseId  : LeaseId
  lender   : SipId
  resource : ResourceId
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Payload kind for capability-carrying inter-SIP mailbox messages. -/
inductive CapMailKind where
  | requestLease (res : ResourceId) (ttlTicks : Nat) (reason : String)
  | offerLease   (leaseId : LeaseId) (res : ResourceId)
  | returnLease  (leaseId : LeaseId) (res : ResourceId)
  | revokeNotice (leaseId : LeaseId) (res : ResourceId) (reason : String)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Message stored in the Monitor's capability-carrying mailbox. -/
structure CapMailMsg where
  mailId   : MailId
  fromSip  : SipId
  toSip    : SipId
  kind     : CapMailKind
  sentTick : Nat
  claimed  : Bool := false
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Complete Monitor-tracked state for hardware resource capabilities, revocable leases,
quiet-machine bench mode, and capability-carrying mail. -/
structure ResourceCapState where
  numCores         : Nat
  housekeepingMask : Nat
  computeMask      : Nat
  rootHolder       : SipId
  coreTokens       : List CoreSetToken
  nextCoreTokId    : Nat
  bench            : BenchState
  gpus             : List GpuDevice
  leases           : List LeaseRecord
  nextLeaseId      : Nat
  mailbox          : List CapMailMsg
  nextMailId       : Nat
  currentTick      : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## Mandatory GPU VRAM Scrub Helper -/

/-- Scrub GPU `gpuId` on handoff/reclamation: increments `vramEpoch` and `scrubCount`,
marks the device `quiesced := true`, and clears `dirtyBy? := none`. -/
def scrubGpu (gpus : List GpuDevice) (gpuId : GpuDevId) : List GpuDevice :=
  gpus.map fun g =>
    if g.gpuId == gpuId then
      { g with
        vramEpoch  := g.vramEpoch + 1
        scrubCount := g.scrubCount + 1
        quiesced   := true
        dirtyBy?   := none }
    else g

/-! ## Core Operations on `ResourceCapState` -/

namespace ResourceCapState

/-- Initialize a fresh resource-capability state with `numCores` total cores, `hkCount`
reserved housekeeping cores, `numGpus` physical GPU devices (`0 .. numGpus - 1`), and all
root hardware capabilities assigned to `rootSip`. -/
def initRoot (numCores hkCount numGpus : Nat) (rootSip : SipId) : ResourceCapState :=
  let hkMask := housekeepingMaskOf numCores hkCount
  let cMask := computeMaskOf numCores hkCount
  let initTokens : List CoreSetToken :=
    if cMask == 0 then []
    else [{ id := 0, rootOwner := rootSip, mask := cMask }]
  let initNextTok : Nat := if cMask == 0 then 0 else 1
  let initGpus : List GpuDevice :=
    (List.range numGpus).map fun gid => { gpuId := gid, rootOwner := rootSip }
  { numCores := numCores
    housekeepingMask := hkMask
    computeMask := cMask
    rootHolder := rootSip
    coreTokens := initTokens
    nextCoreTokId := initNextTok
    bench := { rootOwner := rootSip, active := false, activeHolder? := none, benchEpoch := 0 }
    gpus := initGpus
    leases := []
    nextLeaseId := 0
    mailbox := []
    nextMailId := 0
    currentTick := 0 }

/-- Default initial `ResourceCapState` for `numCores` cores with `rootHolder := 0`,
`defaultHousekeepingCount numCores` housekeeping cores, 1 initial compute `CoreSetToken`
(when `computeMask ≠ 0`), `bench` owned by `0`, and 1 default GPU (`gpuId := 0`) owned by `0`. -/
def empty (numCores : Nat) : ResourceCapState :=
  initRoot numCores (defaultHousekeepingCount numCores) 1 0

/-- Look up a compute core-set token by `CoreTokId`. -/
def findCoreToken? (st : ResourceCapState) (tokId : CoreTokId) : Option CoreSetToken :=
  st.coreTokens.find? fun t => t.id == tokId

/-- Look up a physical GPU device by `GpuDevId`. -/
def findGpu? (st : ResourceCapState) (gpuId : GpuDevId) : Option GpuDevice :=
  st.gpus.find? fun g => g.gpuId == gpuId

/-- Look up a lease record by `LeaseId`. -/
def findLease? (st : ResourceCapState) (leaseId : LeaseId) : Option LeaseRecord :=
  st.leases.find? fun l => l.leaseId == leaseId

/-- Look up a capability-carrying mailbox message by `MailId`. -/
def findMail? (st : ResourceCapState) (mailId : MailId) : Option CapMailMsg :=
  st.mailbox.find? fun m => m.mailId == mailId

/-- Find any live (`.active` or `.inMail _`) lease currently occupying `res`. -/
def activeLeaseFor? (st : ResourceCapState) (res : ResourceId) : Option LeaseRecord :=
  st.leases.find? fun l => l.resource == res && l.state.isLive

/-- Look up the permanent root owner of `res`, or `none` if `res` does not exist. -/
def rootOwnerOf? (st : ResourceCapState) : ResourceId → Option SipId
  | .coreSet tokId => (st.findCoreToken? tokId).map (·.rootOwner)
  | .bench         => some st.bench.rootOwner
  | .gpu gid       => (st.findGpu? gid).map (·.rootOwner)

/-- Compute the current effective holder of `res`:
- If a live `.active` lease exists, `some l.borrower`;
- If a live `.inMail _` lease exists (in-transit in mailbox), `none` (neither lender nor
  borrower may use or double-lend `res` until claimed, revoked, or expired);
- Otherwise, `st.rootOwnerOf? res`. -/
def effectiveHolder? (st : ResourceCapState) (res : ResourceId) : Option SipId :=
  match st.activeLeaseFor? res with
  | some l =>
    match l.state with
    | .active => some l.borrower
    | _       => none
  | none => st.rootOwnerOf? res

/-- Whether `caller` is authorized to lend `res`: strictly requires NO live lease for `res`
AND `effectiveHolder? st res == some caller`. -/
def canLend (st : ResourceCapState) (caller : SipId) (res : ResourceId) : Bool :=
  match st.activeLeaseFor? res with
  | some _ => false
  | none   => st.effectiveHolder? res == some caller

/-- Mandatory handoff sanitization executed on every lease mint, mail offer, return, revoke,
expiry, and SIP-exit reclamation:
- `.gpu gid`: scrubs GPU VRAM (`vramEpoch + 1`, `scrubCount + 1`, `quiesced := true`, `dirtyBy? := none`);
- `.bench`: deactivates quiet-machine benchmark mode (`active := false`, `activeHolder? := none`);
- `.coreSet _`: unchanged. -/
def cleanupResourceHandoff (st : ResourceCapState) (res : ResourceId) : ResourceCapState :=
  match res with
  | .gpu gid   => { st with gpus := scrubGpu st.gpus gid }
  | .bench     => { st with bench := { st.bench with active := false, activeHolder? := none } }
  | .coreSet _ => st

/-- Split a non-leased compute `CoreSetToken` owned by `caller` into two disjoint non-empty
sub-tokens (`subMask` and `tok.mask ^^^ subMask`), strictly disjoint from `housekeepingMask`. -/
def splitCoreSet (st : ResourceCapState) (caller : SipId) (tokId : CoreTokId) (subMask : Nat) :
    Except String (CoreTokId × CoreTokId × ResourceCapState) :=
  if (st.activeLeaseFor? (.coreSet tokId)).isSome then
    .error "cannot split core set with live lease"
  else
    match st.findCoreToken? tokId with
    | none => .error "unknown core set token"
    | some tok =>
      if tok.rootOwner != caller then
        .error "caller does not own core set token"
      else if subMask == 0 || subMask == tok.mask then
        .error "subMask must be a non-empty proper subset of token mask"
      else if (subMask &&& tok.mask) != subMask then
        .error "subMask is not a subset of token mask"
      else if (subMask &&& st.housekeepingMask) != 0 || (tok.mask &&& st.housekeepingMask) != 0 then
        .error "core set mask overlaps housekeeping cores"
      else
        let idA := st.nextCoreTokId
        let idB := st.nextCoreTokId + 1
        let tokA : CoreSetToken := { id := idA, rootOwner := caller, mask := subMask }
        let tokB : CoreSetToken := { id := idB, rootOwner := caller, mask := tok.mask ^^^ subMask }
        let rest := st.coreTokens.filter fun t => t.id != tokId
        let st' : ResourceCapState :=
          { st with
            coreTokens := tokA :: tokB :: rest
            nextCoreTokId := st.nextCoreTokId + 2 }
        .ok (idA, idB, st')

/-- Merge two distinct, disjoint, non-leased compute `CoreSetToken`s owned by `caller` into
a single coalesced token with mask `a.mask ||| b.mask`. -/
def mergeCoreSet (st : ResourceCapState) (caller : SipId) (idA idB : CoreTokId) :
    Except String (CoreTokId × ResourceCapState) :=
  if idA == idB then
    .error "cannot merge core set token with itself"
  else if (st.activeLeaseFor? (.coreSet idA)).isSome ||
          (st.activeLeaseFor? (.coreSet idB)).isSome then
    .error "cannot merge core set with live lease"
  else
    match st.findCoreToken? idA, st.findCoreToken? idB with
    | some tokA, some tokB =>
      if tokA.rootOwner != caller || tokB.rootOwner != caller then
        .error "caller does not own both core set tokens"
      else if (tokA.mask &&& tokB.mask) != 0 then
        .error "core set masks overlap"
      else
        let idM := st.nextCoreTokId
        let tokM : CoreSetToken :=
          { id := idM, rootOwner := caller, mask := tokA.mask ||| tokB.mask }
        let rest := st.coreTokens.filter fun t => t.id != idA && t.id != idB
        let st' : ResourceCapState :=
          { st with
            coreTokens := tokM :: rest
            nextCoreTokId := st.nextCoreTokId + 1 }
        .ok (idM, st')
    | _, _ => .error "unknown core set token"

/-- Effective scheduler fuel weight for `sip`:
- Outside bench mode: `baseWeight`;
- In bench mode: housekeeping SIPs ALWAYS retain `baseWeight` (never throttled);
- In bench mode: the active benchmark holder retains `baseWeight`;
- In bench mode: all competing non-housekeeping compute SIPs receive `0` (parked). -/
def effectiveFuelWeight (st : ResourceCapState) (sip : SipId)
    (isHousekeeping : Bool) (baseWeight : Nat) : Nat :=
  if !st.bench.active then baseWeight
  else if isHousekeeping then baseWeight
  else if st.bench.activeHolder? == some sip then baseWeight
  else 0

/-- Activate quiet-machine benchmark mode on `exclusiveCoreMask` (must be disjoint from
`housekeepingMask`) for the current effective holder of `.bench`. -/
def activateBench (st : ResourceCapState) (caller : SipId) (exclusiveCoreMask : Nat) :
    Except String (BenchAttestation × ResourceCapState) :=
  if st.effectiveHolder? .bench != some caller then
    .error "caller is not effective holder of bench capability"
  else if (exclusiveCoreMask &&& st.housekeepingMask) != 0 then
    .error "exclusive benchmark cores overlap housekeeping cores"
  else
    let newEpoch := st.bench.benchEpoch + 1
    let bench' : BenchState :=
      { st.bench with
        active := true
        activeHolder? := some caller
        benchEpoch := newEpoch }
    let att : BenchAttestation :=
      { holderSip := caller
        benchEpoch := newEpoch
        exclusiveCoreMask := exclusiveCoreMask
        housekeepingMask := st.housekeepingMask
        competingThrottled := true }
    .ok (att, { st with bench := bench' })

/-- Deactivate quiet-machine benchmark mode (callable by the active holder or root owner). -/
def deactivateBench (st : ResourceCapState) (caller : SipId) :
    Except String ResourceCapState :=
  if !st.bench.active then
    .error "bench mode is not active"
  else if st.bench.activeHolder? != some caller && st.bench.rootOwner != caller then
    .error "caller is not authorized to deactivate bench mode"
  else
    .ok { st with bench := { st.bench with active := false, activeHolder? := none } }

/-- Mark a GPU's VRAM as dirty/active while held by `caller` (fails closed if `caller` is not
the effective holder of `.gpu gpuId`). -/
def markGpuDirty (st : ResourceCapState) (caller : SipId) (gpuId : GpuDevId) :
    Except String ResourceCapState :=
  if st.effectiveHolder? (.gpu gpuId) != some caller then
    .error "caller is not effective holder of gpu"
  else
    let gpus' := st.gpus.map fun g =>
      if g.gpuId == gpuId then { g with quiesced := false, dirtyBy? := some caller } else g
    .ok { st with gpus := gpus' }

/-- Mint a direct `.active` revocable TTL lease `(LeaseId, RevokeCap)` for `res` from
`lender` to `borrower`, executing mandatory handoff cleanup (GPU VRAM scrub / bench reset). -/
def mintLease (st : ResourceCapState) (lender borrower : SipId) (res : ResourceId)
    (ttlTicks : Nat) : Except String (LeaseId × RevokeCap × ResourceCapState) :=
  if ttlTicks == 0 then
    .error "ttlTicks must be positive"
  else if lender == borrower then
    .error "lender and borrower must be distinct"
  else if !st.canLend lender res then
    .error "resource cannot be lent by caller or already has a live lease"
  else
    let st1 := st.cleanupResourceHandoff res
    let lid := st1.nextLeaseId
    let leaseRec : LeaseRecord :=
      { leaseId := lid
        resource := res
        lender := lender
        borrower := borrower
        issuedTick := st1.currentTick
        expiresAtTick := st1.currentTick + ttlTicks
        state := .active }
    let rev : RevokeCap :=
      { leaseId := lid
        lender := lender
        resource := res }
    let st2 : ResourceCapState :=
      { st1 with
        leases := leaseRec :: st1.leases
        nextLeaseId := lid + 1 }
    .ok (lid, rev, st2)

/-- Voluntarily return an `.active` lease by its `borrower`, sanitizing the resource and
appending a `CapMailKind.returnLease` receipt to the lender's mailbox. -/
def returnLease (st : ResourceCapState) (borrower : SipId) (leaseId : LeaseId) :
    Except String ResourceCapState :=
  match st.findLease? leaseId with
  | none => .error "unknown lease"
  | some l =>
    if l.state != .active then
      .error "lease is not active"
    else if l.borrower != borrower then
      .error "caller is not lease borrower"
    else
      let leases' := st.leases.map fun r =>
        if r.leaseId == leaseId then { r with state := .returned } else r
      let receiptId := st.nextMailId
      let receipt : CapMailMsg :=
        { mailId := receiptId
          fromSip := borrower
          toSip := l.lender
          kind := .returnLease leaseId l.resource
          sentTick := st.currentTick
          claimed := false }
      let st1 : ResourceCapState :=
        { st with
          leases := leases'
          mailbox := st.mailbox ++ [receipt]
          nextMailId := receiptId + 1 }
      .ok (st1.cleanupResourceHandoff l.resource)

/-- Forcibly revoke a live (`.active` or `.inMail _`) lease using `lender` authority: marks
the lease `.revoked`, marks any in-transit offer mail claimed, sanitizes the resource, and
appends a `CapMailKind.revokeNotice` to `l.borrower`. -/
def revokeLease (st : ResourceCapState) (caller : SipId) (leaseId : LeaseId) (reason : String) :
    Except String ResourceCapState :=
  match st.findLease? leaseId with
  | none => .error "unknown lease"
  | some l =>
    if !l.state.isLive then
      .error "lease is not live"
    else if l.lender != caller then
      .error "caller is not lease lender"
    else
      let leases' := st.leases.map fun r =>
        if r.leaseId == leaseId then { r with state := .revoked } else r
      let mailbox1 :=
        match l.state with
        | .inMail mid =>
          st.mailbox.map fun m => if m.mailId == mid then { m with claimed := true } else m
        | _ => st.mailbox
      let noticeId := st.nextMailId
      let notice : CapMailMsg :=
        { mailId := noticeId
          fromSip := caller
          toSip := l.borrower
          kind := .revokeNotice leaseId l.resource reason
          sentTick := st.currentTick
          claimed := false }
      let st1 : ResourceCapState :=
        { st with
          leases := leases'
          mailbox := mailbox1 ++ [notice]
          nextMailId := noticeId + 1 }
      .ok (st1.cleanupResourceHandoff l.resource)

/-- Atomically mint an in-transit `.inMail mailId` lease offer for `res` from `lender` to
`borrower` (running mandatory GPU VRAM scrub / bench reset) and append the `offerLease`
message to `mailbox`. -/
def sendLeaseOfferMail (st : ResourceCapState) (lender borrower : SipId) (res : ResourceId)
    (ttlTicks : Nat) : Except String (MailId × LeaseId × RevokeCap × ResourceCapState) :=
  if ttlTicks == 0 then
    .error "ttlTicks must be positive"
  else if lender == borrower then
    .error "lender and borrower must be distinct"
  else if !st.canLend lender res then
    .error "resource cannot be lent by caller or already has a live lease"
  else
    let st1 := st.cleanupResourceHandoff res
    let mid := st1.nextMailId
    let lid := st1.nextLeaseId
    let leaseRec : LeaseRecord :=
      { leaseId := lid
        resource := res
        lender := lender
        borrower := borrower
        issuedTick := st1.currentTick
        expiresAtTick := st1.currentTick + ttlTicks
        state := .inMail mid }
    let rev : RevokeCap :=
      { leaseId := lid
        lender := lender
        resource := res }
    let msg : CapMailMsg :=
      { mailId := mid
        fromSip := lender
        toSip := borrower
        kind := .offerLease lid res
        sentTick := st1.currentTick
        claimed := false }
    let st2 : ResourceCapState :=
      { st1 with
        leases := leaseRec :: st1.leases
        nextLeaseId := lid + 1
        mailbox := st1.mailbox ++ [msg]
        nextMailId := mid + 1 }
    .ok (mid, lid, rev, st2)

/-- Send a lease-request mailbox message from `requester` to `holder` for `res`. -/
def sendLeaseRequestMail (st : ResourceCapState) (requester holder : SipId) (res : ResourceId)
    (ttlTicks : Nat) (reason : String) : Except String (MailId × ResourceCapState) :=
  if ttlTicks == 0 then
    .error "ttlTicks must be positive"
  else if requester == holder then
    .error "requester and holder must be distinct"
  else
    let mid := st.nextMailId
    let msg : CapMailMsg :=
      { mailId := mid
        fromSip := requester
        toSip := holder
        kind := .requestLease res ttlTicks reason
        sentTick := st.currentTick
        claimed := false }
    let st' : ResourceCapState :=
      { st with
        mailbox := st.mailbox ++ [msg]
        nextMailId := mid + 1 }
    .ok (mid, st')

/-- Claim an unread `CapMailKind.offerLease` message addressed to `receiver`, atomically
activating the `.inMail mailId` lease and marking the mail message claimed. -/
def claimLeaseMail (st : ResourceCapState) (receiver : SipId) (mailId : MailId) :
    Except String (LeaseId × ResourceCapState) :=
  match st.findMail? mailId with
  | none => .error "unknown mail message"
  | some msg =>
    if msg.toSip != receiver then
      .error "mail is not addressed to receiver"
    else if msg.claimed then
      .error "mail has already been claimed"
    else
      match msg.kind with
      | .offerLease leaseId _ =>
        match st.findLease? leaseId with
        | none => .error "offered lease does not exist"
        | some l =>
          if l.state != .inMail mailId then
            .error "offered lease is no longer awaiting claim"
          else if l.borrower != receiver then
            .error "lease borrower does not match receiver"
          else if !(st.currentTick < l.expiresAtTick) then
            .error "offered lease has expired"
          else
            let leases' := st.leases.map fun r =>
              if r.leaseId == leaseId then { r with state := .active } else r
            let mailbox' := st.mailbox.map fun m =>
              if m.mailId == mailId then { m with claimed := true } else m
            .ok (leaseId, { st with leases := leases', mailbox := mailbox' })
      | _ => .error "mail is not a lease offer"

/-- Advance `currentTick` by `delta`, expiring every live lease (`.active` or unread `.inMail`)
whose `expiresAtTick ≤ currentTick + delta`, marking associated offer mail claimed, and
running mandatory resource handoff cleanup (GPU VRAM scrub / bench reset) for each. -/
def advanceTick (st : ResourceCapState) (delta : Nat) : ResourceCapState :=
  let newTick := st.currentTick + delta
  let dueLeases := st.leases.filter fun l => l.state.isLive && decide (l.expiresAtTick ≤ newTick)
  let expiredMailIds : List MailId :=
    dueLeases.filterMap fun l =>
      match l.state with
      | .inMail mid => some mid
      | _ => none
  let leases' := st.leases.map fun l =>
    if l.state.isLive && decide (l.expiresAtTick ≤ newTick) then
      { l with state := .expired }
    else l
  let mailbox' := st.mailbox.map fun m =>
    if expiredMailIds.contains m.mailId then { m with claimed := true } else m
  let st1 : ResourceCapState :=
    { st with
      currentTick := newTick
      leases := leases'
      mailbox := mailbox' }
  dueLeases.foldl (fun acc l => acc.cleanupResourceHandoff l.resource) st1

/-- Reclaim every live borrowed lease held by (or offered in mail to) terminating SIP `sip`,
marking them `.reclaimedOnExit`, claiming associated offer mail, deactivating `bench` if held
by `sip`, and executing mandatory handoff cleanup (GPU VRAM scrub / bench reset) for each. -/
def reclaimSipResources (st : ResourceCapState) (sip : SipId) : ResourceCapState :=
  let victimLeases := st.leases.filter fun l => l.state.isLive && l.borrower == sip
  let reclaimedMailIds : List MailId :=
    victimLeases.filterMap fun l =>
      match l.state with
      | .inMail mid => some mid
      | _ => none
  let leases' := st.leases.map fun l =>
    if l.state.isLive && l.borrower == sip then
      { l with state := .reclaimedOnExit }
    else l
  let mailbox' := st.mailbox.map fun m =>
    if reclaimedMailIds.contains m.mailId then { m with claimed := true } else m
  let bench' :=
    if st.bench.activeHolder? == some sip then
      { st.bench with active := false, activeHolder? := none }
    else st.bench
  let st1 : ResourceCapState :=
    { st with
      bench := bench'
      leases := leases'
      mailbox := mailbox' }
  victimLeases.foldl (fun acc l => acc.cleanupResourceHandoff l.resource) st1

/-- List all unread/unclaimed mailbox messages addressed to `sip`. -/
def unreadMailFor (st : ResourceCapState) (sip : SipId) : List CapMailMsg :=
  st.mailbox.filter fun m => m.toSip == sip && !m.claimed

/-- List all currently live leases borrowed by (or offered to) `sip`. -/
def liveLeasesForBorrower (st : ResourceCapState) (sip : SipId) : List LeaseRecord :=
  st.leases.filter fun l => l.borrower == sip && l.state.isLive

/-- List all currently live leases lent out by `sip`. -/
def liveLeasesForLender (st : ResourceCapState) (sip : SipId) : List LeaseRecord :=
  st.leases.filter fun l => l.lender == sip && l.state.isLive

end ResourceCapState

end IxOS
