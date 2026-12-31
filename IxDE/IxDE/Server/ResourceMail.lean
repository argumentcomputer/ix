import IxDE.Server.Proto
import IxDE.Server.Safety
import IxDE.Server.Goals

/-!
# `IxDE.Server.ResourceMail` — Unique Hardware Resource Capabilities, Revocable Leases `(LeaseCap, RevokeCap)`, & Capability Mail Engine (Phase 3)

Implements exclusive hardware capability governance for multi-agent IxDE + IxOS sessions with
ZERO JSON and machine-checked standard-axiom proofs:

1. **Unique Linear Hardware Capabilities (`ResourceKey`):**
   - `coreSet tokId`: splittable/mergeable compute CPU core bitmasks strictly disjoint from
     reserved housekeeping cores (`housekeepingMask`, default cores `0..1 = 0x3` for
     Monitor/IxFS/Mail/Steward/IxDE; compute cores `2..7 = 0xFC`).
   - `bench`: exclusive quiet-benchmark capability (`BenchCap`) producing signed-style
     `BenchAttestation` receipts (`bench_quiet_attestation` for `dev.test`) that throttle
     competing compute fuel to `0` while NEVER starving housekeeping cores.
   - `gpu gpuId`: exclusive GPU capability with mandatory VRAM scrub (`vramEpoch + 1`,
     `scrubCount + 1`, `quiesced := true`) on EVERY lease handoff, return, revoke, expiry,
     or crash reclamation.
2. **Revocable `(LeaseCap, RevokeCap)` & Zero-Race Capability Mail (`CapMailEntry`):**
   - `sendOfferLease` atomically locks the resource into `.inMail mailId`, runs mandatory
     clean handoff (`cleanupResourceHandoff`), and deposits an `offerLease` in the borrower's
     mailbox — eliminating any lender/third-party double-lend race window.
   - `claimMailLease` fails closed unless recipient matches, mail is unclaimed, lease is
     `.inMail mailId`, and `currentTick < expiresAtTick`.
   - `returnLease` accepts ONLY the active borrower and emits a `returnLease` receipt to lender.
   - `revokeLease` accepts ONLY the lender or server owner, marks any unread `.inMail` offer
     claimed, cleans up the resource, and sends a `revokeNotice` to the borrower.
   - `advanceTick` auto-reclaims ALL expired live leases (`.active` AND unread `.inMail`),
     invalidates unread mail offers, and cleans up every reclaimed resource.
   - `reclaimAgentOnCrash` reclaims ALL live leases held by or in-flight to a crashed agent,
     marks them `.reclaimedOnCrash`, scrubs resources, and deactivates `bench` if held by the
     crashed agent.
3. **Machine-Checked Soundness Theorems (11 theorems, standard axioms ONLY):**
   - `splitCoreSet_disjoint_and_union`
   - `mergeCoreSet_disjoint_housekeeping`
   - `sendOfferLease_blocks_double_lend`
   - `mintLease_blocks_double_lend`
   - `claimMailLease_rejects_wrong_recipient`
   - `revokeLease_rejects_unauthorized`
   - `returnLease_rejects_non_borrower`
   - `scrubGpu_bumps_vram_epoch`
   - `advanceTick_reclaims_expired_unread_mail`
   - `reclaimAgentOnCrash_clears_borrower_leases`
   - `benchQuiet_preserves_housekeeping_cores`

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.ResourceMail

open IxDE.Server.Proto
open IxDE.Server.Goals

/-! ## Section 1: Unique Hardware Resource, Lease, & Capability Mail Types -/

inductive ResourceKey where
  | coreSet (tokId : Nat)
  | bench
  | gpu (gpuId : Nat)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def ResourceKey.render : ResourceKey → String
  | .coreSet id => s!"core:{id}"
  | .bench      => "bench"
  | .gpu id     => s!"gpu:{id}"

def ResourceKey.ofString? (s : String) : Option ResourceKey :=
  match s.splitOn ":" with
  | ["bench"]       => some .bench
  | ["core", idStr] => idStr.toNat?.map .coreSet
  | ["gpu", idStr]  => idStr.toNat?.map .gpu
  | _               => none

inductive LendingPolicy where
  | requireOwner
  | autoIdle (maxTtl : Nat)
  | closed
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def LendingPolicy.render : LendingPolicy → String
  | .requireOwner    => "require-owner"
  | .autoIdle maxTtl => s!"auto-idle:{maxTtl}"
  | .closed          => "closed"

def LendingPolicy.ofString? (s : String) : Option LendingPolicy :=
  match s.splitOn ":" with
  | ["require-owner"]    => some .requireOwner
  | ["closed"]           => some .closed
  | ["auto-idle", nStr]  => nStr.toNat?.map .autoIdle
  | _                    => none

structure CoreToken where
  tokId : Nat
  owner : String
  mask  : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

structure GpuDevice where
  gpuId      : Nat
  owner      : String
  vramEpoch  : Nat := 0
  scrubCount : Nat := 0
  quiesced   : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

structure BenchState where
  owner             : String := "owner"
  active            : Bool := false
  activeHolder?     : Option String := none
  exclusiveCoreMask : Nat := 0
  benchEpoch        : Nat := 0
  deriving BEq, DecidableEq, Repr, Inhabited

structure BenchAttestation where
  holder                    : String
  leaseId?                  : Option Nat
  benchEpoch                : Nat
  exclusiveCoreMask         : Nat
  housekeepingMask          : Nat
  competingComputeThrottled : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

inductive LeaseStatus where
  | active
  | inMail (mailId : Nat)
  | returned
  | revoked
  | expired
  | reclaimedOnCrash
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def LeaseStatus.isLive : LeaseStatus → Bool
  | .active   => true
  | .inMail _ => true
  | _         => false

def LeaseStatus.render : LeaseStatus → String
  | .active           => "active"
  | .inMail mailId    => s!"in-mail:{mailId}"
  | .returned         => "returned"
  | .revoked          => "revoked"
  | .expired          => "expired"
  | .reclaimedOnCrash => "reclaimed-on-crash"

structure LeaseEntry where
  leaseId       : Nat
  resource      : ResourceKey
  lender        : String
  borrower      : String
  issuedTick    : Nat
  expiresAtTick : Nat
  status        : LeaseStatus
  deriving BEq, DecidableEq, Repr, Inhabited

inductive CapMailKind where
  | requestLease (res : ResourceKey) (ttl : Nat) (reason : String)
  | offerLease (leaseId : Nat) (res : ResourceKey) (ttl : Nat)
  | returnLease (leaseId : Nat) (res : ResourceKey)
  | revokeNotice (leaseId : Nat) (res : ResourceKey) (reason : String)
  deriving BEq, DecidableEq, Repr, Inhabited

def CapMailKind.render : CapMailKind → String
  | .requestLease res ttl reason =>
    s!"request-lease({res.render}, ttl={ttl}, reason={reason})"
  | .offerLease leaseId res ttl =>
    s!"offer-lease(#{leaseId}, {res.render}, ttl={ttl})"
  | .returnLease leaseId res =>
    s!"return-lease(#{leaseId}, {res.render})"
  | .revokeNotice leaseId res reason =>
    s!"revoke-notice(#{leaseId}, {res.render}, reason={reason})"

structure CapMailEntry where
  mailId   : Nat
  fromAddr : String
  toAddr   : String
  kind     : CapMailKind
  sentTick : Nat
  claimed  : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

structure ResourcePool where
  numCores          : Nat := 8
  housekeepingCount : Nat := 2
  housekeepingMask  : Nat := 3
  computeMask       : Nat := 252
  coreTokens        : List CoreToken := [{ tokId := 1, owner := "owner", mask := 252 }]
  nextCoreTokId     : Nat := 2
  bench             : BenchState := {}
  gpus              : List GpuDevice := [{ gpuId := 0, owner := "owner" }]
  leases            : List LeaseEntry := []
  nextLeaseId       : Nat := 1
  mailbox           : List CapMailEntry := []
  nextMailId        : Nat := 1
  currentTick       : Nat := 0
  defaultPolicy     : LendingPolicy := .requireOwner
  deriving BEq, Repr, Inhabited

def ResourcePool.empty : ResourcePool := {}

/-! ## Section 2: Bitmask & Pool Initialization Helpers -/

/-- Bitmask of the lowest `n` cores: `(1 <<< n) - 1`. -/
def bitMask (n : Nat) : Nat := (1 <<< n) - 1

private def hexDigitChar (n : Nat) : Char :=
  match n % 16 with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

private def toHexCharsAux (n : Nat) (acc : List Char) : List Char :=
  if h : n = 0 then acc
  else
    have : n / 16 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    toHexCharsAux (n / 16) (hexDigitChar (n % 16) :: acc)
termination_by n

/-- Render a core bitmask as a clean lowercase hex string (e.g. `252 ↦ "0xfc"`). -/
def renderHexMask (m : Nat) : String :=
  if m == 0 then "0x0"
  else "0x" ++ String.ofList (toHexCharsAux m [])

/-- Validate and initialize a fresh `ResourcePool` with reserved housekeeping cores,
    a compute `CoreToken`, exclusive `BenchState`, and `numGpus` GPUs `0 .. numGpus - 1`. -/
def initPool (numCores hkCount numGpus : Nat) (rootOwner : String := "owner") :
    Except (RpcErrorCode × String) ResourcePool :=
  if numCores < 1 || numCores > 64 then
    .error (.usageError, s!"numCores must be in 1..64, got {numCores}")
  else if numCores ≥ 2 && hkCount ≥ numCores then
    .error (.usageError, s!"housekeeping core count ({hkCount}) must be < numCores ({numCores})")
  else if numGpus > 16 then
    .error (.usageError, s!"numGpus must be <= 16, got {numGpus}")
  else if rootOwner.trimAscii.isEmpty then
    .error (.usageError, "rootOwner cannot be empty")
  else
    let actualHk := if numCores ≥ 2 then min hkCount (numCores - 1) else 0
    let hkMask := if numCores ≥ 2 then bitMask actualHk else 0
    let cMask := bitMask numCores - hkMask
    let coreTokens : List CoreToken :=
      if cMask != 0 then [{ tokId := 1, owner := rootOwner, mask := cMask }] else []
    let nextCoreTokId := if cMask != 0 then 2 else 1
    let gpus : List GpuDevice :=
      (List.range numGpus).map fun gid => { gpuId := gid, owner := rootOwner }
    .ok {
      numCores
      housekeepingCount := actualHk
      housekeepingMask := hkMask
      computeMask := cMask
      coreTokens
      nextCoreTokId
      bench := { owner := rootOwner }
      gpus
      leases := []
      nextLeaseId := 1
      mailbox := []
      nextMailId := 1
      currentTick := 0
      defaultPolicy := .requireOwner
    }

/-! ## Section 3: Queries, Holder Resolution, Handoff Cleanup, & Fuel Policy -/

def findCoreToken? (rp : ResourcePool) (tokId : Nat) : Option CoreToken :=
  rp.coreTokens.find? (·.tokId == tokId)

def findGpu? (rp : ResourcePool) (gpuId : Nat) : Option GpuDevice :=
  rp.gpus.find? (·.gpuId == gpuId)

def findLease? (rp : ResourcePool) (leaseId : Nat) : Option LeaseEntry :=
  rp.leases.find? (·.leaseId == leaseId)

def findMail? (rp : ResourcePool) (mailId : Nat) : Option CapMailEntry :=
  rp.mailbox.find? (·.mailId == mailId)

def resourceExists (rp : ResourcePool) : ResourceKey → Bool
  | .coreSet tid => (findCoreToken? rp tid).isSome
  | .bench       => true
  | .gpu gid     => (findGpu? rp gid).isSome

def rootOwnerOf? (rp : ResourcePool) : ResourceKey → Option String
  | .coreSet tid => (findCoreToken? rp tid).map (·.owner)
  | .bench       => some rp.bench.owner
  | .gpu gid     => (findGpu? rp gid).map (·.owner)

/-- Return the unique live lease (`.active` or `.inMail _`) for `res`, if any. -/
def activeLeaseFor? (rp : ResourcePool) (res : ResourceKey) : Option LeaseEntry :=
  rp.leases.find? fun l => l.resource == res && l.status.isLive

/-- Resolve the current unique holder of `res`:
    - If a live `.active` lease exists: `some l.borrower`.
    - If a live `.inMail _` lease exists: `none` (locked in transit from lender & third parties!).
    - Otherwise: the root owner of `res` (if the resource exists). -/
def effectiveHolder? (rp : ResourcePool) (res : ResourceKey) : Option String :=
  match activeLeaseFor? rp res with
  | some l =>
    match l.status with
    | .active   => some l.borrower
    | .inMail _ => none
    | _         => rootOwnerOf? rp res
  | none => rootOwnerOf? rp res

/-- True iff `actorAddr` (with `actorIsOwner`) may lend `res`:
    no live lease exists for `res` AND the effective holder is `actorAddr` (or `"owner"` when
    `actorIsOwner = true`). -/
def canLend (rp : ResourcePool) (actorAddr : String) (actorIsOwner : Bool)
    (res : ResourceKey) : Bool :=
  (activeLeaseFor? rp res).isNone &&
  (effectiveHolder? rp res == some actorAddr ||
    (actorIsOwner && effectiveHolder? rp res == some "owner"))

/-- True iff `actor` matches `holderAddr` (or is server owner when `holderAddr == "owner"`). -/
def actorMatchesHolder (actor : Principal) (holderAddr : String) : Bool :=
  actor.address == holderAddr || (actor.isOwner && holderAddr == "owner")

/-- True iff `actor` holds `RevokeCap` for `lease` (either server owner or the lease's `lender`). -/
def canRevokeLease (actor : Principal) (lease : LeaseEntry) : Bool :=
  actor.isOwner || actor.address == lease.lender

/-- Mandatory VRAM scrub for GPU `gpuId`: increments `vramEpoch + 1`, `scrubCount + 1`,
    and sets `quiesced := true`. -/
def scrubGpu (gpus : List GpuDevice) (gpuId : Nat) : List GpuDevice :=
  gpus.map fun g =>
    if g.gpuId == gpuId then
      { g with vramEpoch := g.vramEpoch + 1, scrubCount := g.scrubCount + 1, quiesced := true }
    else g

/-- Mandatory clean handoff executed on every lease mint, mail offer, return, revoke, expiry,
    or crash reclamation:
    - `.gpu gid` → scrubs GPU VRAM and quiesces device
    - `.bench` → deactivates quiet-benchmark mode
    - `.coreSet _` → unchanged. -/
def cleanupResourceHandoff (rp : ResourcePool) (res : ResourceKey) : ResourcePool :=
  match res with
  | .gpu gid => { rp with gpus := scrubGpu rp.gpus gid }
  | .bench =>
    { rp with
      bench := { rp.bench with active := false, activeHolder? := none, exclusiveCoreMask := 0 } }
  | .coreSet _ => rp

/-- Compute effective scheduler fuel weight under quiet-benchmark gating:
    - If `!rp.bench.active`: `baseWeight`
    - Else if `isHousekeeping`: `baseWeight` (NEVER starves housekeeping cores!)
    - Else if `rp.bench.activeHolder? == some addr`: `baseWeight`
    - Else: `0` (competing background compute parked during quiet benchmark). -/
def effectiveFuelWeight (rp : ResourcePool) (addr : String)
    (isHousekeeping : Bool) (baseWeight : Nat) : Nat :=
  if !rp.bench.active then baseWeight
  else if isHousekeeping then baseWeight
  else if rp.bench.activeHolder? == some addr then baseWeight
  else 0

/-! ## Section 4: Core-Set Split/Merge, Quiet Benchmark, & Exclusive GPU Gate -/

/-- Split a compute `CoreToken` linearly into two disjoint non-empty sub-tokens whose union
    reconstructs the original mask. Refuses if a live lease exists, caller is unauthorized,
    `subMask` is 0 / equal to the full mask / not a subset, or overlaps `housekeepingMask`. -/
def splitCoreSet (rp : ResourcePool) (actor : Principal) (tokId subMask : Nat) :
    Except (RpcErrorCode × String) (ResourcePool × CoreToken × CoreToken) :=
  match findCoreToken? rp tokId with
  | none =>
    .error (.usageError, s!"unknown core token #{tokId}")
  | some tok =>
    if (activeLeaseFor? rp (.coreSet tokId)).isSome then
      .error (.policyFailed, s!"core token #{tokId} has a live lease and cannot be split")
    else if !actorMatchesHolder actor tok.owner then
      .error (.unauthorized,
        s!"actor '{actor.address}' does not own core token #{tokId} (owner: '{tok.owner}')")
    else if subMask == 0 then
      .error (.usageError, "split subMask cannot be 0")
    else if subMask == tok.mask then
      .error (.usageError,
        s!"split subMask {renderHexMask subMask} cannot equal full token mask")
    else if (subMask &&& tok.mask) != subMask then
      .error (.usageError,
        s!"split subMask {renderHexMask subMask} is not a subset of {renderHexMask tok.mask}")
    else if (subMask &&& rp.housekeepingMask) != 0 then
      .error (.policyFailed,
        s!"split subMask {renderHexMask subMask} overlaps housekeeping cores {renderHexMask rp.housekeepingMask}")
    else
      let remMask := tok.mask ^^^ subMask
      let tokA : CoreToken := { tokId := rp.nextCoreTokId, owner := tok.owner, mask := subMask }
      let tokB : CoreToken := { tokId := rp.nextCoreTokId + 1, owner := tok.owner, mask := remMask }
      let coreTokens' := (rp.coreTokens.filter (·.tokId != tokId)) ++ [tokA, tokB]
      let rp' : ResourcePool := {
        rp with
        coreTokens := coreTokens'
        nextCoreTokId := rp.nextCoreTokId + 2
      }
      .ok (rp', tokA, tokB)

/-- Merge two disjoint unleased `CoreToken`s owned by `actor` into a single combined token,
    failing closed on self-merge, live leases, unauthorized callers, overlapping masks, or
    any overlap with `housekeepingMask`. -/
def mergeCoreSet (rp : ResourcePool) (actor : Principal) (idA idB : Nat) :
    Except (RpcErrorCode × String) (ResourcePool × CoreToken) :=
  if idA == idB then
    .error (.usageError, s!"cannot merge core token #{idA} with itself")
  else
    match findCoreToken? rp idA, findCoreToken? rp idB with
    | none, _ => .error (.usageError, s!"unknown core token #{idA}")
    | _, none => .error (.usageError, s!"unknown core token #{idB}")
    | some a, some b =>
      if (activeLeaseFor? rp (.coreSet idA)).isSome ||
         (activeLeaseFor? rp (.coreSet idB)).isSome then
        .error (.policyFailed,
          s!"cannot merge core tokens #{idA} and #{idB} while a live lease exists")
      else if !(actorMatchesHolder actor a.owner && actorMatchesHolder actor b.owner) then
        .error (.unauthorized,
          s!"actor '{actor.address}' is not authorized to merge core tokens #{idA} and #{idB}")
      else if (a.mask &&& b.mask) != 0 then
        .error (.policyFailed,
          s!"core tokens #{idA} ({renderHexMask a.mask}) and #{idB} ({renderHexMask b.mask}) overlap")
      else if ((a.mask ||| b.mask) &&& rp.housekeepingMask) != 0 then
        .error (.policyFailed,
          s!"merged core mask overlaps reserved housekeeping cores {renderHexMask rp.housekeepingMask}")
      else
        let merged : CoreToken := {
          tokId := rp.nextCoreTokId
          owner := a.owner
          mask := a.mask ||| b.mask
        }
        let coreTokens' :=
          (rp.coreTokens.filter fun t => t.tokId != idA && t.tokId != idB) ++ [merged]
        let rp' : ResourcePool := {
          rp with
          coreTokens := coreTokens'
          nextCoreTokId := rp.nextCoreTokId + 1
        }
        .ok (rp', merged)

/-- Activate exclusive quiet-benchmark mode (`BenchCap`). Requires caller to be the unique
    effective holder of `.bench` AND `exclusiveCoreMask` to be disjoint from `housekeepingMask`.
    Bumps `benchEpoch` and returns a `BenchAttestation`. -/
def activateBench (rp : ResourcePool) (actor : Principal) (exclusiveCoreMask : Nat) :
    Except (RpcErrorCode × String) (ResourcePool × BenchAttestation) :=
  match effectiveHolder? rp .bench with
  | none =>
    .error (.unauthorized, "BenchCap is currently in-transit in capability mail")
  | some holder =>
    if !actorMatchesHolder actor holder then
      .error (.unauthorized,
        s!"actor '{actor.address}' does not hold BenchCap (current holder: '{holder}')")
    else if (exclusiveCoreMask &&& rp.housekeepingMask) != 0 then
      .error (.policyFailed,
        s!"bench exclusive core mask {renderHexMask exclusiveCoreMask} overlaps housekeeping cores {renderHexMask rp.housekeepingMask}")
    else
      let leaseId? := match activeLeaseFor? rp .bench with
        | some l => if l.status == .active then some l.leaseId else none
        | none   => none
      let newEpoch := rp.bench.benchEpoch + 1
      let bench' : BenchState := {
        rp.bench with
        active := true
        activeHolder? := some actor.address
        exclusiveCoreMask
        benchEpoch := newEpoch
      }
      let rp' : ResourcePool := { rp with bench := bench' }
      let att : BenchAttestation := {
        holder := actor.address
        leaseId?
        benchEpoch := newEpoch
        exclusiveCoreMask
        housekeepingMask := rp.housekeepingMask
        competingComputeThrottled := true
      }
      .ok (rp', att)

/-- Deactivate quiet-benchmark mode (authorized for server owner, current `.bench` holder,
    or recorded `activeHolder?`). -/
def deactivateBench (rp : ResourcePool) (actor : Principal) :
    Except (RpcErrorCode × String) ResourcePool :=
  let holderOk := match effectiveHolder? rp .bench with
    | some h => actorMatchesHolder actor h
    | none   => false
  let activeOk := match rp.bench.activeHolder? with
    | some ah => actorMatchesHolder actor ah
    | none    => false
  if !(actor.isOwner || holderOk || activeOk) then
    .error (.unauthorized, s!"actor '{actor.address}' is not authorized to deactivate BenchCap")
  else
    .ok {
      rp with
      bench := { rp.bench with active := false, activeHolder? := none, exclusiveCoreMask := 0 }
    }

/-- Produce a verified `BenchAttestation` for `dev.test` iff quiet benchmark mode is currently
    active AND `actor` is both the effective `.bench` holder and the active bench holder. -/
def checkBenchAttestation (rp : ResourcePool) (actor : Principal) : Option BenchAttestation :=
  if !rp.bench.active then none
  else
    let holderOk := match effectiveHolder? rp .bench with
      | some h => actorMatchesHolder actor h
      | none   => false
    let activeOk := match rp.bench.activeHolder? with
      | some ah => actorMatchesHolder actor ah
      | none    => false
    if !(holderOk && activeOk) then none
    else
      let leaseId? := match activeLeaseFor? rp .bench with
        | some l => if l.status == .active then some l.leaseId else none
        | none   => none
      some {
        holder := actor.address
        leaseId?
        benchEpoch := rp.bench.benchEpoch
        exclusiveCoreMask := rp.bench.exclusiveCoreMask
        housekeepingMask := rp.housekeepingMask
        competingComputeThrottled := true
      }

/-- Exclusive GPU access gate: succeeds ONLY if `gpuId` exists AND `actor` is its unique
    active holder (fails closed if in-transit or leased to another principal). -/
def checkGpuExclusive (rp : ResourcePool) (actor : Principal) (gpuId : Nat) :
    Except (RpcErrorCode × String) GpuDevice :=
  match findGpu? rp gpuId with
  | none =>
    .error (.usageError, s!"unknown GPU device gpu:{gpuId}")
  | some gpu =>
    match effectiveHolder? rp (.gpu gpuId) with
    | none =>
      .error (.unauthorized, s!"gpu:{gpuId} is currently in-transit in capability mail")
    | some holder =>
      if !actorMatchesHolder actor holder then
        .error (.unauthorized,
          s!"actor '{actor.address}' does not hold exclusive access to gpu:{gpuId} (holder: '{holder}')")
      else
        .ok gpu

/-! ## Section 5: Direct Leases, Zero-Race Capability Mail, Revocation, Expiry, & Crash Reclaim -/

/-- Configure pool default lending policy (server owner only). -/
def setDefaultPolicy (rp : ResourcePool) (actor : Principal) (policy : LendingPolicy) :
    Except (RpcErrorCode × String) ResourcePool :=
  if !actor.isOwner then
    .error (.unauthorized, s!"only server owner may change lending policy (got '{actor.address}')")
  else
    .ok { rp with defaultPolicy := policy }

/-- Directly mint an `.active` revocable lease `(LeaseCap, RevokeCap)` for `res` to `borrower`.
    Runs mandatory `cleanupResourceHandoff` (scrubbing GPU VRAM / deactivating bench) on handoff. -/
def mintLease (rp : ResourcePool) (actor : Principal) (borrower : String)
    (res : ResourceKey) (ttl : Nat) :
    Except (RpcErrorCode × String) (ResourcePool × LeaseEntry) :=
  if borrower.trimAscii.isEmpty then
    .error (.usageError, "borrower address cannot be empty")
  else if ttl == 0 then
    .error (.usageError, "lease TTL must be > 0")
  else if !resourceExists rp res then
    .error (.usageError, s!"unknown resource '{res.render}'")
  else if (activeLeaseFor? rp res).isSome then
    .error (.policyFailed, s!"resource '{res.render}' already has a live lease")
  else if !canLend rp actor.address actor.isOwner res then
    .error (.unauthorized, s!"actor '{actor.address}' is not authorized to lend '{res.render}'")
  else
    let cleaned := cleanupResourceHandoff rp res
    let lid := rp.nextLeaseId
    let lease : LeaseEntry := {
      leaseId := lid
      resource := res
      lender := actor.address
      borrower
      issuedTick := rp.currentTick
      expiresAtTick := rp.currentTick + ttl
      status := .active
    }
    let rp' : ResourcePool := {
      cleaned with
      leases := cleaned.leases ++ [lease]
      nextLeaseId := lid + 1
    }
    .ok (rp', lease)

/-- Send a capability-mail lease request from `actor` to `toAddr` for `res`. -/
def sendRequestLease (rp : ResourcePool) (actor : Principal) (toAddr : String)
    (res : ResourceKey) (ttl : Nat) (reason : String) :
    Except (RpcErrorCode × String) (ResourcePool × CapMailEntry) :=
  if toAddr.trimAscii.isEmpty then
    .error (.usageError, "recipient address cannot be empty")
  else if ttl == 0 then
    .error (.usageError, "requested lease TTL must be > 0")
  else if !resourceExists rp res then
    .error (.usageError, s!"unknown resource '{res.render}'")
  else if rp.defaultPolicy == .closed && !actor.isOwner then
    .error (.unauthorized, "resource lending requests are closed by pool policy")
  else
    let mid := rp.nextMailId
    let mail : CapMailEntry := {
      mailId := mid
      fromAddr := actor.address
      toAddr
      kind := .requestLease res ttl reason
      sentTick := rp.currentTick
      claimed := false
    }
    let rp' : ResourcePool := {
      rp with
      mailbox := rp.mailbox ++ [mail]
      nextMailId := mid + 1
    }
    .ok (rp', mail)

/-- Atomically offer a revocable lease over capability mail:
    1. Creates a live `.inMail mailId` lease (locking `res` against lender & third parties — ZERO race window),
    2. Executes mandatory `cleanupResourceHandoff` (scrubbing GPU VRAM / deactivating bench),
    3. Deposits `offerLease` into `borrower`'s capability mailbox. -/
def sendOfferLease (rp : ResourcePool) (actor : Principal) (borrower : String)
    (res : ResourceKey) (ttl : Nat) :
    Except (RpcErrorCode × String) (ResourcePool × CapMailEntry × LeaseEntry) :=
  if borrower.trimAscii.isEmpty then
    .error (.usageError, "borrower address cannot be empty")
  else if ttl == 0 then
    .error (.usageError, "lease TTL must be > 0")
  else if !resourceExists rp res then
    .error (.usageError, s!"unknown resource '{res.render}'")
  else if (activeLeaseFor? rp res).isSome then
    .error (.policyFailed, s!"resource '{res.render}' already has a live lease")
  else if !canLend rp actor.address actor.isOwner res then
    .error (.unauthorized, s!"actor '{actor.address}' is not authorized to lend '{res.render}'")
  else
    let cleaned := cleanupResourceHandoff rp res
    let lid := rp.nextLeaseId
    let mid := rp.nextMailId
    let lease : LeaseEntry := {
      leaseId := lid
      resource := res
      lender := actor.address
      borrower
      issuedTick := rp.currentTick
      expiresAtTick := rp.currentTick + ttl
      status := .inMail mid
    }
    let mail : CapMailEntry := {
      mailId := mid
      fromAddr := actor.address
      toAddr := borrower
      kind := .offerLease lid res ttl
      sentTick := rp.currentTick
      claimed := false
    }
    let rp' : ResourcePool := {
      cleaned with
      leases := cleaned.leases ++ [lease]
      nextLeaseId := lid + 1
      mailbox := cleaned.mailbox ++ [mail]
      nextMailId := mid + 1
    }
    .ok (rp', mail, lease)

/-- Claim an unread `offerLease` from capability mail, transitioning the lease from
    `.inMail mailId` to `.active`. Fails closed unless `msg.toAddr == actor.address`,
    `!msg.claimed`, the lease is `.inMail mailId`, and `rp.currentTick < lease.expiresAtTick`. -/
def claimMailLease (rp : ResourcePool) (actor : Principal) (mailId : Nat) :
    Except (RpcErrorCode × String) (ResourcePool × LeaseEntry) :=
  match findMail? rp mailId with
  | none =>
    .error (.usageError, s!"unknown capability mail #{mailId}")
  | some msg =>
    if msg.toAddr != actor.address then
      .error (.unauthorized,
        s!"capability mail #{mailId} is addressed to '{msg.toAddr}', not '{actor.address}'")
    else if msg.claimed then
      .error (.policyFailed, s!"capability mail #{mailId} has already been claimed")
    else
      match msg.kind with
      | .offerLease leaseId _ _ =>
        match findLease? rp leaseId with
        | none =>
          .error (.internalError, s!"lease #{leaseId} referenced by mail #{mailId} not found")
        | some lease =>
          if lease.status != .inMail mailId then
            .error (.policyFailed,
              s!"lease #{leaseId} is not claimable via mail #{mailId} (status: {lease.status.render})")
          else if lease.borrower != actor.address then
            .error (.unauthorized,
              s!"lease #{leaseId} borrower '{lease.borrower}' does not match '{actor.address}'")
          else if !(rp.currentTick < lease.expiresAtTick) then
            .error (.policyFailed,
              s!"lease #{leaseId} expired at tick {lease.expiresAtTick} (current tick: {rp.currentTick})")
          else
            let lease' : LeaseEntry := { lease with status := .active }
            let leases' := rp.leases.map fun l => if l.leaseId == leaseId then lease' else l
            let mailbox' :=
              rp.mailbox.map fun m => if m.mailId == mailId then { m with claimed := true } else m
            .ok ({ rp with leases := leases', mailbox := mailbox' }, lease')
      | _ =>
        .error (.usageError, s!"capability mail #{mailId} is not a lease offer")

/-- Voluntarily return an `.active` lease. Only the active `borrower` may return; runs
    mandatory `cleanupResourceHandoff` and deposits a `returnLease` receipt for `lender`. -/
def returnLease (rp : ResourcePool) (actor : Principal) (leaseId : Nat) :
    Except (RpcErrorCode × String) (ResourcePool × LeaseEntry × CapMailEntry) :=
  match findLease? rp leaseId with
  | none =>
    .error (.usageError, s!"unknown lease #{leaseId}")
  | some lease =>
    if lease.borrower != actor.address then
      .error (.unauthorized,
        s!"only borrower '{lease.borrower}' may return lease #{leaseId} (got '{actor.address}')")
    else if lease.status != .active then
      .error (.policyFailed,
        s!"lease #{leaseId} is not active (status: {lease.status.render})")
    else
      let cleaned := cleanupResourceHandoff rp lease.resource
      let lease' : LeaseEntry := { lease with status := .returned }
      let leases' := cleaned.leases.map fun l => if l.leaseId == leaseId then lease' else l
      let mid := rp.nextMailId
      let receipt : CapMailEntry := {
        mailId := mid
        fromAddr := actor.address
        toAddr := lease.lender
        kind := .returnLease leaseId lease.resource
        sentTick := rp.currentTick
        claimed := false
      }
      let rp' : ResourcePool := {
        cleaned with
        leases := leases'
        mailbox := cleaned.mailbox ++ [receipt]
        nextMailId := mid + 1
      }
      .ok (rp', lease', receipt)

/-- Exercise `RevokeCap` on a live lease (`.active` or `.inMail`). Only the `lender` or server
    owner may revoke; marks any unread `.inMail` offer claimed, runs `cleanupResourceHandoff`,
    and delivers a `revokeNotice` mail to `borrower`. -/
def revokeLease (rp : ResourcePool) (actor : Principal) (leaseId : Nat) (reason : String) :
    Except (RpcErrorCode × String) (ResourcePool × LeaseEntry × CapMailEntry) :=
  match findLease? rp leaseId with
  | none =>
    .error (.usageError, s!"unknown lease #{leaseId}")
  | some lease =>
    if !canRevokeLease actor lease then
      .error (.unauthorized,
        s!"actor '{actor.address}' is not authorized to revoke lease #{leaseId} (lender: '{lease.lender}')")
    else if !lease.status.isLive then
      .error (.policyFailed,
        s!"lease #{leaseId} is already terminal (status: {lease.status.render})")
    else
      let cleaned := cleanupResourceHandoff rp lease.resource
      let lease' : LeaseEntry := { lease with status := .revoked }
      let leases' := cleaned.leases.map fun l => if l.leaseId == leaseId then lease' else l
      let mailboxMarked :=
        match lease.status with
        | .inMail mid =>
          cleaned.mailbox.map fun m => if m.mailId == mid then { m with claimed := true } else m
        | _ => cleaned.mailbox
      let mid := rp.nextMailId
      let notice : CapMailEntry := {
        mailId := mid
        fromAddr := actor.address
        toAddr := lease.borrower
        kind := .revokeNotice leaseId lease.resource reason
        sentTick := rp.currentTick
        claimed := false
      }
      let rp' : ResourcePool := {
        cleaned with
        leases := leases'
        mailbox := mailboxMarked ++ [notice]
        nextMailId := mid + 1
      }
      .ok (rp', lease', notice)

/-- Advance logical time by `delta` ticks, automatically reclaiming ALL live leases (`.active`
    AND unread `.inMail`!) whose `expiresAtTick ≤ newTick`, marking their unread mail claimed,
    and running `cleanupResourceHandoff` on every reclaimed resource. -/
def advanceTick (rp : ResourcePool) (delta : Nat) : ResourcePool × List LeaseEntry :=
  let newTick := rp.currentTick + delta
  let expiredMailIds : List Nat :=
    rp.leases.filterMap fun l =>
      if l.status.isLive && l.expiresAtTick ≤ newTick then
        match l.status with
        | .inMail mid => some mid
        | _ => none
      else none
  let expiredLeases : List LeaseEntry :=
    rp.leases.filterMap fun l =>
      if l.status.isLive && l.expiresAtTick ≤ newTick then
        some { l with status := .expired }
      else none
  let leases' : List LeaseEntry :=
    rp.leases.map fun l =>
      if l.status.isLive && l.expiresAtTick ≤ newTick then
        { l with status := .expired }
      else l
  let mailbox' : List CapMailEntry :=
    rp.mailbox.map fun m =>
      if expiredMailIds.contains m.mailId then { m with claimed := true } else m
  let base : ResourcePool := {
    rp with
    currentTick := newTick
    leases := leases'
    mailbox := mailbox'
  }
  let cleaned := expiredLeases.foldl (fun acc l => cleanupResourceHandoff acc l.resource) base
  (cleaned, expiredLeases)

/-- Reclaim ALL live leases (`.active` and `.inMail`) held by or in-flight to a crashed agent
    `agentAddr`, mark them `.reclaimedOnCrash`, invalidate their unread `.inMail` offers,
    run `cleanupResourceHandoff` on each reclaimed resource, and deactivate `bench` if held by
    `agentAddr`. -/
def reclaimAgentOnCrash (rp : ResourcePool) (agentAddr : String) :
    ResourcePool × List LeaseEntry :=
  let crashedMailIds : List Nat :=
    rp.leases.filterMap fun l =>
      if l.status.isLive && l.borrower == agentAddr then
        match l.status with
        | .inMail mid => some mid
        | _ => none
      else none
  let reclaimed : List LeaseEntry :=
    rp.leases.filterMap fun l =>
      if l.status.isLive && l.borrower == agentAddr then
        some { l with status := .reclaimedOnCrash }
      else none
  let leases' : List LeaseEntry :=
    rp.leases.map fun l =>
      if l.status.isLive && l.borrower == agentAddr then
        { l with status := .reclaimedOnCrash }
      else l
  let mailbox' : List CapMailEntry :=
    rp.mailbox.map fun m =>
      if crashedMailIds.contains m.mailId then { m with claimed := true } else m
  let bench' : BenchState :=
    if rp.bench.activeHolder? == some agentAddr then
      { rp.bench with active := false, activeHolder? := none, exclusiveCoreMask := 0 }
    else rp.bench
  let base : ResourcePool := {
    rp with
    bench := bench'
    leases := leases'
    mailbox := mailbox'
  }
  let cleaned := reclaimed.foldl (fun acc l => cleanupResourceHandoff acc l.resource) base
  (cleaned, reclaimed)

/-- Read capability mail optionally filtered by recipient `addr?` and `unreadOnly`. -/
def readMailbox (rp : ResourcePool) (addr? : Option String := none)
    (unreadOnly : Bool := false) : List CapMailEntry :=
  rp.mailbox.filter fun m =>
    let addrOk := match addr? with
      | some a => m.toAddr == a
      | none   => true
    let unreadOk := if unreadOnly then !m.claimed else true
    addrOk && unreadOk

/-! ### Dot-Notation Aliases on `ResourcePool` (`@[reducible]` via `abbrev`) -/

abbrev ResourcePool.findCoreToken? := IxDE.Server.ResourceMail.findCoreToken?
abbrev ResourcePool.findGpu? := IxDE.Server.ResourceMail.findGpu?
abbrev ResourcePool.findLease? := IxDE.Server.ResourceMail.findLease?
abbrev ResourcePool.findMail? := IxDE.Server.ResourceMail.findMail?
abbrev ResourcePool.resourceExists := IxDE.Server.ResourceMail.resourceExists
abbrev ResourcePool.rootOwnerOf? := IxDE.Server.ResourceMail.rootOwnerOf?
abbrev ResourcePool.activeLeaseFor? := IxDE.Server.ResourceMail.activeLeaseFor?
abbrev ResourcePool.effectiveHolder? := IxDE.Server.ResourceMail.effectiveHolder?
abbrev ResourcePool.canLend := IxDE.Server.ResourceMail.canLend
abbrev ResourcePool.cleanupResourceHandoff := IxDE.Server.ResourceMail.cleanupResourceHandoff
abbrev ResourcePool.effectiveFuelWeight := IxDE.Server.ResourceMail.effectiveFuelWeight
abbrev ResourcePool.splitCoreSet := IxDE.Server.ResourceMail.splitCoreSet
abbrev ResourcePool.mergeCoreSet := IxDE.Server.ResourceMail.mergeCoreSet
abbrev ResourcePool.activateBench := IxDE.Server.ResourceMail.activateBench
abbrev ResourcePool.deactivateBench := IxDE.Server.ResourceMail.deactivateBench
abbrev ResourcePool.checkBenchAttestation := IxDE.Server.ResourceMail.checkBenchAttestation
abbrev ResourcePool.checkGpuExclusive := IxDE.Server.ResourceMail.checkGpuExclusive
abbrev ResourcePool.setDefaultPolicy := IxDE.Server.ResourceMail.setDefaultPolicy
abbrev ResourcePool.mintLease := IxDE.Server.ResourceMail.mintLease
abbrev ResourcePool.sendRequestLease := IxDE.Server.ResourceMail.sendRequestLease
abbrev ResourcePool.sendOfferLease := IxDE.Server.ResourceMail.sendOfferLease
abbrev ResourcePool.claimMailLease := IxDE.Server.ResourceMail.claimMailLease
abbrev ResourcePool.returnLease := IxDE.Server.ResourceMail.returnLease
abbrev ResourcePool.revokeLease := IxDE.Server.ResourceMail.revokeLease
abbrev ResourcePool.advanceTick := IxDE.Server.ResourceMail.advanceTick
abbrev ResourcePool.reclaimAgentOnCrash := IxDE.Server.ResourceMail.reclaimAgentOnCrash
abbrev ResourcePool.readMailbox (rp : ResourcePool) (addr? : Option String := none)
    (unreadOnly : Bool := false) : List CapMailEntry :=
  IxDE.Server.ResourceMail.readMailbox rp addr? unreadOnly

/-! ## Section 6: Machine-Checked Soundness Proofs (Standard Axioms Only) -/

private theorem cleanupResourceHandoff_leases (rp : ResourcePool) (res : ResourceKey) :
    (cleanupResourceHandoff rp res).leases = rp.leases := by
  cases res <;> rfl

private theorem cleanupResourceHandoff_mailbox (rp : ResourcePool) (res : ResourceKey) :
    (cleanupResourceHandoff rp res).mailbox = rp.mailbox := by
  cases res <;> rfl

private theorem cleanupResourceHandoff_currentTick (rp : ResourcePool) (res : ResourceKey) :
    (cleanupResourceHandoff rp res).currentTick = rp.currentTick := by
  cases res <;> rfl

private theorem cleanupResourceHandoff_bench_activeHolder_ne
    (rp : ResourcePool) (res : ResourceKey) (addr : String)
    (h : rp.bench.activeHolder? ≠ some addr) :
    (cleanupResourceHandoff rp res).bench.activeHolder? ≠ some addr := by
  cases res with
  | gpu _ => exact h
  | coreSet _ => exact h
  | bench => simp [cleanupResourceHandoff]

private theorem foldl_cleanupResourceHandoff_leases (ls : List LeaseEntry) (rp : ResourcePool) :
    (ls.foldl (fun acc l => cleanupResourceHandoff acc l.resource) rp).leases = rp.leases := by
  induction ls generalizing rp with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.foldl_cons, ih, cleanupResourceHandoff_leases]

private theorem foldl_cleanupResourceHandoff_mailbox (ls : List LeaseEntry) (rp : ResourcePool) :
    (ls.foldl (fun acc l => cleanupResourceHandoff acc l.resource) rp).mailbox = rp.mailbox := by
  induction ls generalizing rp with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.foldl_cons, ih, cleanupResourceHandoff_mailbox]

private theorem foldl_cleanupResourceHandoff_currentTick (ls : List LeaseEntry) (rp : ResourcePool) :
    (ls.foldl (fun acc l => cleanupResourceHandoff acc l.resource) rp).currentTick =
      rp.currentTick := by
  induction ls generalizing rp with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.foldl_cons, ih, cleanupResourceHandoff_currentTick]

private theorem foldl_cleanupResourceHandoff_bench_activeHolder_ne
    (ls : List LeaseEntry) (rp : ResourcePool) (addr : String)
    (h : rp.bench.activeHolder? ≠ some addr) :
    (ls.foldl (fun acc l => cleanupResourceHandoff acc l.resource) rp).bench.activeHolder? ≠
      some addr := by
  induction ls generalizing rp with
  | nil => exact h
  | cons l rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (cleanupResourceHandoff_bench_activeHolder_ne rp l.resource addr h)

private theorem land_xor_disjoint {sub full : Nat} (hsub : (sub &&& full) = sub) :
    (sub &&& (full ^^^ sub)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi : (sub.testBit i && full.testBit i) = sub.testBit i := by
    simpa [Nat.testBit_and] using congrArg (fun n => n.testBit i) hsub
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
  cases hs : sub.testBit i <;> cases hf : full.testBit i <;> simp_all

private theorem lor_xor_union {sub full : Nat} (hsub : (sub &&& full) = sub) :
    (sub ||| (full ^^^ sub)) = full := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi : (sub.testBit i && full.testBit i) = sub.testBit i := by
    simpa [Nat.testBit_and] using congrArg (fun n => n.testBit i) hsub
  simp only [Nat.testBit_or, Nat.testBit_xor]
  cases hs : sub.testBit i <;> cases hf : full.testBit i <;> simp_all

/-- Theorem 1: Splitting a core-set token produces two non-empty, bitwise-disjoint tokens whose
    bitwise union reconstructs the original token's mask and whose split half never overlaps
    reserved housekeeping cores. -/
theorem splitCoreSet_disjoint_and_union
    (rp : ResourcePool) (actor : Principal) (tokId subMask : Nat)
    (rp' : ResourcePool) (tokA tokB : CoreToken) (tok : CoreToken)
    (htok : findCoreToken? rp tokId = some tok)
    (hok : splitCoreSet rp actor tokId subMask = .ok (rp', tokA, tokB)) :
    (tokA.mask &&& tokB.mask) = 0 ∧
    (tokA.mask ||| tokB.mask) = tok.mask ∧
    tokA.mask ≠ 0 ∧
    tokB.mask ≠ 0 ∧
    (tokA.mask &&& rp.housekeepingMask) = 0 := by
  unfold splitCoreSet at hok
  rw [htok] at hok
  dsimp only at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · rename_i _ _ hnz hneq hsub hhk
              cases hok
              have hsubEq : (subMask &&& tok.mask) = subMask := by
                simpa [bne_iff_ne] using hsub
              have hdisj : (subMask &&& (tok.mask ^^^ subMask)) = 0 := land_xor_disjoint hsubEq
              have hunion : (subMask ||| (tok.mask ^^^ subMask)) = tok.mask := lor_xor_union hsubEq
              have hnzA : subMask ≠ 0 := by
                simpa using hnz
              have hneqMask : subMask ≠ tok.mask := by
                simpa using hneq
              have hnzB : (tok.mask ^^^ subMask) ≠ 0 := by
                intro hzero
                have heq : subMask = tok.mask := by
                  simpa [hzero] using hunion
                exact hneqMask heq
              have hhkZero : (subMask &&& rp.housekeepingMask) = 0 := by
                simpa [bne_iff_ne] using hhk
              exact ⟨hdisj, hunion, hnzA, hnzB, hhkZero⟩

/-- Theorem 2: Merging two core-set tokens ALWAYS yields a token disjoint from reserved
    housekeeping cores, preserving `housekeepingMask`. -/
theorem mergeCoreSet_disjoint_housekeeping
    (rp : ResourcePool) (actor : Principal) (idA idB : Nat)
    (rp' : ResourcePool) (merged : CoreToken)
    (hok : mergeCoreSet rp actor idA idB = .ok (rp', merged)) :
    (merged.mask &&& rp.housekeepingMask) = 0 ∧
    (merged.mask &&& rp'.housekeepingMask) = 0 ∧
    rp'.housekeepingMask = rp.housekeepingMask := by
  unfold mergeCoreSet at hok
  split at hok
  · cases hok
  · cases hA : findCoreToken? rp idA with
    | none => simp [hA] at hok
    | some a =>
      cases hB : findCoreToken? rp idB with
      | none => simp [hA, hB] at hok
      | some b =>
        simp only [hA, hB] at hok
        split at hok
        · cases hok
        · split at hok
          · cases hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · rename_i _ _ _ hhk
                cases hok
                have hhkZero : ((a.mask ||| b.mask) &&& rp.housekeepingMask) = 0 := by
                  simpa [bne_iff_ne] using hhk
                exact ⟨hhkZero, hhkZero, rfl⟩

/-- Theorem 3: Once `sendOfferLease` places a resource in capability mail (`.inMail`), any
    subsequent `sendOfferLease` or `mintLease` on that resource fails closed (and `canLend` is
    `false`, `effectiveHolder?` is `none`). -/
theorem sendOfferLease_blocks_double_lend
    (rp : ResourcePool) (actor actor2 : Principal)
    (borrower borrower2 : String) (res : ResourceKey) (ttl ttl2 : Nat)
    (rp' : ResourcePool) (mail : CapMailEntry) (lease : LeaseEntry)
    (hok : sendOfferLease rp actor borrower res ttl = .ok (rp', mail, lease)) :
    canLend rp' actor2.address actor2.isOwner res = false ∧
    effectiveHolder? rp' res = none ∧
    (∀ out, sendOfferLease rp' actor2 borrower2 res ttl2 ≠ .ok out) ∧
    (∀ out, mintLease rp' actor2 borrower2 res ttl2 ≠ .ok out) := by
  unfold sendOfferLease at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · rename_i _ _ _ hnoLive _
            cases hok
            have hprevNone : activeLeaseFor? rp res = none := by
              cases hfind : activeLeaseFor? rp res with
              | none => rfl
              | some _ => simp [hfind] at hnoLive
            have hact' : activeLeaseFor?
                { cleanupResourceHandoff rp res with
                  leases := (cleanupResourceHandoff rp res).leases ++
                    [{ leaseId := rp.nextLeaseId, resource := res, lender := actor.address,
                       borrower := borrower, issuedTick := rp.currentTick,
                       expiresAtTick := rp.currentTick + ttl,
                       status := LeaseStatus.inMail rp.nextMailId }],
                  nextLeaseId := rp.nextLeaseId + 1,
                  mailbox := (cleanupResourceHandoff rp res).mailbox ++
                    [{ mailId := rp.nextMailId, fromAddr := actor.address, toAddr := borrower,
                       kind := CapMailKind.offerLease rp.nextLeaseId res ttl,
                       sentTick := rp.currentTick, claimed := false }],
                  nextMailId := rp.nextMailId + 1 } res =
                some { leaseId := rp.nextLeaseId, resource := res, lender := actor.address,
                       borrower := borrower, issuedTick := rp.currentTick,
                       expiresAtTick := rp.currentTick + ttl,
                       status := LeaseStatus.inMail rp.nextMailId } := by
              unfold activeLeaseFor? at hprevNone ⊢
              dsimp only
              rw [cleanupResourceHandoff_leases, List.find?_append, hprevNone]
              simp [LeaseStatus.isLive]
            have hcanLendFalse : canLend
                { cleanupResourceHandoff rp res with
                  leases := (cleanupResourceHandoff rp res).leases ++
                    [{ leaseId := rp.nextLeaseId, resource := res, lender := actor.address,
                       borrower := borrower, issuedTick := rp.currentTick,
                       expiresAtTick := rp.currentTick + ttl,
                       status := LeaseStatus.inMail rp.nextMailId }],
                  nextLeaseId := rp.nextLeaseId + 1,
                  mailbox := (cleanupResourceHandoff rp res).mailbox ++
                    [{ mailId := rp.nextMailId, fromAddr := actor.address, toAddr := borrower,
                       kind := CapMailKind.offerLease rp.nextLeaseId res ttl,
                       sentTick := rp.currentTick, claimed := false }],
                  nextMailId := rp.nextMailId + 1 } actor2.address actor2.isOwner res = false := by
              unfold canLend
              simp [hact']
            have heffNone : effectiveHolder?
                { cleanupResourceHandoff rp res with
                  leases := (cleanupResourceHandoff rp res).leases ++
                    [{ leaseId := rp.nextLeaseId, resource := res, lender := actor.address,
                       borrower := borrower, issuedTick := rp.currentTick,
                       expiresAtTick := rp.currentTick + ttl,
                       status := LeaseStatus.inMail rp.nextMailId }],
                  nextLeaseId := rp.nextLeaseId + 1,
                  mailbox := (cleanupResourceHandoff rp res).mailbox ++
                    [{ mailId := rp.nextMailId, fromAddr := actor.address, toAddr := borrower,
                       kind := CapMailKind.offerLease rp.nextLeaseId res ttl,
                       sentTick := rp.currentTick, claimed := false }],
                  nextMailId := rp.nextMailId + 1 } res = none := by
              unfold effectiveHolder?
              simp [hact']
            refine ⟨hcanLendFalse, heffNone, ?_, ?_⟩
            · intro out h2
              unfold sendOfferLease at h2
              simp [hact'] at h2
              split at h2
              · cases h2
              · split at h2
                · cases h2
                · split at h2 <;> cases h2
            · intro out h2
              unfold mintLease at h2
              simp [hact'] at h2
              split at h2
              · cases h2
              · split at h2
                · cases h2
                · split at h2 <;> cases h2

/-- Theorem 4: Once `mintLease` creates an `.active` lease for `res`, any subsequent `mintLease`
    or `sendOfferLease` on `res` fails closed (and `canLend` is `false`, `effectiveHolder?` is
    `some borrower`). -/
theorem mintLease_blocks_double_lend
    (rp : ResourcePool) (actor actor2 : Principal)
    (borrower borrower2 : String) (res : ResourceKey) (ttl ttl2 : Nat)
    (rp' : ResourcePool) (lease : LeaseEntry)
    (hok : mintLease rp actor borrower res ttl = .ok (rp', lease)) :
    canLend rp' actor2.address actor2.isOwner res = false ∧
    effectiveHolder? rp' res = some borrower ∧
    (∀ out, mintLease rp' actor2 borrower2 res ttl2 ≠ .ok out) ∧
    (∀ out, sendOfferLease rp' actor2 borrower2 res ttl2 ≠ .ok out) := by
  unfold mintLease at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · split at hok
      · cases hok
      · split at hok
        · cases hok
        · split at hok
          · cases hok
          · rename_i _ _ _ hnoLive _
            cases hok
            have hprevNone : activeLeaseFor? rp res = none := by
              cases hfind : activeLeaseFor? rp res with
              | none => rfl
              | some _ => simp [hfind] at hnoLive
            have hact' : activeLeaseFor?
                { cleanupResourceHandoff rp res with
                  leases := (cleanupResourceHandoff rp res).leases ++
                    [{ leaseId := rp.nextLeaseId, resource := res, lender := actor.address,
                       borrower := borrower, issuedTick := rp.currentTick,
                       expiresAtTick := rp.currentTick + ttl,
                       status := LeaseStatus.active }],
                  nextLeaseId := rp.nextLeaseId + 1 } res =
                some { leaseId := rp.nextLeaseId, resource := res, lender := actor.address,
                       borrower := borrower, issuedTick := rp.currentTick,
                       expiresAtTick := rp.currentTick + ttl,
                       status := LeaseStatus.active } := by
              unfold activeLeaseFor? at hprevNone ⊢
              dsimp only
              rw [cleanupResourceHandoff_leases, List.find?_append, hprevNone]
              simp [LeaseStatus.isLive]
            have hcanLendFalse : canLend
                { cleanupResourceHandoff rp res with
                  leases := (cleanupResourceHandoff rp res).leases ++
                    [{ leaseId := rp.nextLeaseId, resource := res, lender := actor.address,
                       borrower := borrower, issuedTick := rp.currentTick,
                       expiresAtTick := rp.currentTick + ttl,
                       status := LeaseStatus.active }],
                  nextLeaseId := rp.nextLeaseId + 1 } actor2.address actor2.isOwner res = false := by
              unfold canLend
              simp [hact']
            have heffBorrower : effectiveHolder?
                { cleanupResourceHandoff rp res with
                  leases := (cleanupResourceHandoff rp res).leases ++
                    [{ leaseId := rp.nextLeaseId, resource := res, lender := actor.address,
                       borrower := borrower, issuedTick := rp.currentTick,
                       expiresAtTick := rp.currentTick + ttl,
                       status := LeaseStatus.active }],
                  nextLeaseId := rp.nextLeaseId + 1 } res = some borrower := by
              unfold effectiveHolder?
              simp [hact']
            refine ⟨hcanLendFalse, heffBorrower, ?_, ?_⟩
            · intro out h2
              unfold mintLease at h2
              simp [hact'] at h2
              split at h2
              · cases h2
              · split at h2
                · cases h2
                · split at h2 <;> cases h2
            · intro out h2
              unfold sendOfferLease at h2
              simp [hact'] at h2
              split at h2
              · cases h2
              · split at h2
                · cases h2
                · split at h2 <;> cases h2

/-- Theorem 5: Claiming a capability mail addressed to another recipient ALWAYS fails closed with
    `.unauthorized` (even for the server owner!). -/
theorem claimMailLease_rejects_wrong_recipient
    (rp : ResourcePool) (actor : Principal) (mailId : Nat) (msg : CapMailEntry)
    (hmsg : findMail? rp mailId = some msg)
    (hwrong : msg.toAddr ≠ actor.address) :
    ∃ errMsg, claimMailLease rp actor mailId = .error (.unauthorized, errMsg) := by
  have hne : (msg.toAddr != actor.address) = true := bne_iff_ne.mpr hwrong
  refine ⟨s!"capability mail #{mailId} is addressed to '{msg.toAddr}', not '{actor.address}'", ?_⟩
  unfold claimMailLease
  simp [hmsg, hne]

/-- Theorem 6: Any caller who is neither the server owner nor the lease's `lender` is
    unconditionally refused `revokeLease` with `.unauthorized`. -/
theorem revokeLease_rejects_unauthorized
    (rp : ResourcePool) (actor : Principal) (leaseId : Nat) (reason : String)
    (lease : LeaseEntry)
    (hlease : findLease? rp leaseId = some lease)
    (hnotOwner : actor.isOwner = false)
    (hnotLender : actor.address ≠ lease.lender) :
    ∃ errMsg, revokeLease rp actor leaseId reason = .error (.unauthorized, errMsg) := by
  have hcan : canRevokeLease actor lease = false := by
    unfold canRevokeLease
    have hbeq : (actor.address == lease.lender) = false := beq_false_of_ne hnotLender
    simp [hnotOwner, hbeq]
  refine ⟨s!"actor '{actor.address}' is not authorized to revoke lease #{leaseId} (lender: '{lease.lender}')", ?_⟩
  unfold revokeLease
  simp [hlease, hcan]

/-- Theorem 7: Any caller other than the lease's `borrower` is unconditionally refused
    `returnLease` with `.unauthorized`. -/
theorem returnLease_rejects_non_borrower
    (rp : ResourcePool) (actor : Principal) (leaseId : Nat) (lease : LeaseEntry)
    (hlease : findLease? rp leaseId = some lease)
    (hnotBorrower : lease.borrower ≠ actor.address) :
    ∃ errMsg, returnLease rp actor leaseId = .error (.unauthorized, errMsg) := by
  have hne : (lease.borrower != actor.address) = true := bne_iff_ne.mpr hnotBorrower
  refine ⟨s!"only borrower '{lease.borrower}' may return lease #{leaseId} (got '{actor.address}')", ?_⟩
  unfold returnLease
  simp [hlease, hne]

/-- Theorem 8: Scrubbing GPU `gpuId` strictly increments its `vramEpoch` and `scrubCount` by 1
    and marks it `quiesced := true`. -/
theorem scrubGpu_bumps_vram_epoch
    (gpus : List GpuDevice) (gpuId : Nat) (g : GpuDevice)
    (hfind : gpus.find? (·.gpuId == gpuId) = some g) :
    (scrubGpu gpus gpuId).find? (·.gpuId == gpuId) =
      some { g with vramEpoch := g.vramEpoch + 1, scrubCount := g.scrubCount + 1, quiesced := true } := by
  induction gpus with
  | nil => simp at hfind
  | cons x xs ih =>
    unfold scrubGpu at ih ⊢
    cases hx : (x.gpuId == gpuId) with
    | true =>
      simp only [List.find?_cons, hx] at hfind
      cases hfind
      simp only [List.map_cons, hx, ↓reduceIte, List.find?_cons]
    | false =>
      simp only [List.find?_cons, hx] at hfind
      simp only [List.map_cons, hx, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      exact ih hfind

private theorem nat_list_contains_of_mem {xs : List Nat} {a : Nat} (h : a ∈ xs) :
    xs.contains a = true := by
  exact List.elem_eq_true_of_mem h

/-- Theorem 9: Advancing logical ticks past an unread `.inMail` lease's `expiresAtTick`
    auto-reclaims it into the expired list, marks it `.expired` in `rp'.leases`, guarantees NO
    expired lease remains live, and marks the corresponding unread mail entry `claimed := true`. -/
theorem advanceTick_reclaims_expired_unread_mail
    (rp : ResourcePool) (delta : Nat) (l : LeaseEntry) (mid : Nat)
    (hmem : l ∈ rp.leases)
    (hinMail : l.status = .inMail mid)
    (hexp : l.expiresAtTick ≤ rp.currentTick + delta) :
    let (rp', expired) := advanceTick rp delta
    { l with status := .expired } ∈ expired ∧
    { l with status := .expired } ∈ rp'.leases ∧
    (∀ l' ∈ rp'.leases, l'.expiresAtTick ≤ rp'.currentTick → l'.status.isLive = false) ∧
    (∀ m ∈ rp.mailbox, m.mailId = mid → { m with claimed := true } ∈ rp'.mailbox) := by
  dsimp only [advanceTick]
  have hlive : l.status.isLive = true := by simp [hinMail, LeaseStatus.isLive]
  have hleasesEq :
      ((rp.leases.filterMap fun l =>
          if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
            some { l with status := .expired }
          else none).foldl (fun acc l => cleanupResourceHandoff acc l.resource)
        { rp with
          currentTick := rp.currentTick + delta,
          leases := rp.leases.map fun l =>
            if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
              { l with status := .expired }
            else l,
          mailbox := rp.mailbox.map fun m =>
            if (rp.leases.filterMap fun l =>
                  if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
                    match l.status with
                    | .inMail mid => some mid
                    | _ => none
                  else none).contains m.mailId then
              { m with claimed := true }
            else m }).leases =
      rp.leases.map fun l =>
        if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
          { l with status := .expired }
        else l :=
    foldl_cleanupResourceHandoff_leases _ _
  have hmailEq :
      ((rp.leases.filterMap fun l =>
          if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
            some { l with status := .expired }
          else none).foldl (fun acc l => cleanupResourceHandoff acc l.resource)
        { rp with
          currentTick := rp.currentTick + delta,
          leases := rp.leases.map fun l =>
            if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
              { l with status := .expired }
            else l,
          mailbox := rp.mailbox.map fun m =>
            if (rp.leases.filterMap fun l =>
                  if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
                    match l.status with
                    | .inMail mid => some mid
                    | _ => none
                  else none).contains m.mailId then
              { m with claimed := true }
            else m }).mailbox =
      rp.mailbox.map fun m =>
        if (rp.leases.filterMap fun l =>
              if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
                match l.status with
                | .inMail mid => some mid
                | _ => none
              else none).contains m.mailId then
          { m with claimed := true }
        else m :=
    foldl_cleanupResourceHandoff_mailbox _ _
  have htickEq :
      ((rp.leases.filterMap fun l =>
          if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
            some { l with status := .expired }
          else none).foldl (fun acc l => cleanupResourceHandoff acc l.resource)
        { rp with
          currentTick := rp.currentTick + delta,
          leases := rp.leases.map fun l =>
            if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
              { l with status := .expired }
            else l,
          mailbox := rp.mailbox.map fun m =>
            if (rp.leases.filterMap fun l =>
                  if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
                    match l.status with
                    | .inMail mid => some mid
                    | _ => none
                  else none).contains m.mailId then
              { m with claimed := true }
            else m }).currentTick = rp.currentTick + delta :=
    foldl_cleanupResourceHandoff_currentTick _ _
  rw [hleasesEq, hmailEq, htickEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.mem_filterMap]
    exact ⟨l, hmem, by simp only [hlive, decide_eq_true hexp, Bool.and_self, ↓reduceIte]⟩
  · rw [List.mem_map]
    exact ⟨l, hmem, by simp only [hlive, decide_eq_true hexp, Bool.and_self, ↓reduceIte]⟩
  · intro l' hl' hle'
    rw [List.mem_map] at hl'
    rcases hl' with ⟨orig, _, rfl⟩
    cases hcond : (orig.status.isLive && decide (orig.expiresAtTick ≤ rp.currentTick + delta)) with
    | true =>
      simp only [↓reduceIte]
      rfl
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hle'
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hst : orig.status.isLive with
      | false => rfl
      | true =>
        have hdec : decide (orig.expiresAtTick ≤ rp.currentTick + delta) = true :=
          decide_eq_true hle'
        simp [hst, hdec] at hcond
  · intro m hm hmid
    have hmidIn : mid ∈ rp.leases.filterMap fun l =>
        if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
          match l.status with
          | .inMail mid => some mid
          | _ => none
        else none := by
      rw [List.mem_filterMap]
      exact ⟨l, hmem, by rw [hlive, decide_eq_true hexp, hinMail]; rfl⟩
    have hcontains : (rp.leases.filterMap fun l =>
        if l.status.isLive && l.expiresAtTick ≤ rp.currentTick + delta then
          match l.status with
          | .inMail mid => some mid
          | _ => none
        else none).contains m.mailId = true := by
      rw [hmid]
      exact nat_list_contains_of_mem hmidIn
    rw [List.mem_map]
    exact ⟨m, hm, by simp only [hcontains, ↓reduceIte]⟩

/-- Theorem 10: Reclaiming a crashed agent clears ALL live leases (`.active` and `.inMail`) for
    `agentAddr` and ensures `bench.activeHolder?` is no longer `some agentAddr`. -/
theorem reclaimAgentOnCrash_clears_borrower_leases
    (rp : ResourcePool) (agentAddr : String) :
    let (rp', _) := reclaimAgentOnCrash rp agentAddr
    (∀ l ∈ rp'.leases, l.borrower = agentAddr → l.status.isLive = false) ∧
    rp'.bench.activeHolder? ≠ some agentAddr := by
  dsimp only [reclaimAgentOnCrash]
  constructor
  · intro l hl hbor
    rw [foldl_cleanupResourceHandoff_leases] at hl
    rw [List.mem_map] at hl
    rcases hl with ⟨orig, _, rfl⟩
    cases hcond : (orig.status.isLive && (orig.borrower == agentAddr)) with
    | true =>
      simp only [↓reduceIte]
      rfl
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hbor
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hst : orig.status.isLive with
      | false => rfl
      | true =>
        simp [hst, hbor] at hcond
  · apply foldl_cleanupResourceHandoff_bench_activeHolder_ne
    by_cases hbh : rp.bench.activeHolder? = some agentAddr
    · simp [hbh]
    · have hbeq : (rp.bench.activeHolder? == some agentAddr) = false := beq_false_of_ne hbh
      simp [hbeq, hbh]

/-- Housekeeping services (`isHousekeeping = true`) ALWAYS keep their full `baseWeight` regardless
    of whether quiet-benchmark mode is active. -/
theorem effectiveFuelWeight_housekeeping_invariant
    (rp : ResourcePool) (addr : String) (baseWeight : Nat) :
    effectiveFuelWeight rp addr true baseWeight = baseWeight := by
  unfold effectiveFuelWeight
  cases rp.bench.active <;> rfl

/-- Theorem 11: Activating quiet-benchmark mode NEVER overlaps reserved housekeeping cores,
    preserves `housekeepingMask`, and NEVER throttles housekeeping fuel weight. -/
theorem benchQuiet_preserves_housekeeping_cores
    (rp : ResourcePool) (actor : Principal) (exclusiveCoreMask : Nat)
    (rp' : ResourcePool) (att : BenchAttestation)
    (hok : activateBench rp actor exclusiveCoreMask = .ok (rp', att))
    (hkAddr : String) (baseWeight : Nat) :
    (att.exclusiveCoreMask &&& rp.housekeepingMask) = 0 ∧
    (rp'.bench.exclusiveCoreMask &&& rp'.housekeepingMask) = 0 ∧
    rp'.housekeepingMask = rp.housekeepingMask ∧
    effectiveFuelWeight rp' hkAddr true baseWeight = baseWeight := by
  unfold activateBench at hok
  cases heff : effectiveHolder? rp .bench with
  | none => simp [heff] at hok
  | some holder =>
    simp only [heff] at hok
    split at hok
    · cases hok
    · split at hok
      · cases hok
      · rename_i _ hhk
        cases hok
        have hhkZero : (exclusiveCoreMask &&& rp.housekeepingMask) = 0 := by
          simpa [bne_iff_ne] using hhk
        exact ⟨hhkZero, hhkZero, rfl,
          effectiveFuelWeight_housekeeping_invariant _ hkAddr baseWeight⟩

end IxDE.Server.ResourceMail
