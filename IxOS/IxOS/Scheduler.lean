import IxOS.Types

/-!
# Cooperative M:N Fuel-Metered Scheduler (`IxOS.Scheduler`)

Models Go-style cooperative multi-threading across `numCores` worker OS threads / CPU cores
driven by compiler-inserted fuel safepoints at function prologues and loop back-edges
(matching `IxCC.Ring0.UpperHalf.runFuelMetered`):

- Each SIP has a lifecycle state (`SipState`: `.runnable`, `.running coreId`, `.blockedRecv`,
  `.blockedSend`, `.exited`, `.killed`);
- A FIFO `runQueue : List SipId` provides deterministic round-robin scheduling;
- On `yieldFuel`, the running SIP releases its core, refreshes its fuel budget, and moves
  to the tail of `runQueue` so every other runnable SIP gets scheduled before it runs again;
- `CoreExclusive` guarantees that at most one SIP runs on any given core at any instant.
-/

set_option autoImplicit false

namespace IxOS

/-- Lifecycle state of a SIP inside the cooperative M:N scheduler. -/
inductive SipState where
  | runnable
  | running (core : CoreId)
  | blockedRecv (chan : ChanId)
  | blockedRecvAny (chans : List ChanId)
  | blockedSend (chan : ChanId)
  | exited (code : UInt8)
  | killed (reason : KillReason)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Whether a SIP state is waiting to receive on channel `cid` (single or multi-channel wait). -/
def SipState.isBlockedOnRecv (cid : ChanId) : SipState → Bool
  | .blockedRecv c => c == cid
  | .blockedRecvAny cs => cs.contains cid
  | _ => false

/-- Whether a SIP state is blocked on either end of channel `cid`. -/
def SipState.isBlockedOnChan (cid : ChanId) : SipState → Bool
  | .blockedRecv c => c == cid
  | .blockedRecvAny cs => cs.contains cid
  | .blockedSend c => c == cid
  | _ => false

/-- Whether a `SipState` is terminal (cannot be scheduled again). -/
def SipState.isTerminal : SipState → Bool
  | .exited _ | .killed _ => true
  | _ => false

/-- Per-SIP scheduler and execution record owned by the IxOS monitor. -/
structure SipRecord where
  id            : SipId
  codeId        : CodeId
  state         : SipState
  fuelBudget    : Nat
  fuelRemaining : Nat
  stackBase     : UInt64
  stackSize     : Nat
  account       : AccountId := 0
  entryAddr     : Digest := Digest.ofNats 0 0 0 0
  caps          : List SipCap := []
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Scheduler table tracking all SIP records, the round-robin runnable queue, and worker cores. -/
structure SchedState where
  sips      : List SipRecord
  nextSipId : Nat
  runQueue  : List SipId
  numCores  : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

namespace SchedState

/-- Create an empty scheduler with `numCores` worker cores (at least 1). -/
def empty (numCores : Nat) : SchedState :=
  { sips := [], nextSipId := 0, runQueue := [], numCores := max 1 numCores }

/-- Look up a SIP record by `SipId`. -/
def findSip? (sc : SchedState) (sid : SipId) : Option SipRecord :=
  sc.sips.find? (fun s => s.id == sid)

/-- Check whether `core` currently has a SIP running on it. -/
def coreBusy (sc : SchedState) (core : CoreId) : Bool :=
  sc.sips.any fun s => s.state == .running core

/-- Update a single SIP record by `SipId`. -/
def updateSip (sips : List SipRecord) (sid : SipId) (f : SipRecord → SipRecord) : List SipRecord :=
  sips.map fun s => if s.id == sid then f s else s

/-- Append `sid` to `runQueue` if not already present (preserving FIFO fairness). -/
def pushRunnable (q : List SipId) (sid : SipId) : List SipId :=
  if q.contains sid then q else q ++ [sid]

/-- Remove all occurrences of `sid` from `runQueue`. -/
def removeFromQueue (q : List SipId) (sid : SipId) : List SipId :=
  q.filter fun x => x != sid

/-- Spawn a fresh runnable SIP into `account` running `entryAddr` inside `codeId` with
explicit Monitor control-plane capabilities `caps`, and append it to `runQueue`. -/
def spawnInAccountWithCaps (sc : SchedState) (codeId : CodeId) (account : AccountId)
    (entryAddr : Digest) (caps : List SipCap) (fuelBudget : Nat) (stackBase : UInt64)
    (stackSize : Nat) : Option (SipId × SchedState) :=
  if fuelBudget == 0 || stackSize == 0 then none
  else
    let sid := sc.nextSipId
    let entry : SipRecord :=
      { id := sid
        codeId := codeId
        state := .runnable
        fuelBudget := fuelBudget
        fuelRemaining := fuelBudget
        stackBase := stackBase
        stackSize := stackSize
        account := account
        entryAddr := entryAddr
        caps := caps }
    some (sid, { sc with
      sips := entry :: sc.sips
      nextSipId := sid + 1
      runQueue := sc.runQueue ++ [sid] })

/-- Spawn a fresh runnable SIP into `account` running `entryAddr` inside `codeId`
with empty control-plane capabilities (`[]`), and append it to `runQueue`. -/
def spawnInAccount (sc : SchedState) (codeId : CodeId) (account : AccountId)
    (entryAddr : Digest) (fuelBudget : Nat) (stackBase : UInt64) (stackSize : Nat) :
    Option (SipId × SchedState) :=
  sc.spawnInAccountWithCaps codeId account entryAddr [] fuelBudget stackBase stackSize

/-- Spawn a host-bootstrapped runnable SIP into default account `0` with
`SipCap.rootAccountCaps 0` and append it to `runQueue`. -/
def spawn (sc : SchedState) (codeId : CodeId) (fuelBudget : Nat) (stackBase : UInt64)
    (stackSize : Nat) : Option (SipId × SchedState) :=
  sc.spawnInAccountWithCaps codeId 0 (Digest.ofNats 0 0 0 0) (SipCap.rootAccountCaps 0)
    fuelBudget stackBase stackSize

/-- Permanently attenuate a live SIP's control-plane capabilities by removing every capability
in `dropList` from `rec.caps`. Refuses unknown or terminal SIPs. -/
def dropSipCaps (sc : SchedState) (sid : SipId) (dropList : List SipCap) :
    Option (List SipCap × SchedState) :=
  match sc.findSip? sid with
  | none => none
  | some rec =>
    if rec.state.isTerminal then none
    else
      let newCaps := rec.caps.filter fun c => !dropList.contains c
      let sips' := updateSip sc.sips sid fun r => { r with caps := newCaps }
      some (newCaps, { sc with sips := sips' })

/-- Pop the head of `runQueue` and dispatch it onto idle worker `core`. -/
def dispatch (sc : SchedState) (core : CoreId) : Option (SipId × SchedState) :=
  if core ≥ sc.numCores || sc.coreBusy core then none
  else
    match sc.runQueue with
    | [] => none
    | sid :: rest =>
      match sc.findSip? sid with
      | some rec =>
        if rec.state == .runnable then
          let sips' := updateSip sc.sips sid fun r =>
            { r with state := .running core, fuelRemaining := r.fuelBudget }
          some (sid, { sc with sips := sips', runQueue := rest })
        else none
      | none => none

/-- Cooperative yield when a running SIP hits a compiler-inserted fuel safepoint (`fuel = 0`):
transitions `sip` from `.running core` to `.runnable`, refreshes `fuelRemaining`, and places
`sip` at the **tail** of `runQueue` for round-robin fairness. -/
def yieldFuel (sc : SchedState) (core : CoreId) (sid : SipId) : Option SchedState :=
  match sc.findSip? sid with
  | some rec =>
    if rec.state == .running core then
      let sips' := updateSip sc.sips sid fun r =>
        { r with state := .runnable, fuelRemaining := r.fuelBudget }
      some { sc with sips := sips', runQueue := pushRunnable (removeFromQueue sc.runQueue sid) sid }
    else none
  | none => none

/-- Park a running SIP in `.blockedRecv cid` (releasing its core). -/
def blockRecv (sc : SchedState) (sid : SipId) (cid : ChanId) : Option SchedState :=
  match sc.findSip? sid with
  | some rec =>
    match rec.state with
    | .running _ =>
      let sips' := updateSip sc.sips sid fun r => { r with state := .blockedRecv cid }
      some { sc with sips := sips', runQueue := removeFromQueue sc.runQueue sid }
    | _ => none
  | none => none

/-- Park a running SIP in `.blockedRecvAny cids` (releasing its core until any channel in
`cids` receives a message or closes). -/
def blockRecvAny (sc : SchedState) (sid : SipId) (cids : List ChanId) : Option SchedState :=
  match sc.findSip? sid with
  | some rec =>
    match rec.state with
    | .running _ =>
      let sips' := updateSip sc.sips sid fun r => { r with state := .blockedRecvAny cids }
      some { sc with sips := sips', runQueue := removeFromQueue sc.runQueue sid }
    | _ => none
  | none => none

/-- Wake a SIP if it is currently parked in `.blockedRecv cid` or `.blockedRecvAny cids`
containing `cid`, moving it back to `.runnable` at the tail of `runQueue`. -/
def wakeBlockedRecv (sc : SchedState) (sid : SipId) (cid : ChanId) : SchedState :=
  match sc.findSip? sid with
  | some rec =>
    if rec.state.isBlockedOnRecv cid then
      let sips' := updateSip sc.sips sid fun r => { r with state := .runnable }
      { sc with sips := sips', runQueue := pushRunnable sc.runQueue sid }
    else sc
  | none => sc

/-- Wake any SIP blocked on `cid` (`.blockedRecv`, `.blockedRecvAny`, or `.blockedSend`) when
a channel is closed. -/
def wakeChannelClosed (sc : SchedState) (cid : ChanId) : SchedState :=
  let toWake := (sc.sips.filter fun r => r.state.isBlockedOnChan cid).map (·.id)
  let sips' := sc.sips.map fun r =>
    if r.state.isBlockedOnChan cid then
      { r with state := .runnable }
    else r
  let q' := toWake.foldl pushRunnable sc.runQueue
  { sc with sips := sips', runQueue := q' }

/-- Mark a SIP terminal (`.exited code` or `.killed reason`), clear its control-plane
capabilities, and remove it from `runQueue`. -/
def terminateSip (sc : SchedState) (sid : SipId) (finalState : SipState) : Option SchedState :=
  if !finalState.isTerminal then none
  else
    match sc.findSip? sid with
    | none => none
    | some _ =>
      let sips' := updateSip sc.sips sid fun r =>
        { r with state := finalState, fuelRemaining := 0, caps := [] }
      some { sc with sips := sips', runQueue := removeFromQueue sc.runQueue sid }

/-! ## Scheduler Invariants -/

/-- At most one SIP is `.running core` on any worker core `core`, and every running SIP's
core index is `< numCores`. -/
structure CoreExclusive (sc : SchedState) : Prop where
  coreLt : ∀ r ∈ sc.sips, ∀ c, r.state = .running c → c < sc.numCores
  uniquePerCore : ∀ r₁ ∈ sc.sips, ∀ r₂ ∈ sc.sips, ∀ c,
    r₁.state = .running c → r₂.state = .running c → r₁.id = r₂.id

/-- Complete scheduler well-formedness invariant. -/
structure WellFormed (sc : SchedState) : Prop where
  idsNodup : (sc.sips.map (·.id)).Nodup
  idsLt : ∀ r ∈ sc.sips, r.id < sc.nextSipId
  queueNodup : sc.runQueue.Nodup
  queueRunnable : ∀ sid ∈ sc.runQueue, ∃ r ∈ sc.sips, r.id = sid ∧ r.state = .runnable
  coreExcl : CoreExclusive sc
  fuelPos : ∀ r ∈ sc.sips, 0 < r.fuelBudget

end SchedState

end IxOS
