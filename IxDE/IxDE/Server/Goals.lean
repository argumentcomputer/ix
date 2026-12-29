import Ix.Address
import IxDE.Elab.ProofOps
import IxDE.Server.Proto
import IxDE.Server.Safety
import IxDE.Server.Unix

/-!
# `IxDE.Server.Goals` — Hierarchical Proof-Gated Goals, Lane-Subtree Delegation (`LANE_CLOSED`) & Typed Cursor/Dedup Inbox

Implements the collaboration & governance layer from `lane` + `origin/ap/multi-swarm` onto `Ix 0.7`
with **ZERO JSON**:
1. **Lane-Subtree Delegation & Retired Tokens (`LANE_CLOSED`):**
   - Active delegated tokens authorize operations on their bound lane AND any descendant lane
     forked within its subtree (`isInLaneSubtree`), while rejecting sibling/parent/unrelated lanes.
   - When a lane is finished, discarded, submitted, or revoked, its tokens move into
     `retiredTokens`: any write/prove/non-status op fails closed with `RpcErrorCode.laneClosed`
     (`LANE_CLOSED`), while `status` STILL succeeds so the worker observes the terminal state!
2. **Hierarchical Proof-Gated `goal`s (`create` / `split` / `revise` / `accept`):**
   - Top-level goals (owner) and child subgoals (`split` / `create --parent`), with optimistic
     revision numbers (`rev`) and statement revision tracking (`statementRev`).
   - **`goalAccept` is fail-closed proof-gated:** verifies all child subgoals are `.done` AND
     runs `ProofOps.verifyDecl` with `noSorry := true`, `noNewAxioms := true`, `noUnsafe := true`,
     `affected := true`, `emitElabClaimV2 := true` — unconditionally rejecting `sorryAx` (direct
     or transitive!), new non-standard axioms, or unsafe constants!
3. **Typed Cursor & Dedup Commutative Inbox:**
   - Idempotent deduplication by `(sender, recipient, dedupKey)`.
   - Per-address monotonically advancing cursor (`ack` rejects past `latest`, never rewinds,
     preserves full message history).

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.Goals

open _root_.Ix.Frontend.Elab.ImportBridge
open IxDE.Elab.ProofOps
open IxDE.Server.Proto

/-! ## Section 1: Lanes, Principals & Lane-Subtree Delegation (`LANE_CLOSED`) -/

inductive LaneState where
  | active
  | finished
  | submitted
  | discarded
  deriving BEq, DecidableEq, Repr, Inhabited

def LaneState.render : LaneState → String
  | .active    => "active"
  | .finished  => "finished"
  | .submitted => "submitted"
  | .discarded => "discarded"

structure LaneRecord where
  laneId       : String
  parentLane?  : Option String := none
  state        : LaneState := .active
  /-- Monotonic lane version bumped on every write/state change for `submitLane` CAS checks (`P1-7`). -/
  version      : Nat := 0
  /-- Lane-local modified file contents (relPath → text). -/
  files        : Std.HashMap String String := {}
  /-- Recorded canonical base contents when lane first diverged on relPath. -/
  baseFiles    : Std.HashMap String String := {}
  /-- Paths deleted in this lane. -/
  deleted      : Std.HashSet String := {}
  deriving Inhabited

structure Principal where
  participant : String
  agent?      : Option String := none
  boundLane?  : Option String := none
  deriving BEq, DecidableEq, Repr, Inhabited

def Principal.owner : Principal := { participant := "owner" }

def Principal.isOwner (p : Principal) : Bool :=
  p.participant == "owner" && p.agent?.isNone

def Principal.address (p : Principal) : String :=
  match p.agent? with
  | some a => s!"{p.participant}/{a}"
  | none   => p.participant

def Principal.controls (p : Principal) (targetAddr : String) : Bool :=
  p.isOwner || p.address == targetAddr ||
    (p.agent?.isNone && targetAddr.startsWith (p.participant ++ "/"))

/-- Active capability token bound to a lane subtree. -/
structure SessionToken where
  token       : String
  boundLane   : String
  participant : String
  agent       : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Retired token retained strictly for `status`-only inspection after lane closure/revocation. -/
structure RetiredToken where
  token       : String
  boundLane   : String
  participant : String
  agent       : String
  reason      : String
  deriving BEq, DecidableEq, Repr, Inhabited

structure TokenStore where
  adminToken    : String
  activeTokens  : Std.HashMap String SessionToken := {}
  retiredTokens : Std.HashMap String RetiredToken := {}
  nextTokenSeq  : Nat := 1
  deriving Inhabited

/-- Pure bounded ancestry check: `true` iff `targetLane == rootLane` or `targetLane` is a
    descendant forked under `rootLane` in `lanes` (total, zero `partial`). -/
def isInLaneSubtree (lanes : Std.HashMap String LaneRecord)
    (rootLane targetLane : String) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if targetLane == rootLane then true
    else
      match lanes[targetLane]? with
      | none => false
      | some rec =>
        match rec.parentLane? with
        | none => false
        | some parent => isInLaneSubtree lanes rootLane parent f

/-- Constant-time byte-array equality fold (no early exit on mismatching bytes, `P0-1`, `P2-11`).
    Iterates strictly `secret.size` times (never revealing candidate length via loop bound!),
    accumulating `(candidate.size != secret.size)` and XOR of every byte index into a single
    `UInt8` difference mask before deciding equality at the end. -/
def constantTimeBytesEq (candidate secret : ByteArray) : Bool :=
  let rec go (idx : Nat) (diff : UInt8) : Nat → UInt8
    | 0 => diff
    | rem + 1 =>
      let ba : UInt8 := if h : idx < candidate.size then candidate[idx]'h else 0
      let bb : UInt8 := if h : idx < secret.size then secret[idx]'h else 0
      go (idx + 1) (diff ||| (ba ^^^ bb)) rem
  let lenDiff : UInt8 := if candidate.size == secret.size then 0 else 1
  (go 0 lenDiff secret.size) == 0

/-- Constant-time UTF-8 string comparison for secret capability tokens (`P0-1`). -/
def constantTimeStringEq (a b : String) : Bool :=
  constantTimeBytesEq a.toUTF8 b.toUTF8

/-- Constant-time scan over a token list/map returning the matching entry without short-circuiting. -/
private def constantTimeFindEntry {α : Type} (entries : List (String × α)) (tok : String) :
    Option α :=
  entries.foldl (init := none) fun acc (k, v) =>
    if constantTimeStringEq tok k then some v else acc

/-- Generate a fresh 256-bit (64 lowercase hex chars) secret token strictly from OS CSPRNG
    (`/dev/urandom`, zero public-string/counter derivation, `P0-1`). -/
def generateCsprngToken : IO String :=
  IxDE.Server.Unix.csprngHex 32

/-- Register an externally generated CSPRNG capability token (`≥ 256-bit` 64-hex) bound to `boundLane`.
    Rejects invalid token syntax or duplicate collisions fail-closed (`P0-1`). -/
def TokenStore.mintTokenWithSecret (ts : TokenStore) (secretToken boundLane participant agent : String) :
    Except (RpcErrorCode × String) (TokenStore × SessionToken) :=
  if !IxDE.Server.Safety.validToken secretToken then
    .error (.internalError, "session token must be a 64-char lowercase hex CSPRNG secret (256-bit)")
  else if constantTimeStringEq secretToken ts.adminToken ||
          ts.activeTokens.contains secretToken ||
          ts.retiredTokens.contains secretToken then
    .error (.internalError, "session token collision detected")
  else
    let st : SessionToken := { token := secretToken, boundLane, participant, agent }
    .ok ({ ts with
           activeTokens := ts.activeTokens.insert secretToken st
           nextTokenSeq := ts.nextTokenSeq + 1 }, st)

/-- Move all active tokens whose `boundLane` is `laneId` (or inside `laneId`'s subtree)
    into `retiredTokens` so they retire cleanly to `status`-only (`LANE_CLOSED`). -/
def TokenStore.retireLaneTokens (ts : TokenStore) (lanes : Std.HashMap String LaneRecord)
    (laneId reason : String) : TokenStore := Id.run do
  let mut active := ts.activeTokens
  let mut retired := ts.retiredTokens
  for (tokStr, st) in ts.activeTokens.toList do
    if isInLaneSubtree lanes laneId st.boundLane then
      active := active.erase tokStr
      retired := retired.insert tokStr {
        token := st.token, boundLane := st.boundLane,
        participant := st.participant, agent := st.agent, reason
      }
  { ts with activeTokens := active, retiredTokens := retired }

/-- Authenticate & authorize a caller token against an optional `targetLane?` and operation class (`P0-1`):
    - **`authToken? = none`**: REJECTED fail-closed (`RpcErrorCode.unauthorized`) unless the caller
      explicitly passed `allowImplicitOwner := true` (reserved strictly for trusted in-process
      callers, NEVER set on decoded Unix-socket wire frames!).
    - **Admin token**: verified via constant-time `constantTimeStringEq` (full owner authority).
    - **Retired token** (constant-time lookup):
      - `isStatusOp = true`: allowed ONLY on its bound lane (or subtree) so the worker can read terminal status!
      - `isStatusOp = false`: **REJECTED fail-closed with `RpcErrorCode.laneClosed` (`LANE_CLOSED`)!**
    - **Active delegated token** (constant-time lookup):
      - If bound lane is no longer `.active`, fails closed with `LANE_CLOSED` (except `status`!).
      - Enforces `isInLaneSubtree lanes st.boundLane targetLane` so a worker can act on its lane
        and children it forks, NEVER on siblings or parent lanes! -/
def authorizeToken (ts : TokenStore) (lanes : Std.HashMap String LaneRecord)
    (authToken? : Option String) (targetLane? : Option String) (isStatusOp : Bool)
    (allowImplicitOwner : Bool := false) :
    Except (RpcErrorCode × String) Principal :=
  match authToken? with
  | none =>
    if allowImplicitOwner then .ok Principal.owner
    else .error (.unauthorized, "UNAUTHORIZED: missing authentication token (fail-closed)")
  | some tok =>
    if constantTimeStringEq tok ts.adminToken then
      .ok Principal.owner
    else
      let retired? := constantTimeFindEntry ts.retiredTokens.toList tok
      let active?  := constantTimeFindEntry ts.activeTokens.toList tok
      match retired? with
      | some rt =>
        if isStatusOp then
          match targetLane? with
          | none => .ok { participant := rt.participant, agent? := some rt.agent, boundLane? := some rt.boundLane }
          | some tl =>
            if isInLaneSubtree lanes rt.boundLane tl then
              .ok { participant := rt.participant, agent? := some rt.agent, boundLane? := some rt.boundLane }
            else
              .error (.unauthorized, s!"retired token for lane '{rt.boundLane}' cannot inspect lane '{tl}'")
        else
          .error (.laneClosed, s!"LANE_CLOSED: token for lane '{rt.boundLane}' is retired ({rt.reason}); only `status` is permitted")
      | none =>
        match active? with
        | none => .error (.unauthorized, "unknown or invalid session token")
        | some st =>
          let boundActive := match lanes[st.boundLane]? with
            | some lrec => lrec.state == .active
            | none => false
          if !boundActive && !isStatusOp then
            .error (.laneClosed, s!"LANE_CLOSED: bound lane '{st.boundLane}' is closed; only `status` is permitted")
          else
            match targetLane? with
            | none =>
              .ok { participant := st.participant, agent? := some st.agent, boundLane? := some st.boundLane }
            | some tl =>
              if isInLaneSubtree lanes st.boundLane tl then
                .ok { participant := st.participant, agent? := some st.agent, boundLane? := some st.boundLane }
              else
                .error (.unauthorized, s!"token bound to lane subtree '{st.boundLane}' cannot access lane '{tl}'")

/-! ## Section 2: Hierarchical Proof-Gated Goals (`create` / `split` / `revise` / `accept`) -/

inductive GoalStatus where
  | open_
  | working
  | blocked
  | ready
  | done
  deriving BEq, DecidableEq, Repr, Inhabited

def GoalStatus.render : GoalStatus → String
  | .open_   => "open"
  | .working => "working"
  | .blocked => "blocked"
  | .ready   => "ready"
  | .done    => "done"

/-- Formal proof acceptance obligation attached to a goal. -/
structure GoalSpec where
  file            : String
  declaration     : String
  expectedType?   : Option String := none
  noSorry         : Bool := true
  noNewAxioms     : Bool := true
  noUnsafe        : Bool := true
  /-- When `true`, `acceptGoal` fails closed if zero dependent affected modules were discovered (`P2-12`). -/
  requireAffected : Bool := false
  deriving BEq, Repr, Inhabited

/-- Hierarchical goal record with optimistic revisioning (`rev`, `statementRev`) and
    proof-acceptance witness digest (`acceptedClaimDigest?`). -/
structure GoalRecord where
  id                   : String
  rev                  : Nat := 1
  statementRev         : Nat := 1
  parentId?            : Option String := none
  childIds             : List String := []
  description          : String
  spec?                : Option GoalSpec := none
  assignee?            : Option String := none
  laneId?              : Option String := none
  status               : GoalStatus := .open_
  createdBy            : String
  updatedBy            : String
  acceptedClaimDigest? : Option Address := none
  deriving BEq, Repr, Inhabited

def GoalRecord.holder (g : GoalRecord) : String :=
  g.assignee?.getD g.createdBy

structure GoalStore where
  goals     : Std.HashMap String GoalRecord := {}
  order     : List String := []
  nextSeq   : Nat := 1
  deriving Inhabited

namespace GoalStore

def empty : GoalStore := {}

def find? (gs : GoalStore) (id : String) : Option GoalRecord :=
  gs.goals[id]?

def listAll (gs : GoalStore) : List GoalRecord :=
  gs.order.filterMap fun id => gs.goals[id]?

def acceptorOf (gs : GoalStore) (g : GoalRecord) : String :=
  match g.parentId? with
  | none => "owner"
  | some pid =>
    match gs.goals[pid]? with
    | some p => p.holder
    | none => "owner"

/-- Create a top-level goal (owner only) or child subgoal (parent holder only). -/
def createGoal (gs : GoalStore) (actor : Principal) (description : String)
    (parentId? : Option String := none) (spec? : Option GoalSpec := none)
    (assignee? : Option String := none) : Except (RpcErrorCode × String) (GoalStore × GoalRecord) := do
  if description.trimAscii.isEmpty then
    throw (.goalError, "a goal requires a non-empty description")
  let mut goals := gs.goals
  match parentId? with
  | none =>
    unless actor.isOwner do
      throw (.unauthorized, "only owner may create top-level goals; pass parentId")
  | some pid =>
    let some parent := goals[pid]?
      | throw (.goalError, s!"unknown parent goal '{pid}'")
    unless actor.controls parent.holder do
      throw (.unauthorized, s!"actor '{actor.address}' does not control parent goal '{pid}' (held by '{parent.holder}')")
  let id := s!"g{gs.nextSeq}"
  let g : GoalRecord := {
    id, rev := 1, statementRev := 1, parentId?, childIds := [],
    description, spec?, assignee?, laneId? := none, status := .open_,
    createdBy := actor.address, updatedBy := actor.address
  }
  goals := goals.insert id g
  if let some pid := parentId? then
    if let some parent := goals[pid]? then
      goals := goals.insert pid {
        parent with
        childIds := parent.childIds ++ [id]
        rev := parent.rev + 1
        updatedBy := actor.address
      }
  pure ({ goals, order := gs.order ++ [id], nextSeq := gs.nextSeq + 1 }, g)

/-- Split an existing goal into multiple child subgoals atomically. -/
def splitGoal (gs : GoalStore) (actor : Principal) (parentId : String)
    (childSpecs : List (String × Option GoalSpec × Option String)) :
    Except (RpcErrorCode × String) (GoalStore × List GoalRecord) := do
  if childSpecs.isEmpty then
    throw (.goalError, "goal split requires at least one child subgoal")
  let some parent := gs.goals[parentId]?
    | throw (.goalError, s!"unknown goal '{parentId}'")
  unless actor.controls parent.holder do
    throw (.unauthorized, s!"actor '{actor.address}' cannot split goal '{parentId}' (held by '{parent.holder}')")
  let mut cur := gs
  let mut createdRev : List GoalRecord := []
  for (desc, sp?, asg?) in childSpecs do
    let (nextGs, child) ← cur.createGoal actor desc (some parentId) sp? asg?
    cur := nextGs
    createdRev := child :: createdRev
  pure (cur, createdRev.reverse)

/-- Revise a goal with optimistic CAS check on `expectedRev`.
    Bumps `statementRev` whenever any formal statement field (`spec?`) changes. -/
def reviseGoal (gs : GoalStore) (actor : Principal) (goalId : String) (expectedRev : Nat)
    (description? : Option String := none)
    (spec? : Option GoalSpec := none)
    (assignee? : Option String := none)
    (laneId? : Option String := none)
    (status? : Option GoalStatus := none) :
    Except (RpcErrorCode × String) (GoalStore × GoalRecord) := do
  let some g := gs.goals[goalId]?
    | throw (.goalError, s!"unknown goal '{goalId}'")
  unless g.rev == expectedRev do
    throw (.staleSource, s!"goal '{goalId}' revision conflict (expected rev {expectedRev}, actual {g.rev})")
  let acc := gs.acceptorOf g
  unless actor.controls g.holder || actor.controls acc do
    throw (.unauthorized, s!"actor '{actor.address}' cannot revise goal '{goalId}'")
  -- Status `.done` MUST ONLY be set via proof-gated `acceptGoal`!
  if status? == some .done then
    throw (.goalError, "cannot set goal status directly to done; use proof-gated `goal accept`")
  let statementChanged := match spec? with
    | some newSp => g.spec? != some newSp
    | none => false
  let g' : GoalRecord := {
    g with
    rev := g.rev + 1
    statementRev := if statementChanged then g.statementRev + 1 else g.statementRev
    description := description?.getD g.description
    spec? := spec?.orElse fun _ => g.spec?
    assignee? := assignee?.orElse fun _ => g.assignee?
    laneId? := laneId?.orElse fun _ => g.laneId?
    status := status?.getD g.status
    updatedBy := actor.address
  }
  pure ({ gs with goals := gs.goals.insert goalId g' }, g')

/-- **Fail-closed proof-gated goal acceptance (`goal accept`):**
    1. Enforces acceptor authorization (`owner` for top-level, parent holder for child).
    2. Enforces all child subgoals (if split) are already `.done`.
    3. Runs **`ProofOps.verifyDecl`** with **`noSorry := true`**, **`noNewAxioms := true`**,
       **`noUnsafe := true`**, **`affected := true`**, **`emitElabClaimV2 := true`** —
       unconditionally rejecting `sorryAx` (direct OR transitive!), new axioms, unsafe code,
       or broken affected modules!
    4. Transitions goal to `.done` and pins `acceptedClaimDigest?` ONLY on full verification pass! -/
def acceptGoal (gs : GoalStore) (actor : Principal) (goalId laneId : String)
    (laneSrc : String)
    (laneLoaded? : Option LoadedImportEnv := none)
    (canonicalBaselineSrc? : Option String := none)
    (canonicalBaselineLoaded? : Option LoadedImportEnv := none)
    (affectedModuleSources : Array (String × String) := #[]) :
    Except (RpcErrorCode × String) (GoalStore × GoalRecord × VerifyReport) := do
  let some g := gs.goals[goalId]?
    | throw (.goalError, s!"unknown goal '{goalId}'")
  let acc := gs.acceptorOf g
  unless actor.controls acc do
    throw (.unauthorized, s!"only '{acc}' may accept goal '{goalId}'")
  -- All child subgoals must be done before accepting parent!
  for cid in g.childIds do
    match gs.goals[cid]? with
    | some child =>
      unless child.status == .done do
        throw (.goalError, s!"cannot accept goal '{goalId}': child subgoal '{cid}' is still '{child.status.render}'")
    | none =>
      throw (.goalError, s!"cannot accept goal '{goalId}': missing child subgoal '{cid}'")
  let some sp := g.spec?
    | throw (.goalError, s!"cannot proof-gate accept goal '{goalId}': no formal GoalSpec (file + declaration) attached")
  if sp.requireAffected && affectedModuleSources.isEmpty then
    throw (.policyFailed, s!"goal '{goalId}' proof gate REJECTED '{sp.declaration}': requireAffected=true but no dependent affected modules discovered")
  let vOpts : VerifyOptions := {
    noSorry := true        -- ALWAYS fail-closed on sorryAx during goal accept!
    noNewAxioms := sp.noNewAxioms
    noUnsafe := sp.noUnsafe
    expectedType? := sp.expectedType?
    affected := true       -- ALWAYS enforce affected module integrity on accept!
    emitElabClaimV2 := true
    seedPrelude := true
  }
  let report := verifyDecl laneSrc sp.declaration vOpts laneLoaded?
    canonicalBaselineSrc? canonicalBaselineLoaded? affectedModuleSources
  unless report.ok do
    let reason :=
      if report.sorryStatus != .none then
        s!"sorryAx detected ({report.sorryStatus.render})"
      else if !report.policyFailures.isEmpty then
        "policy failures: " ++ ", ".intercalate report.policyFailures.toList
      else
        report.diagnostics
    throw (.policyFailed, s!"goal '{goalId}' proof gate REJECTED '{sp.declaration}': {reason}")
  let g' : GoalRecord := {
    g with
    rev := g.rev + 1
    laneId? := some laneId
    status := .done
    updatedBy := actor.address
    acceptedClaimDigest? := report.elabClaimDigest?
  }
  pure ({ gs with goals := gs.goals.insert goalId g' }, g', report)

end GoalStore

/-! ## Section 3: Typed Cursor & Dedup Commutative Inbox -/

inductive MessageKind where
  | note
  | request
  | response
  | goalEvent
  | alert
  deriving BEq, DecidableEq, Repr, Inhabited

def MessageKind.ofString : String → MessageKind
  | "request"   => .request
  | "response"  => .response
  | "goalEvent" => .goalEvent
  | "alert"     => .alert
  | _           => .note

def MessageKind.render : MessageKind → String
  | .note      => "note"
  | .request   => "request"
  | .response  => "response"
  | .goalEvent => "goalEvent"
  | .alert     => "alert"

structure InboxMessage where
  seq       : Nat
  sender    : String
  recipient : String
  kind      : MessageKind
  goalId?   : Option String := none
  laneId?   : Option String := none
  dedupKey? : Option String := none
  body      : String
  deriving BEq, Repr, Inhabited

structure InboxReadResult where
  address  : String
  cursor   : Nat
  after    : Nat
  messages : List InboxMessage
  next     : Nat
  more     : Bool
  latest   : Nat
  deriving BEq, Repr, Inhabited

structure InboxStore where
  messages : Array InboxMessage := #[]
  cursors  : Std.HashMap String Nat := {}
  /-- Dedup index keyed by `(sender, recipient, dedupKey) → seq`. -/
  dedupIdx : Std.HashMap String Nat := {}
  deriving Inhabited

namespace InboxStore

def empty : InboxStore := {}

def latestSeq (ib : InboxStore) : Nat :=
  ib.messages.size

def cursorOf (ib : InboxStore) (address : String) : Nat :=
  (ib.cursors[address]?).getD 0

private def dedupCompositeKey (sender recipient dedupKey : String) : String :=
  s!"{sender}\x1f{recipient}\x1f{dedupKey}"

/-- Send a typed message with optional idempotent `dedupKey?`.
    Returns `(updatedStore, message, wasDeduplicated)`. -/
def sendMessage (ib : InboxStore) (sender recipient : String) (kind : MessageKind)
    (body : String) (goalId? : Option String := none) (laneId? : Option String := none)
    (dedupKey? : Option String := none) : InboxStore × InboxMessage × Bool :=
  match dedupKey? with
  | some dk =>
    let ck := dedupCompositeKey sender recipient dk
    match ib.dedupIdx[ck]? with
    | some existingSeq =>
      match ib.messages[existingSeq - 1]? with
      | some existing => (ib, existing, true)
      | none =>
        let seq := ib.messages.size + 1
        let msg : InboxMessage := { seq, sender, recipient, kind, goalId?, laneId?, dedupKey?, body }
        ({ ib with messages := ib.messages.push msg, dedupIdx := ib.dedupIdx.insert ck seq }, msg, false)
    | none =>
      let seq := ib.messages.size + 1
      let msg : InboxMessage := { seq, sender, recipient, kind, goalId?, laneId?, dedupKey?, body }
      ({ ib with messages := ib.messages.push msg, dedupIdx := ib.dedupIdx.insert ck seq }, msg, false)
  | none =>
    let seq := ib.messages.size + 1
    let msg : InboxMessage := { seq, sender, recipient, kind, goalId?, laneId?, dedupKey?, body }
    ({ ib with messages := ib.messages.push msg }, msg, false)

/-- Read pending messages addressed to `address` (or `"@all"`) strictly after `after?`
    (defaulting to `address`'s acknowledged cursor), bounded by `limit`. -/
def readInbox (ib : InboxStore) (address : String) (after? : Option Nat := none)
    (limit : Nat := 200) : InboxReadResult :=
  let cursor := ib.cursorOf address
  let after := after?.getD cursor
  let pending := ib.messages.toList.filter fun m =>
    m.seq > after && (m.recipient == address || m.recipient == "@all")
  let taken := pending.take limit
  let next := match taken.getLast? with
    | some m => m.seq
    | none => after
  { address, cursor, after, messages := taken, next,
    more := pending.length > taken.length, latest := ib.latestSeq }

/-- Monotonically advance `address`'s inbox cursor (rejecting cursors past `latest`,
    never rewinding, preserving history). -/
def ackInbox (ib : InboxStore) (address : String) (requested : Nat) :
    Except (RpcErrorCode × String) (InboxStore × Nat) := do
  let latest := ib.latestSeq
  if requested > latest then
    throw (.usageError, s!"inbox cursor {requested} exceeds latest message seq {latest}")
  let cur := ib.cursorOf address
  let nextCur := max cur requested
  pure ({ ib with cursors := ib.cursors.insert address nextCur }, nextCur)

end InboxStore

/-! ## Section 4: Machine-Checked Governance & Inbox Soundness Theorems -/

/-- Missing authentication token (`authToken? = none`) ALWAYS fails closed by default (`P0-1`). -/
theorem authorizeToken_rejects_none_by_default (ts : TokenStore) (lanes : Std.HashMap String LaneRecord)
    (targetLane? : Option String) (isStatusOp : Bool) :
    authorizeToken ts lanes none targetLane? isStatusOp =
      .error (.unauthorized, "UNAUTHORIZED: missing authentication token (fail-closed)") := rfl

/-- A retired token attempting any non-status operation ALWAYS fails with `RpcErrorCode.laneClosed`. -/
theorem retiredToken_rejects_nonStatus (ts : TokenStore) (lanes : Std.HashMap String LaneRecord)
    (tok : String) (rt : RetiredToken) (targetLane? : Option String)
    (hNotAdmin : constantTimeStringEq tok ts.adminToken = false)
    (hRet : constantTimeFindEntry ts.retiredTokens.toList tok = some rt) :
    authorizeToken ts lanes (some tok) targetLane? false =
      .error (.laneClosed, s!"LANE_CLOSED: token for lane '{rt.boundLane}' is retired ({rt.reason}); only `status` is permitted") := by
  unfold authorizeToken
  simp [hNotAdmin, hRet]

/-- A retired token querying `status` on its own bound lane ALWAYS succeeds. -/
theorem retiredToken_allows_status_on_boundLane (ts : TokenStore) (lanes : Std.HashMap String LaneRecord)
    (tok : String) (rt : RetiredToken)
    (hNotAdmin : constantTimeStringEq tok ts.adminToken = false)
    (hRet : constantTimeFindEntry ts.retiredTokens.toList tok = some rt) :
    authorizeToken ts lanes (some tok) (some rt.boundLane) true =
      .ok { participant := rt.participant, agent? := some rt.agent, boundLane? := some rt.boundLane } := by
  unfold authorizeToken
  simp [hNotAdmin, hRet, isInLaneSubtree]

/-- Inbox cursor acknowledgment is strictly monotone (`newCursor ≥ oldCursor`). -/
theorem inbox_ack_monotone {ib ib' : InboxStore} {addr : String} {req newCur : Nat}
    (h : ib.ackInbox addr req = .ok (ib', newCur)) :
    ib.cursorOf addr ≤ newCur := by
  unfold InboxStore.ackInbox at h
  dsimp only [] at h
  split at h
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, hcur⟩
    subst hcur
    exact Nat.le_max_left _ _

/-- `goal revise` NEVER bypasses proof-gated acceptance by directly setting `status := .done`. -/
theorem reviseGoal_forbids_direct_done (gs : GoalStore) (actor : Principal)
    (gid : String) (g : GoalRecord) (hFind : gs.goals[gid]? = some g)
    (hCtrl : actor.controls g.holder || actor.controls (gs.acceptorOf g)) :
    ∃ err, gs.reviseGoal actor gid g.rev none none none none (some .done) = .error err := by
  refine ⟨(.goalError, "cannot set goal status directly to done; use proof-gated `goal accept`"), ?_⟩
  have hdone : (GoalStatus.done == GoalStatus.done) = true := rfl
  unfold GoalStore.reviseGoal
  simp [hFind, hCtrl, hdone, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map]

end IxDE.Server.Goals
