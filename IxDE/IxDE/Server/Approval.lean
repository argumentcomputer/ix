import IxDE.Server.Proto
import IxDE.Server.Goals
import IxDE.Server.Fronts

/-!
# `IxDE.Server.Approval` — Owner-Approved Teammate↔Agent Interaction Gate (Phase 2)

Implements Arthur Paulino's core IxDE multi-teammate interaction requirement with fail-closed
governance and machine-checked soundness proofs (ZERO JSON, standard axioms only):

1. **Per-Front Approval Policy (`FrontApprovalPolicy`):**
   - `requireOwnerForAll` *(fail-closed default)*: every non-owner teammate interaction
     (`question`, `info`, `suggestion`, `request`) lands in the Front owner's pending approval
     queue and is NEVER delivered to the target agent until explicitly approved by the Front owner.
   - `autoApproveQuestions`: read-only `question` and `info` messages deliver immediately to the
     target agent, while steering `suggestion` and `request` messages still require owner approval.
   - `closed`: refuses all non-owner teammate interactions fail-closed with `.unauthorized`.
2. **Typed Interaction Kinds (`InteractionKind`):**
   `question` | `info` | `suggestion` | `request`.
3. **Fail-Closed Owner Approval (`canApproveFront` + `decideInteraction`):**
   - Only the server owner, a human owner session matching `fr.owner`, or a front manager
     (`FrontStore.canManageFront actor lanes fr.frontId`) may approve/reject or change policy.
   - Teammates and child agents attempting to self-approve or alter policy fail closed with
     `.unauthorized`; re-deciding an already-decided interaction fails closed!
4. **Machine-Checked Soundness Theorems (proved directly on the executed functions):**
   - `submitInteraction_pending_does_not_deliver_to_agent`
   - `submitInteraction_closed_rejects_teammate`
   - `decideInteraction_rejects_unauthorized`
   - `decideInteraction_rejects_already_decided`
   - `decideInteraction_reject_leaves_inbox_unchanged`
   - `setPolicy_rejects_unauthorized`

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.Approval

open IxDE.Server.Proto
open IxDE.Server.Goals
open IxDE.Server.Fronts

/-! ## Section 1: Policy, Interaction Kind, Status & Queue Types -/

inductive FrontApprovalPolicy where
  | requireOwnerForAll
  | autoApproveQuestions
  | closed
  deriving BEq, DecidableEq, Repr, Inhabited

def FrontApprovalPolicy.render : FrontApprovalPolicy → String
  | .requireOwnerForAll   => "require-owner"
  | .autoApproveQuestions => "auto-questions"
  | .closed               => "closed"

def FrontApprovalPolicy.ofString? : String → Option FrontApprovalPolicy
  | "require-owner"  => some .requireOwnerForAll
  | "auto-questions" => some .autoApproveQuestions
  | "closed"         => some .closed
  | _                => none

inductive InteractionKind where
  | question
  | info
  | suggestion
  | request
  deriving BEq, DecidableEq, Repr, Inhabited

def InteractionKind.render : InteractionKind → String
  | .question   => "question"
  | .info       => "info"
  | .suggestion => "suggestion"
  | .request    => "request"

def InteractionKind.ofString? : String → Option InteractionKind
  | "question"   => some .question
  | "info"       => some .info
  | "suggestion" => some .suggestion
  | "request"    => some .request
  | _            => none

/-- Read-only teammate interactions eligible for `autoApproveQuestions`. -/
def InteractionKind.isReadOnly : InteractionKind → Bool
  | .question | .info => true
  | .suggestion | .request => false

inductive ApprovalStatus where
  | pending
  | approved
  | rejected
  deriving BEq, DecidableEq, Repr, Inhabited

def ApprovalStatus.render : ApprovalStatus → String
  | .pending  => "pending"
  | .approved => "approved"
  | .rejected => "rejected"

/-- Single teammate↔agent interaction request tracked by `ApprovalQueue`. -/
structure InteractionRecord where
  id           : Nat
  frontId      : String
  targetAgent  : String
  targetAddr   : String
  sender       : String
  kind         : InteractionKind
  body         : String
  status       : ApprovalStatus
  decidedBy?   : Option String := none
  decisionNote : String := ""
  inboxSeq?    : Option Nat := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Approval queue & per-front policy store held inside `ServerInner`. -/
structure ApprovalQueue where
  policies : Std.HashMap String FrontApprovalPolicy := {}
  items    : Std.HashMap Nat InteractionRecord := {}
  order    : List Nat := []
  nextId   : Nat := 1
  deriving Inhabited

namespace ApprovalQueue

def empty : ApprovalQueue := {}

def policyOf (q : ApprovalQueue) (frontId : String) : FrontApprovalPolicy :=
  (q.policies[frontId]?).getD .requireOwnerForAll

def find? (q : ApprovalQueue) (id : Nat) : Option InteractionRecord :=
  q.items[id]?

def listAll (q : ApprovalQueue) (frontId? : Option String := none)
    (pendingOnly : Bool := false) : List InteractionRecord :=
  q.order.filterMap (fun id => q.items[id]?) |>.filter fun r =>
    let frontOk := match frontId? with | some fid => r.frontId == fid | none => true
    let pendOk := if pendingOnly then r.status == .pending else true
    frontOk && pendOk

def pendingCount (q : ApprovalQueue) (frontId? : Option String := none) : Nat :=
  (q.listAll frontId? true).length

/-! ## Section 2: Strict Owner-Approval Authorization -/

/-- True iff `actor` is authorized to approve/reject teammate interactions and configure
    approval policy for Front `fr`:
    - Server owner (`actor.isOwner`), OR
    - Human owner session matching `fr.owner` (`actor.participant == fr.owner && actor.agent?.isNone`), OR
    - Front-root manager (`FrontStore.canManageFront actor lanes fr.frontId`).
    Non-owner teammates and child agents on `fr` NEVER satisfy `canApproveFront`! -/
def canApproveFront (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (fr : FrontRecord) : Bool :=
  actor.isOwner ||
  (actor.participant == fr.owner && actor.agent?.isNone) ||
  FrontStore.canManageFront actor lanes fr.frontId

private def formatApprovedBody (rec : InteractionRecord) (approver note : String) : String :=
  let notePart := if note.isEmpty then "" else s!" (owner note: {note})"
  s!"[front:{rec.frontId} #{rec.id} {rec.kind.render} from {rec.sender}, approved by {approver}{notePart}] {rec.body}"

/-! ## Section 3: Pure Queue State Transitions -/

/-- Configure a Front's teammate interaction approval policy (owner / front-manager only). -/
def setPolicy (q : ApprovalQueue) (actor : Principal)
    (lanes : Std.HashMap String LaneRecord) (fr : FrontRecord)
    (policy : FrontApprovalPolicy) :
    Except (RpcErrorCode × String) ApprovalQueue :=
  if !canApproveFront actor lanes fr then
    .error (.unauthorized,
      s!"actor '{actor.address}' cannot change approval policy on front '{fr.frontId}'")
  else
    .ok { q with policies := q.policies.insert fr.frontId policy }

/-- Submit a teammate interaction targeting `targetAgent` on active Front `fr`.
    - Owner / front-manager interactions auto-approve and deliver directly to the agent's inbox.
    - Under `.closed`, non-owner teammates fail closed with `.unauthorized`.
    - Under `.autoApproveQuestions`, read-only (`question`/`info`) auto-approve; `suggestion`/`request`
      queue as `.pending` without delivering to the target agent!
    - Under `.requireOwnerForAll` (default), ALL non-owner teammate messages queue as `.pending`
      and NEVER enter the target agent's inbox until explicitly approved by the Front owner! -/
def submitInteraction (q : ApprovalQueue) (ib : InboxStore)
    (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (fr : FrontRecord) (targetAgent : String) (kind : InteractionKind) (body : String) :
    Except (RpcErrorCode × String) (ApprovalQueue × InboxStore × InteractionRecord) :=
  if fr.state != .active then
    .error (.laneClosed, s!"LANE_CLOSED: front '{fr.frontId}' is '{fr.state.render}'")
  else if body.trimAscii.isEmpty then
    .error (.usageError, "interaction body cannot be empty")
  else
    match FrontStore.findAgent? fr targetAgent with
    | none =>
      .error (.usageError, s!"agent '{targetAgent}' is not registered on front '{fr.frontId}'")
    | some sess =>
      let policy := q.policyOf fr.frontId
      let isApprover := canApproveFront actor lanes fr
      if !isApprover && policy == .closed then
        .error (.unauthorized, s!"front '{fr.frontId}' has teammate interactions closed")
      else
        let id := q.nextId
        let targetAddr := s!"{sess.participant}/{sess.agentName}"
        let autoApprove := isApprover || (policy == .autoApproveQuestions && kind.isReadOnly)
        if autoApprove then
          let baseRec : InteractionRecord := {
            id
            frontId := fr.frontId
            targetAgent
            targetAddr
            sender := actor.address
            kind
            body
            status := .approved
            decidedBy? := some (if isApprover then actor.address else s!"policy:{policy.render}")
            decisionNote := if isApprover then "owner-direct" else "auto-approved-readonly"
          }
          let deliveredBody := formatApprovedBody baseRec
            (baseRec.decidedBy?.getD "owner") baseRec.decisionNote
          let (ib', msg, _) := ib.sendMessage actor.address targetAddr
            (MessageKind.ofString kind.render) deliveredBody none (some sess.laneId) none
          let entry := { baseRec with inboxSeq? := some msg.seq }
          let q' : ApprovalQueue := {
            q with
            items := q.items.insert id entry
            order := q.order ++ [id]
            nextId := id + 1
          }
          .ok (q', ib', entry)
        else
          -- Pending owner approval: NEVER deliver to target agent's inbox!
          -- Notify only the Front owner's inbox so the owner sees the pending request.
          let entry : InteractionRecord := {
            id
            frontId := fr.frontId
            targetAgent
            targetAddr
            sender := actor.address
            kind
            body
            status := .pending
            decidedBy? := none
            decisionNote := ""
            inboxSeq? := none
          }
          let ownerNotice :=
            s!"[approval-pending #{id}] {actor.address} -> {fr.frontId}/{targetAgent} ({kind.render}): {body}"
          let (ib', _, _) := ib.sendMessage actor.address fr.owner
            (MessageKind.ofString "question") ownerNotice none (some fr.laneId) none
          let q' : ApprovalQueue := {
            q with
            items := q.items.insert id entry
            order := q.order ++ [id]
            nextId := id + 1
          }
          .ok (q', ib', entry)

/-- Approve or reject a pending teammate interaction (`approve = true` delivers into target agent's
    inbox; `approve = false` rejects and leaves inbox completely untouched).
    Fails closed if caller is not authorized (`canApproveFront`) or interaction is already decided! -/
def decideInteraction (q : ApprovalQueue) (ib : InboxStore)
    (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (fronts : FrontStore) (interactionId : Nat) (approve : Bool) (note : String := "") :
    Except (RpcErrorCode × String) (ApprovalQueue × InboxStore × InteractionRecord) :=
  match q.items[interactionId]? with
  | none =>
    .error (.usageError, s!"unknown interaction '#{interactionId}'")
  | some rec =>
    match fronts.find? rec.frontId with
    | none =>
      .error (.laneNotFound, s!"front '{rec.frontId}' no longer exists")
    | some fr =>
      if !canApproveFront actor lanes fr then
        .error (.unauthorized,
          s!"actor '{actor.address}' is not authorized to decide interaction '#{interactionId}' on front '{fr.frontId}'")
      else if rec.status != .pending then
        .error (.usageError,
          s!"interaction '#{interactionId}' is already '{rec.status.render}'")
      else if !approve then
        let rec' : InteractionRecord := {
          rec with
          status := .rejected
          decidedBy? := some actor.address
          decisionNote := note
        }
        let q' := { q with items := q.items.insert interactionId rec' }
        .ok (q', ib, rec')
      else
        let lane? := (FrontStore.findAgent? fr rec.targetAgent).map (·.laneId)
        let deliveredBody := formatApprovedBody rec actor.address note
        let (ib', msg, _) := ib.sendMessage rec.sender rec.targetAddr
          (MessageKind.ofString rec.kind.render) deliveredBody none lane? none
        let rec' : InteractionRecord := {
          rec with
          status := .approved
          decidedBy? := some actor.address
          decisionNote := note
          inboxSeq? := some msg.seq
        }
        let q' := { q with items := q.items.insert interactionId rec' }
        .ok (q', ib', rec')

end ApprovalQueue

/-! ## Section 4: Machine-Checked Owner-Approval Soundness Theorems (Standard Axioms Only) -/

/-- Under `.closed` policy, any non-approver teammate is unconditionally refused with `.unauthorized`. -/
theorem submitInteraction_closed_rejects_teammate
    (q : ApprovalQueue) (ib : InboxStore)
    (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (fr : FrontRecord) (targetAgent : String) (kind : InteractionKind) (body : String)
    (hact : fr.state = .active)
    (hbody : body.trimAscii.isEmpty = false)
    (hsess : ∃ s, FrontStore.findAgent? fr targetAgent = some s)
    (hpol : q.policyOf fr.frontId = .closed)
    (hno : ApprovalQueue.canApproveFront actor lanes fr = false) :
    ∃ msg, q.submitInteraction ib actor lanes fr targetAgent kind body =
      .error (.unauthorized, msg) := by
  rcases hsess with ⟨s, hs⟩
  have h1 : (FrontState.active != FrontState.active) = false := rfl
  have h2 : (FrontApprovalPolicy.closed == FrontApprovalPolicy.closed) = true := rfl
  refine ⟨s!"front '{fr.frontId}' has teammate interactions closed", ?_⟩
  unfold ApprovalQueue.submitInteraction
  simp [hact, hbody, hs, hpol, hno, h1, h2]

/-- When a non-approver teammate submits an interaction that requires approval (e.g., under
    `requireOwnerForAll`, or any `suggestion`/`request` under `autoApproveQuestions`), it enters
    `.pending` with `inboxSeq? = none` — NEVER delivering directly to the target agent! -/
theorem submitInteraction_pending_no_agent_delivery
    (q : ApprovalQueue) (ib : InboxStore)
    (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (fr : FrontRecord) (targetAgent : String) (kind : InteractionKind) (body : String)
    (q' : ApprovalQueue) (ib' : InboxStore) (rec : InteractionRecord)
    (hno : ApprovalQueue.canApproveFront actor lanes fr = false)
    (hnotAuto : (q.policyOf fr.frontId == .autoApproveQuestions && kind.isReadOnly) = false)
    (hok : q.submitInteraction ib actor lanes fr targetAgent kind body = .ok (q', ib', rec)) :
    rec.status = .pending ∧ rec.inboxSeq? = none := by
  unfold ApprovalQueue.submitInteraction at hok
  split at hok
  · cases hok
  · split at hok
    · cases hok
    · cases hfa : FrontStore.findAgent? fr targetAgent with
      | none => simp [hfa] at hok
      | some sess =>
        simp only [hfa, hno, Bool.not_false, Bool.true_and, Bool.false_or, hnotAuto,
          Bool.false_eq_true, ↓reduceIte] at hok
        split at hok
        · cases hok
        · cases hok
          exact ⟨rfl, rfl⟩

/-- Any caller failing `canApproveFront` (teammate or child agent) is unconditionally refused
    `decideInteraction` with `.unauthorized`. -/
theorem decideInteraction_rejects_unauthorized
    (q : ApprovalQueue) (ib : InboxStore)
    (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (fronts : FrontStore) (interactionId : Nat) (approve : Bool) (note : String)
    (rec : InteractionRecord) (fr : FrontRecord)
    (hrec : q.items[interactionId]? = some rec)
    (hfr : fronts.find? rec.frontId = some fr)
    (hno : ApprovalQueue.canApproveFront actor lanes fr = false) :
    ∃ msg, q.decideInteraction ib actor lanes fronts interactionId approve note =
      .error (.unauthorized, msg) := by
  refine ⟨s!"actor '{actor.address}' is not authorized to decide interaction '#{interactionId}' on front '{fr.frontId}'", ?_⟩
  unfold ApprovalQueue.decideInteraction
  simp [hrec, hfr, hno]

/-- Re-deciding an already-approved or already-rejected interaction ALWAYS fails closed! -/
theorem decideInteraction_rejects_already_decided
    (q : ApprovalQueue) (ib : InboxStore)
    (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (fronts : FrontStore) (interactionId : Nat) (approve : Bool) (note : String)
    (rec : InteractionRecord) (fr : FrontRecord)
    (hrec : q.items[interactionId]? = some rec)
    (hfr : fronts.find? rec.frontId = some fr)
    (hokAuth : ApprovalQueue.canApproveFront actor lanes fr = true)
    (hnotPend : rec.status ≠ .pending) :
    ∃ msg, q.decideInteraction ib actor lanes fronts interactionId approve note =
      .error (.usageError, msg) := by
  have hne : (rec.status != .pending) = true := by
    cases hst : rec.status with
    | pending => exact absurd hst hnotPend
    | approved => rfl
    | rejected => rfl
  refine ⟨s!"interaction '#{interactionId}' is already '{rec.status.render}'", ?_⟩
  unfold ApprovalQueue.decideInteraction
  simp [hrec, hfr, hokAuth, hne]

/-- Rejecting a pending interaction (`approve = false`) leaves `InboxStore` 100% unchanged! -/
theorem decideInteraction_reject_leaves_inbox_unchanged
    (q : ApprovalQueue) (ib : InboxStore)
    (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (fronts : FrontStore) (interactionId : Nat) (note : String)
    (q' : ApprovalQueue) (ib' : InboxStore) (rec' : InteractionRecord)
    (hok : q.decideInteraction ib actor lanes fronts interactionId false note = .ok (q', ib', rec')) :
    ib' = ib ∧ rec'.status = .rejected := by
  unfold ApprovalQueue.decideInteraction at hok
  cases hitem : q.items[interactionId]? with
  | none => simp [hitem] at hok
  | some entry =>
    simp only [hitem] at hok
    cases hfr : fronts.find? entry.frontId with
    | none => simp [hfr] at hok
    | some fr =>
      simp only [hfr] at hok
      split at hok
      · cases hok
      · split at hok
        · cases hok
        · cases hok
          exact ⟨rfl, rfl⟩

/-- Non-approvers cannot change a Front's approval policy. -/
theorem setPolicy_rejects_unauthorized
    (q : ApprovalQueue) (actor : Principal)
    (lanes : Std.HashMap String LaneRecord) (fr : FrontRecord) (pol : FrontApprovalPolicy)
    (hno : ApprovalQueue.canApproveFront actor lanes fr = false) :
    ∃ msg, q.setPolicy actor lanes fr pol = .error (.unauthorized, msg) := by
  refine ⟨s!"actor '{actor.address}' cannot change approval policy on front '{fr.frontId}'", ?_⟩
  unfold ApprovalQueue.setPolicy
  simp [hno]

end IxDE.Server.Approval
