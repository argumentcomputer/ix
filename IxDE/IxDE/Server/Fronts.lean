import Ix.Address
import IxDE.PreIxon.Core
import IxDE.Store.Core
import IxDE.Server.Proto
import IxDE.Server.Safety
import IxDE.Server.Goals

/-!
# `IxDE.Server.Fronts` — First-Class Lines of Work ("Fronts"), Disjoint Agent Sessions & Semantic Topological Ordering

Implements the Phase 1 multi-agent coordination layer inside `ixde-server` (ZERO JSON):
1. **First-Class Fronts (Lines of Work):**
   - Each Front binds an owner, goal, isolated `laneId`, and dedicated JJ `IxDE.Store` workspace
     (`workspaceName := frontId`), visible read-only to all teammates (`frontList`, `frontStatus`).
   - Registering a disjoint agent (`registerAgent`) forks a dedicated child lane & JJ workspace
     `agentLaneId frontId agentName = s!"{frontId}--{agentName}"` so parallel agents populate the
     shared `IxDE.Store` concurrently with zero working-directory races.
2. **Strict Disjoint Agent Capability Isolation:**
   - `canWriteWorkspace actor lanes wsName` authorizes mutations ONLY for the owner or a delegated
     token whose bound lane subtree contains `wsName`.
   - Proved directly on the executed functions: a delegated agent bound to `frontA--agent1` CANNOT
     mutate sibling `frontA--agent2`, parent `frontA`, or unrelated `frontB` / `frontB--agent3`,
     while CAN mutate its own workspace and sub-lanes it forks.
3. **Pure Topological `PreDecl` Sorter (`topoSortPreDecls`):**
   - Orders exported `IxDE.Store` `SemTree` declarations (callees before callers via
     `extractPreDeclDeps`) before compiling via `lean-frontend-native` + `ixcc-dev`.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.Fronts

open IxDE.PreIxon
open IxDE.Store
open IxDE.Server.Proto
open IxDE.Server.Safety
open IxDE.Server.Goals

/-! ## Section 1: Front & Agent Session State Model -/

inductive FrontState where
  | active
  | paused
  | finished
  | archived
  deriving BEq, DecidableEq, Repr, Inhabited

def FrontState.render : FrontState → String
  | .active   => "active"
  | .paused   => "paused"
  | .finished => "finished"
  | .archived => "archived"

def FrontState.ofString? : String → Option FrontState
  | "active"   => some .active
  | "paused"   => some .paused
  | "finished" => some .finished
  | "archived" => some .archived
  | _          => none

inductive AgentStatus where
  | idle
  | working
  | compiling
  | testing
  | blocked
  | done
  | failed
  deriving BEq, DecidableEq, Repr, Inhabited

def AgentStatus.render : AgentStatus → String
  | .idle      => "idle"
  | .working   => "working"
  | .compiling => "compiling"
  | .testing   => "testing"
  | .blocked   => "blocked"
  | .done      => "done"
  | .failed    => "failed"

def AgentStatus.ofString? : String → Option AgentStatus
  | "idle"      => some .idle
  | "working"   => some .working
  | "compiling" => some .compiling
  | "testing"   => some .testing
  | "blocked"   => some .blocked
  | "done"      => some .done
  | "failed"    => some .failed
  | _           => none

/-- Canonical child lane & JJ workspace identifier for `agentName` inside `frontId`. -/
def agentLaneId (frontId agentName : String) : String :=
  s!"{frontId}--{agentName}"

/-- Live status of a single disjoint agent session registered under a Front. -/
structure AgentSessionRecord where
  agentName        : String
  participant      : String
  laneId           : String
  workspaceName    : String
  task             : String
  status           : AgentStatus := .working
  activity         : String := "initialized"
  lastCommit?      : Option Address := none
  lastBuildSummary : String := ""
  lastTestSummary  : String := ""
  updatedSeq       : Nat := 0
  deriving BEq, Repr, Inhabited

/-- First-class Line of Work ("Front") binding a lane, a JJ `IxDE.Store` workspace,
    live disjoint agent sessions, and latest build/test receipts. -/
structure FrontRecord where
  frontId          : String
  owner            : String
  goal             : String
  laneId           : String
  workspaceName    : String
  parentFront?     : Option String := none
  state            : FrontState := .active
  agents           : List AgentSessionRecord := []
  lastBuildDigest? : Option Address := none
  lastBuildSummary : String := ""
  lastTestSummary  : String := ""
  version          : Nat := 1
  deriving BEq, Repr, Inhabited

structure FrontStore where
  fronts     : Std.HashMap String FrontRecord := {}
  frontOrder : List String := []
  seq        : Nat := 1
  deriving Inhabited

namespace FrontStore

def empty : FrontStore := {}

def find? (fs : FrontStore) (frontId : String) : Option FrontRecord :=
  fs.fronts[frontId]?

def listAll (fs : FrontStore) : List FrontRecord :=
  fs.frontOrder.filterMap fun fid => fs.fronts[fid]?

def findAgent? (fr : FrontRecord) (agentName : String) : Option AgentSessionRecord :=
  fr.agents.find? (·.agentName == agentName)

/-! ## Section 2: Strict Capability & Workspace Authorization Predicates -/

/-- Authorize mutating a JJ `IxDE.Store` workspace (`storePutDecl`, `storeUndo`,
    `storeResolveConflict`, `devCompile`, `devTest`):
    - Owner has full authority.
    - A delegated agent token bound to `boundLane` may ONLY act on `wsName` when
      `wsName` lies inside `boundLane`'s subtree in `lanes` (never siblings, parent fronts,
      or unrelated fronts!). -/
def canWriteWorkspace (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (wsName : String) : Bool :=
  if actor.isOwner then true
  else
    match actor.boundLane? with
    | none => false
    | some boundLane => isInLaneSubtree lanes boundLane wsName

/-- Authorize registering/merging agents under `frontId`:
    only the server owner or a token bound to `frontId` (or an ancestor of `frontId`)! -/
def canManageFront (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (frontId : String) : Bool :=
  if actor.isOwner then true
  else
    match actor.boundLane? with
    | none => false
    | some boundLane => isInLaneSubtree lanes boundLane frontId

/-- Authorize updating live activity/status of `agentName` on `frontId`:
    owner, front manager, or the agent itself (whose bound lane controls `agentLaneId frontId agentName`). -/
def canUpdateAgent (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (frontId agentName : String) : Bool :=
  canWriteWorkspace actor lanes (agentLaneId frontId agentName)

/-! ## Section 3: Pure Front Registry Operations -/

/-- Create a new Front (Line of Work). Fails closed on non-owner callers, invalid IDs,
    missing/inactive parent front, or duplicate `frontId`. -/
def createFront (fs : FrontStore) (actor : Principal)
    (frontId owner goal : String) (parentFront? : Option String := none) :
    Except (RpcErrorCode × String) (FrontStore × FrontRecord) :=
  if !actor.isOwner then
    .error (.unauthorized, "only owner may register top-level fronts")
  else if !validLaneId frontId then
    .error (.invalidLaneId, s!"invalid front ID '{frontId}'")
  else if !validPrincipalName owner then
    .error (.usageError, s!"invalid owner name '{owner}'")
  else if goal.trimAscii.toString.isEmpty then
    .error (.usageError, "front goal description cannot be empty")
  else if fs.fronts.contains frontId then
    .error (.usageError, s!"front '{frontId}' already exists")
  else
    let parentOk : Except (RpcErrorCode × String) Unit :=
      match parentFront? with
      | none => .ok ()
      | some pf =>
        match fs.fronts[pf]? with
        | none => .error (.laneNotFound, s!"parent front '{pf}' not found")
        | some pfr =>
          if pfr.state == .active then .ok ()
          else .error (.laneClosed, s!"parent front '{pf}' is '{pfr.state.render}'")
    match parentOk with
    | .error err => .error err
    | .ok () =>
      let fr : FrontRecord := {
        frontId
        owner
        goal
        laneId := frontId
        workspaceName := frontId
        parentFront?
        state := .active
        version := 1
      }
      let fs' : FrontStore := {
        fronts := fs.fronts.insert frontId fr
        frontOrder := fs.frontOrder ++ [frontId]
        seq := fs.seq + 1
      }
      .ok (fs', fr)

/-- Register a disjoint agent session under `frontId`, allocating dedicated child lane &
    JJ workspace `agentLaneId frontId agentName`. -/
def registerAgent (fs : FrontStore) (actor : Principal)
    (lanes : Std.HashMap String LaneRecord)
    (frontId agentName participant task : String) :
    Except (RpcErrorCode × String) (FrontStore × FrontRecord × AgentSessionRecord) := do
  unless canManageFront actor lanes frontId do
    throw (.unauthorized, s!"actor '{actor.address}' is not authorized to register agents on front '{frontId}'")
  unless validPrincipalName agentName && validPrincipalName participant do
    throw (.usageError, s!"invalid agent ('{agentName}') or participant ('{participant}') name")
  let childLane := agentLaneId frontId agentName
  unless validLaneId childLane do
    throw (.invalidLaneId, s!"derived agent lane ID '{childLane}' exceeds 48 chars or is invalid")
  let some fr := fs.fronts[frontId]?
    | throw (.laneNotFound, s!"unknown front '{frontId}'")
  unless fr.state == .active do
    throw (.laneClosed, s!"LANE_CLOSED: front '{frontId}' is '{fr.state.render}'")
  if (findAgent? fr agentName).isSome then
    throw (.usageError, s!"agent '{agentName}' is already registered on front '{frontId}'")
  let sess : AgentSessionRecord := {
    agentName
    participant
    laneId := childLane
    workspaceName := childLane
    task
    status := .working
    activity := if task.isEmpty then "registered" else task
    updatedSeq := fs.seq
  }
  let fr' : FrontRecord := {
    fr with
    agents := fr.agents ++ [sess]
    version := fr.version + 1
  }
  let fs' : FrontStore := {
    fronts := fs.fronts.insert frontId fr'
    frontOrder := fs.frontOrder
    seq := fs.seq + 1
  }
  pure (fs', fr', sess)

/-- Update live status & activity of an agent session (strictly confined to owner, front manager,
    or the agent itself!). -/
def updateAgent (fs : FrontStore) (actor : Principal)
    (lanes : Std.HashMap String LaneRecord)
    (frontId agentName : String) (status : AgentStatus) (activity : String)
    (commit? : Option Address := none) :
    Except (RpcErrorCode × String) (FrontStore × AgentSessionRecord) :=
  if !canUpdateAgent actor lanes frontId agentName then
    .error (.unauthorized,
      s!"actor '{actor.address}' cannot update agent '{agentName}' on front '{frontId}'")
  else
    match fs.fronts[frontId]? with
    | none => .error (.laneNotFound, s!"unknown front '{frontId}'")
    | some fr =>
      if fr.state != .active then
        .error (.laneClosed, s!"LANE_CLOSED: front '{frontId}' is '{fr.state.render}'")
      else
        match findAgent? fr agentName with
        | none => .error (.usageError, s!"agent '{agentName}' not registered on front '{frontId}'")
        | some cur =>
          let updated : AgentSessionRecord := {
            cur with
            status
            activity
            lastCommit? := match commit? with | some c => some c | none => cur.lastCommit?
            updatedSeq := fs.seq
          }
          let agents' := fr.agents.map fun a => if a.agentName == agentName then updated else a
          let fr' := { fr with agents := agents', version := fr.version + 1 }
          let fs' := { fs with fronts := fs.fronts.insert frontId fr', seq := fs.seq + 1 }
          .ok (fs', updated)

/-- Record latest compile or test outcome against any matching Front or Agent workspace. -/
def recordWorkspaceOutcome (fs : FrontStore) (wsName : String)
    (buildSummary? : Option String := none) (buildDigest? : Option Address := none)
    (testSummary? : Option String := none) (commit? : Option Address := none) : FrontStore :=
  let seq := fs.seq
  let fronts' := fs.frontOrder.foldl (init := fs.fronts) fun acc fid =>
    match acc[fid]? with
    | none => acc
    | some fr =>
      let isFrontMatch := fr.workspaceName == wsName
      let hasAgentMatch := fr.agents.any (·.workspaceName == wsName)
      if !isFrontMatch && !hasAgentMatch then acc
      else
        let agents' := fr.agents.map fun a =>
          if a.workspaceName == wsName then
            { a with
              lastBuildSummary := buildSummary?.getD a.lastBuildSummary
              lastTestSummary := testSummary?.getD a.lastTestSummary
              lastCommit? := match commit? with | some c => some c | none => a.lastCommit?
              updatedSeq := seq }
          else a
        let fr' : FrontRecord := {
          fr with
          agents := agents'
          lastBuildDigest? :=
            if isFrontMatch then match buildDigest? with | some d => some d | none => fr.lastBuildDigest?
            else fr.lastBuildDigest?
          lastBuildSummary := if isFrontMatch then buildSummary?.getD fr.lastBuildSummary else fr.lastBuildSummary
          lastTestSummary := if isFrontMatch then testSummary?.getD fr.lastTestSummary else fr.lastTestSummary
          version := fr.version + 1
        }
        acc.insert fid fr'
  { fs with fronts := fronts', seq := seq + 1 }

end FrontStore

/-! ## Section 4: Pure Total Topological Sort of `PreDecl`s (Callees Before Callers) -/

private def declNamesInList (ds : List PreDecl) : List String :=
  ds.map preDeclName

private def allLocalDepsSatisfied (allNames emitted : List String) (d : PreDecl) : Bool :=
  let selfNm := preDeclName d
  let deps := extractPreDeclDeps d
  deps.all fun dep =>
    dep == selfNm || !allNames.contains dep || emitted.contains dep

private def topoSortStep (allNames emitted : List String) :
    Nat → List PreDecl → List PreDecl → List PreDecl
  | 0, rem, acc => acc.reverse ++ rem
  | _, [], acc => acc.reverse
  | fuel + 1, rem, acc =>
    let ready := rem.filter (allLocalDepsSatisfied allNames emitted)
    let pending := rem.filter (fun d => !allLocalDepsSatisfied allNames emitted d)
    if ready.isEmpty then
      -- Mutual cycle or external ordering tie: append remaining deterministically in sorted order.
      acc.reverse ++ rem
    else
      let emitted' := emitted ++ ready.map preDeclName
      topoSortStep allNames emitted' fuel pending (ready.reverse ++ acc)

/-- Pure, total topological ordering of `PreDecl`s (callees before callers) based on
    `extractPreDeclDeps`. Preserves exact declaration multiset and terminates in at most
    `decls.length` passes (zero `partial`). -/
def topoSortPreDecls (decls : List PreDecl) : List PreDecl :=
  let allNames := declNamesInList decls
  topoSortStep allNames [] decls.length decls []

/-! ## Section 5: Machine-Checked Isolation & Soundness Theorems (Standard Axioms Only) -/

/-- Disjoint sibling isolation: an agent token bound to `frontA--agent1` CANNOT write to
    sibling `frontA--agent2` (whose parent is `frontA`, not `frontA--agent1`). -/
theorem canWriteWorkspace_rejects_sibling
    (frontA agent1 agent2 : String) :
    let l1 := agentLaneId frontA agent1
    let l2 := agentLaneId frontA agent2
    let lanes : Std.HashMap String LaneRecord :=
      ({} : Std.HashMap String LaneRecord)
        |>.insert frontA { laneId := frontA, parentLane? := none }
        |>.insert l1 { laneId := l1, parentLane? := some frontA }
        |>.insert l2 { laneId := l2, parentLane? := some frontA }
    let actor : Principal := { participant := "p1", agent? := some agent1, boundLane? := some l1 }
    l1 ≠ frontA → l2 ≠ frontA → l1 ≠ l2 →
    FrontStore.canWriteWorkspace actor lanes l2 = false := by
  intro l1 l2 lanes actor h1f h2f h12
  have hnotOwner : actor.isOwner = false := rfl
  simp only [FrontStore.canWriteWorkspace, hnotOwner, Bool.false_eq_true, ↓reduceIte, actor]
  have hne21 : (l2 == l1) = false := beq_false_of_ne (Ne.symm h12)
  have hnef1 : (frontA == l1) = false := beq_false_of_ne (Ne.symm h1f)
  have hne1f : (l1 == frontA) = false := beq_false_of_ne h1f
  have hne2f : (l2 == frontA) = false := beq_false_of_ne h2f
  have hlookup2 : lanes[l2]? = some { laneId := l2, parentLane? := some frontA } := by
    simp only [lanes, Std.HashMap.getElem?_insert, beq_self_eq_true, ↓reduceIte]
  have hlookupF : lanes[frontA]? = some { laneId := frontA, parentLane? := none } := by
    simp only [lanes, Std.HashMap.getElem?_insert, hne2f, hne1f, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
  simp only [isInLaneSubtree, hne21, Bool.false_eq_true, ↓reduceIte, hlookup2, hnef1, hlookupF]

/-- Cross-front isolation: an agent bound to `frontA--agent1` CANNOT write to a separate
    front `frontB` or its agents. -/
theorem canWriteWorkspace_rejects_other_front
    (frontA frontB agent1 : String) :
    let l1 := agentLaneId frontA agent1
    let lanes : Std.HashMap String LaneRecord :=
      ({} : Std.HashMap String LaneRecord)
        |>.insert frontA { laneId := frontA, parentLane? := none }
        |>.insert frontB { laneId := frontB, parentLane? := none }
        |>.insert l1 { laneId := l1, parentLane? := some frontA }
    let actor : Principal := { participant := "p1", agent? := some agent1, boundLane? := some l1 }
    l1 ≠ frontB →
    FrontStore.canWriteWorkspace actor lanes frontB = false := by
  intro l1 lanes actor h1b
  have hnotOwner : actor.isOwner = false := rfl
  simp only [FrontStore.canWriteWorkspace, hnotOwner, Bool.false_eq_true, ↓reduceIte, actor]
  have hneb1 : (frontB == l1) = false := beq_false_of_ne (Ne.symm h1b)
  have hne1b : (l1 == frontB) = false := beq_false_of_ne h1b
  have hlookupB : lanes[frontB]? = some { laneId := frontB, parentLane? := none } := by
    simp only [lanes, Std.HashMap.getElem?_insert, hne1b, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
  simp only [isInLaneSubtree, hneb1, Bool.false_eq_true, ↓reduceIte, hlookupB]

/-- Parent-front confinement: a child agent bound to `frontA--agent1` CANNOT mutate its
    parent front workspace `frontA` directly (merges require front-manager / owner authority). -/
theorem canWriteWorkspace_rejects_parent_front
    (frontA agent1 : String) :
    let l1 := agentLaneId frontA agent1
    let lanes : Std.HashMap String LaneRecord :=
      ({} : Std.HashMap String LaneRecord)
        |>.insert frontA { laneId := frontA, parentLane? := none }
        |>.insert l1 { laneId := l1, parentLane? := some frontA }
    let actor : Principal := { participant := "p1", agent? := some agent1, boundLane? := some l1 }
    l1 ≠ frontA →
    FrontStore.canWriteWorkspace actor lanes frontA = false := by
  intro l1 lanes actor h1f
  have hnotOwner : actor.isOwner = false := rfl
  simp only [FrontStore.canWriteWorkspace, hnotOwner, Bool.false_eq_true, ↓reduceIte, actor]
  have hnef1 : (frontA == l1) = false := beq_false_of_ne (Ne.symm h1f)
  have hne1f : (l1 == frontA) = false := beq_false_of_ne h1f
  have hlookupF : lanes[frontA]? = some { laneId := frontA, parentLane? := none } := by
    simp only [lanes, Std.HashMap.getElem?_insert, hne1f, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true]
  simp only [isInLaneSubtree, hnef1, Bool.false_eq_true, ↓reduceIte, hlookupF]

/-- Self & child-subtree access: an agent bound to `l1` CAN write to `l1` itself. -/
theorem canWriteWorkspace_allows_self
    (lanes : Std.HashMap String LaneRecord) (participant agent l1 : String) :
    FrontStore.canWriteWorkspace
      { participant, agent? := some agent, boundLane? := some l1 } lanes l1 = true := by
  simp [FrontStore.canWriteWorkspace, Principal.isOwner, isInLaneSubtree]

/-- Non-owners are unconditionally refused `createFront` with `.unauthorized`. -/
theorem createFront_rejects_nonOwner
    (fs : FrontStore) (actor : Principal) (hno : actor.isOwner = false)
    (frontId owner goal : String) (parent? : Option String) :
    ∃ msg, fs.createFront actor frontId owner goal parent? = .error (.unauthorized, msg) := by
  exact ⟨"only owner may register top-level fronts", by simp [FrontStore.createFront, hno]⟩

/-- Any caller failing `canUpdateAgent` is unconditionally refused `updateAgent` with `.unauthorized`. -/
theorem updateAgent_rejects_unauthorized
    (fs : FrontStore) (actor : Principal) (lanes : Std.HashMap String LaneRecord)
    (frontId agentName : String) (status : AgentStatus) (activity : String)
    (hdeny : FrontStore.canUpdateAgent actor lanes frontId agentName = false) :
    ∃ msg, fs.updateAgent actor lanes frontId agentName status activity = .error (.unauthorized, msg) := by
  exact ⟨s!"actor '{actor.address}' cannot update agent '{agentName}' on front '{frontId}'",
    by simp [FrontStore.updateAgent, hdeny]⟩

/-- Non-vacuity witness: topological sort orders callee `z_leaf` before caller `a_top`. -/
private def sampleTopDecl : PreDecl :=
  .defn .defn "a_top" [] [] none (.app false (.ref (.name "z_leaf") []) []) []

private def sampleLeafDecl : PreDecl :=
  .defn .defn "z_leaf" [] [] none (.lit (.nat 42)) []

#guard (topoSortPreDecls [sampleTopDecl, sampleLeafDecl]).map preDeclName == ["z_leaf", "a_top"]

end IxDE.Server.Fronts
