/-
  Ix.Frontend.Elab.V2.Postpone: Deterministic Lean 4.37 Postponement & Synthetic Metavariable Queue.

  Features:
  - `SyntheticMVarKind := typeClass | coercion | tactic | postPonedTerm | defaultParam`
    with Lean 4.37 deterministic priority ordering:
    `typeClass (0) < coercion (1) < postPonedTerm (2) < defaultParam (3) < tactic (4)`.
  - `synthesizeSyntheticMVars` / `synthesizeSyntheticMVarsUsingDefault` /
    `synthesizeSyntheticMVarsNoPostponing` fixpoint synthesis loops.
  - `EpochMemo` integration: every MVar assignment bumps `MetaV2State.memo.assignEpoch` in O(1),
    and `PostponeSnapshot` rollback restores `(mctx, nextId, mvarMeta, queue)` while bumping
    `assignEpoch` to invalidate all mvar-dependent memo tables cleanly.
  - Cycle-safe termination: explicit `fuel : Nat`, per-MVar retry budget (`maxPostponesPerMVar`),
    and epoch-stagnation fixpoint exit (zero infinite re-queue loops!).
  - Structured stuck-MVar detection (`StuckMVarReport`) identifying blocking unassigned MVars
    via `TermArena`'s O(1) `hasExprMVar` bitflag pruning.

  100% pure, total, deterministic Lean: zero `sorry`, zero `unsafe`, zero `WellFounded.fix`.
-/
module

public import Ix.Frontend.Elab.Meta.TabledSynth

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.V2

open Ix.Frontend
open Ix.Frontend.Elab
open Ix.Frontend.Elab.Meta

/-! ## Synthetic Metavariable Kinds & Deterministic Priority Ordering -/

/-- Lean 4.37 synthetic metavariable classification for postponed elaboration tasks. -/
inductive SyntheticMVarKind where
  /-- Typeclass synthesis obligation `[Class args...]`. -/
  | typeClass
  /-- Delayed coercion `term : srcType` → `dstType`. -/
  | coercion (srcType : Ix.Expr) (dstType : Ix.Expr) (term : Ix.Expr)
  /-- Tactic proof obligation `by <script>` deferred until goal type stabilizes. -/
  | tactic (tacticTag : Ix.Name) (script? : Option Stx := none)
  /-- Postponed term / application / dot-notation awaiting expected or argument types. -/
  | postPonedTerm (tag : Ix.Name) (stx? : Option Stx := none) (expectedType? : Option Ix.Expr := none)
  /-- Default parameter or default typeclass instance (`defaultParam`, e.g. `Nat` for `OfNat ?α n`). -/
  | defaultParam (defaultExpr : Ix.Expr)
  deriving Repr, Inhabited

namespace SyntheticMVarKind

/-- Deterministic priority rank matching Lean 4.37 synthesis order (lower runs first):
    `typeClass (0) < coercion (1) < postPonedTerm (2) < defaultParam (3) < tactic (4)`. -/
@[inline] def kindRank : SyntheticMVarKind → Nat
  | .typeClass       => 0
  | .coercion ..     => 1
  | .postPonedTerm .. => 2
  | .defaultParam .. => 3
  | .tactic ..       => 4

@[inline] def isDefaultParam : SyntheticMVarKind → Bool
  | .defaultParam _ => true
  | _               => false

@[inline] def isTypeClass : SyntheticMVarKind → Bool
  | .typeClass => true
  | _          => false

@[inline] def isTactic : SyntheticMVarKind → Bool
  | .tactic .. => true
  | _          => false

end SyntheticMVarKind

/-- One queued synthetic metavariable entry waiting in the postponement queue. -/
structure SyntheticMVarDecl where
  mvarId        : Ix.Name
  kind          : SyntheticMVarKind
  lctx          : LocalContext
  priority      : Nat := 1000
  orderId       : Nat := 0
  postponeCount : Nat := 0
  deriving Repr, Inhabited

/-- Canonical deterministic queue ordering:
    1. `kindRank` ascending (`typeClass` before `coercion` before `postPonedTerm` before `defaultParam` before `tactic`),
    2. `priority` descending (higher priority tried first),
    3. `orderId` ascending (strict FIFO within same kind & priority). -/
def syntheticDeclLt (a b : SyntheticMVarDecl) : Bool :=
  let ra := a.kind.kindRank
  let rb := b.kind.kindRank
  if ra < rb then true
  else if ra > rb then false
  else if a.priority > b.priority then true
  else if a.priority < b.priority then false
  else a.orderId < b.orderId

/-- Stable insertion sort on `List SyntheticMVarDecl` (100% total, structural on `List`). -/
def sortSyntheticQueue (xs : List SyntheticMVarDecl) : List SyntheticMVarDecl :=
  let rec ins (x : SyntheticMVarDecl) : List SyntheticMVarDecl → List SyntheticMVarDecl
    | [] => [x]
    | y :: ys =>
      if syntheticDeclLt y x then y :: ins x ys else x :: y :: ys
  xs.foldr ins []

/-! ## Postponement Modes & Stuck-MVar Diagnostics -/

/-- Postponement policy mirroring Lean 4.37 `Term.Postpone`. -/
inductive PostponeMode where
  /-- Keep unresolved MVars in the queue for later passes. -/
  | allowPostpone
  /-- Fail / report any unresolved MVars (`synthesizeSyntheticMVarsNoPostponing`). -/
  | noPostpone
  /-- Allow postponement of MVars blocked on unassigned MVars; report only genuinely unsolvable ones. -/
  | allowBlockedOnly
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Why a synthetic metavariable could not be synthesized. -/
inductive StuckReason where
  | waitingOnMVars (blockingMVars : Array Ix.Name)
  | noInstanceFound (goalType : Ix.Expr)
  | coercionFailed (srcType dstType : Ix.Expr)
  | cycleLimitReached (attempts : Nat)
  | fuelExhausted
  | handlerError (msg : String)
  deriving Repr, Inhabited

/-- Structured diagnostic emitted for each stuck / unresolved synthetic metavariable. -/
structure StuckMVarReport where
  mvarId   : Ix.Name
  kindRank : Nat
  reason   : StuckReason
  deriving Repr, Inhabited

/-! ## Arena-Pruned Blocking MVar Collection -/

/-- Collect all distinct unassigned expression metavariable IDs occurring in `e`,
    using `TermArena`'s O(1) `hasExprMVar` bitflag to skip closed subterms. -/
def collectUnassignedExprMVars (s : MetaV2State) (e : Ix.Expr) (fuel : Nat := 512) :
    Array Ix.Name × MetaV2State :=
  let (eInst, s1) := instantiateMVarsV2 s 64 e
  let (rootId, a1) := s1.arena.internExpr eInst
  let mctx := s1.elabState.mctx
  let rec go : Nat → List ExprId → NameSet → List Ix.Name → Array Ix.Name
    | 0, _, _, revAcc => Array.mk revAcc.reverse
    | _, [], _, revAcc => Array.mk revAcc.reverse
    | f + 1, eid :: stack, seen, revAcc =>
      if !(a1.getNodeInfo eid).hasExprMVar then
        go f stack seen revAcc
      else
        match a1.getExprNode eid with
        | .mvar mv =>
          if mctx.isExprAssigned mv || seen.contains mv then
            go f stack seen revAcc
          else
            go f stack (seen.insert mv) (mv :: revAcc)
        | .app fn arg =>
          go f (fn :: arg :: stack) seen revAcc
        | .lam _ ty b _ =>
          go f (ty :: b :: stack) seen revAcc
        | .forallE _ ty b _ =>
          go f (ty :: b :: stack) seen revAcc
        | .letE _ ty v b _ =>
          go f (ty :: v :: b :: stack) seen revAcc
        | .proj _ _ st =>
          go f (st :: stack) seen revAcc
        | .mdata _ x =>
          go f (x :: stack) seen revAcc
        | _ =>
          go f stack seen revAcc
  (go fuel [rootId] NameSet.empty [], { s1 with arena := a1 })

/-- Collect unassigned expression MVars in the *input* (non-`outParam`) positions of a typeclass goal. -/
def collectBlockingTypeclassMVars (reg : ClassRegistry) (s : MetaV2State) (goalType : Ix.Expr) :
    Array Ix.Name × MetaV2State :=
  let (goalInst, s1) := instantiateMVarsV2 s 64 goalType
  let (fn, args) := getAppFnArgs (stripMData goalInst)
  match fn with
  | .const clsName _ _ =>
    let outs := reg.getOutParams clsName
    let rec goArgs : Nat → List Ix.Expr → MetaV2State → NameSet → List Ix.Name →
        Array Ix.Name × MetaV2State
      | _, [], st, _, revAcc => (Array.mk revAcc.reverse, st)
      | idx, arg :: rest, st, seen, revAcc =>
        if natArrayContains outs idx then
          goArgs (idx + 1) rest st seen revAcc
        else
          let (mvs, st1) := collectUnassignedExprMVars st arg
          let (seen1, rev1) := mvs.foldl (fun (sn, acc) mv =>
            if sn.contains mv then (sn, acc) else (sn.insert mv, mv :: acc)) (seen, revAcc)
          goArgs (idx + 1) rest st1 seen1 rev1
    goArgs 0 args.toList s1 NameSet.empty []
  | .mvar mv _ =>
    if s1.elabState.mctx.isExprAssigned mv then (#[], s1) else (#[mv], s1)
  | _ => collectUnassignedExprMVars s1 goalInst

/-! ## Postponement State & `EpochMemo`-Integrated Snapshots -/

/-- Pure elaboration state bundling `MetaV2State` (with `TermArena` + `EpochMemo`),
    typeclass synthesis indices (`InstanceDiscrTree`, `ClassRegistry`, `CrossDeclCache`),
    and the deterministic synthetic MVar postponement queue. -/
structure PostponeState where
  metaState           : MetaV2State        := {}
  cfg                 : MetaV2Config       := {}
  idt                 : InstanceDiscrTree  := InstanceDiscrTree.empty
  reg                 : ClassRegistry      := ClassRegistry.empty
  filter              : InstanceFilter     := InstanceFilter.empty
  xcache              : CrossDeclCache     := CrossDeclCache.empty
  queue               : List SyntheticMVarDecl := []
  nextOrderId         : Nat                := 0
  maxPostponesPerMVar : Nat                := 16
  maxSynthSteps       : Nat                := 256
  stuckLog            : Array StuckMVarReport := #[]
  solvedCount         : Nat                := 0
  postponeEvents      : Nat                := 0
  rollbackCount       : Nat                := 0
  passesRun           : Nat                := 0
  deriving Repr, Inhabited

/-- Rollback snapshot preserving both `MetaV2State.Snapshot` and the postponement queue. -/
structure PostponeSnapshot where
  metaSnap       : MetaV2State.Snapshot
  queue          : List SyntheticMVarDecl
  nextOrderId    : Nat
  stuckLog       : Array StuckMVarReport
  solvedCount    : Nat
  postponeEvents : Nat
  savedEpoch     : UInt32
  deriving Repr, Inhabited

namespace PostponeState

/-- Construct a `PostponeState` directly from an `ElabState` (rebuilding `ClassRegistry` &
    `InstanceDiscrTree` cleanly from `ElabState.env`). -/
def ofElabState (st : ElabState) (red : ReducibilityTable := ReducibilityTable.empty)
    (cfg : MetaV2Config := {}) (filter : InstanceFilter := InstanceFilter.empty) : PostponeState :=
  let reg := ClassRegistry.ofElabEnv st.env
  let outMap := reg.classes.foldl (fun acc k v => acc.insert k v.outParams) NameMap.empty
  let idt := InstanceDiscrTree.ofElabEnv st.env outMap
  { metaState := MetaV2State.ofElabState st red
    cfg, idt, reg, filter }

/-- Refresh `ClassRegistry` and `InstanceDiscrTree` after new constants/instances are added. -/
def refreshIndices (ps : PostponeState) : PostponeState :=
  let reg := ClassRegistry.ofElabEnv ps.metaState.elabState.env
  let outMap := reg.classes.foldl (fun acc k v => acc.insert k v.outParams) NameMap.empty
  let idt := InstanceDiscrTree.ofElabEnv ps.metaState.elabState.env outMap
  { ps with
    reg, idt
    xcache := ps.xcache.onInstanceChange }

/-- Save a rollback snapshot of metavariables, queue, and `EpochMemo` epoch. -/
def saveSnapshot (ps : PostponeState) : PostponeSnapshot :=
  { metaSnap       := ps.metaState.saveSnapshot
    queue          := ps.queue
    nextOrderId    := ps.nextOrderId
    stuckLog       := ps.stuckLog
    solvedCount    := ps.solvedCount
    postponeEvents := ps.postponeEvents
    savedEpoch     := ps.metaState.memo.assignEpoch }

/-- Roll back to `snap`, automatically bumping `MetaV2State.memo.assignEpoch` in O(1) so all
    mvar-dependent `EpochMemo` entries (`whnfMVar`, `inferMVar`, `instMVars`, `defEqTransient`)
    are immediately invalidated while mvar-free caches (`whnfClosed`, `inferClosed`) stay hot! -/
def restoreSnapshot (ps : PostponeState) (snap : PostponeSnapshot) : PostponeState :=
  { ps with
    metaState      := ps.metaState.restoreSnapshot snap.metaSnap
    queue          := snap.queue
    nextOrderId    := snap.nextOrderId
    stuckLog       := snap.stuckLog
    solvedCount    := snap.solvedCount
    postponeEvents := snap.postponeEvents
    rollbackCount  := ps.rollbackCount + 1 }

/-- Current assignment epoch of the underlying `MetaMemoTables`. -/
@[inline] def assignEpoch (ps : PostponeState) : UInt32 :=
  ps.metaState.memo.assignEpoch

/-- True if `mvarId` is already assigned in `mctx`. -/
@[inline] def isAssigned (ps : PostponeState) (mvarId : Ix.Name) : Bool :=
  ps.metaState.elabState.mctx.isExprAssigned mvarId

/-- Allocate a fresh synthetic metavariable and enqueue it with deterministic `orderId`. -/
def mkSyntheticMVar (ctx : ElabContext) (ps : PostponeState) (type : Ix.Expr)
    (kind : SyntheticMVarKind) (userName : Ix.Name := Name.mkAnon)
    (priority : Nat := 1000) : Ix.Expr × Ix.Name × PostponeState :=
  let mvKind : MVarKind := match kind with
    | .tactic .. => .syntheticOpaque
    | _          => .synthetic
  let isInst := kind.isTypeClass
  let (mvExpr, mvId, ms1) := MetaV2State.mkFreshExprMVar ctx ps.metaState type userName mvKind isInst
  let decl : SyntheticMVarDecl := {
    mvarId        := mvId
    kind          := kind
    lctx          := ctx.lctx
    priority      := priority
    orderId       := ps.nextOrderId
    postponeCount := 0
  }
  (mvExpr, mvId, { ps with
    metaState   := ms1
    queue       := decl :: ps.queue
    nextOrderId := ps.nextOrderId + 1 })

/-- Enqueue an already-allocated metavariable as a synthetic task. -/
def enqueueSynthetic (ps : PostponeState) (mvarId : Ix.Name) (kind : SyntheticMVarKind)
    (lctx : LocalContext) (priority : Nat := 1000) : PostponeState :=
  let decl : SyntheticMVarDecl := {
    mvarId, kind, lctx, priority
    orderId := ps.nextOrderId
    postponeCount := 0
  }
  { ps with queue := decl :: ps.queue, nextOrderId := ps.nextOrderId + 1 }

/-- Assign `mvarId := val` and bump `EpochMemo.assignEpoch` in O(1). -/
def assignMVar (ps : PostponeState) (mvarId : Ix.Name) (val : Ix.Expr) : PostponeState :=
  { ps with metaState := ps.metaState.assignExprMVar mvarId val }

/-- Run an action transactionally; roll back state (bumping `EpochMemo` epoch) if `act` returns `none`. -/
def withRollbackOnNone {α : Type} (ps : PostponeState)
    (act : PostponeState → Option α × PostponeState) : Option α × PostponeState :=
  let snap := ps.saveSnapshot
  match act ps with
  | (some a, ps1) => (some a, ps1)
  | (none, ps1)   => (none, ps1.restoreSnapshot snap)

end PostponeState

/-! ## Pluggable Resolution Outcomes & Handlers -/

/-- Result of attempting to synthesize a single `SyntheticMVarDecl`. -/
inductive SynthStepOutcome where
  /-- Metavariable was solved (assigned in `mctx`). -/
  | solved
  /-- Not ready yet (e.g., waiting on unassigned MVars); re-queue if postponement allowed. -/
  | postponed (blocking : Array Ix.Name := #[])
  /-- Definitely failed (cannot succeed unless rolled back / retried with new info). -/
  | failed (reason : StuckReason)
  deriving Repr, Inhabited

/-- Pluggable handlers for non-typeclass synthetic MVar kinds so `Coe.lean`, `DotNotation.lean`,
    and tactic engines integrate cleanly without circular module dependencies. -/
structure SyntheticHandlers where
  resolveCoercion :
    ElabContext → PostponeState → SyntheticMVarDecl → Ix.Expr → Ix.Expr → Ix.Expr →
    SynthStepOutcome × PostponeState :=
    fun _ ps _ src dst _ => (.failed (.coercionFailed src dst), ps)
  resolvePostponedTerm :
    ElabContext → PostponeState → SyntheticMVarDecl → Ix.Name → Option Stx → Option Ix.Expr →
    SynthStepOutcome × PostponeState :=
    fun _ ps _ _ _ _ => (.postponed #[], ps)
  resolveTactic :
    ElabContext → PostponeState → SyntheticMVarDecl → Ix.Name → Option Stx →
    SynthStepOutcome × PostponeState :=
    fun _ ps _ _ _ => (.failed (.handlerError (str% "no tactic handler registered")), ps)

instance : Inhabited SyntheticHandlers where
  default := {}

/-! ## Core Single-MVar Dispatch (`synthesizeOneSyntheticMVar`) -/

/-- Attempt to synthesize a single `SyntheticMVarDecl` in its own `LocalContext`. -/
def synthesizeOneSyntheticMVar (ctx : ElabContext) (handlers : SyntheticHandlers)
    (allowDefaults : Bool) (ps : PostponeState) (decl : SyntheticMVarDecl) :
    SynthStepOutcome × PostponeState :=
  if ps.isAssigned decl.mvarId then
    (.solved, ps)
  else if decl.postponeCount >= ps.maxPostponesPerMVar then
    (.failed (.cycleLimitReached decl.postponeCount), ps)
  else
    let ctxLocal := { ctx with lctx := decl.lctx }
    match decl.kind with
    | .typeClass =>
      match ps.metaState.elabState.mctx.findDecl? decl.mvarId with
      | none => (.failed (.handlerError (str% "unknown metavariable in typeClass queue")), ps)
      | some mdecl =>
        let (goalInst, ms1) := instantiateMVarsV2 ps.metaState 64 mdecl.type
        let (blocking, ms2) := collectBlockingTypeclassMVars ps.reg ms1 goalInst
        let ps1 := { ps with metaState := ms2 }
        if !blocking.isEmpty then
          -- Input parameters still contain unassigned MVars → postpone until solved!
          (.postponed blocking, ps1)
        else
          let (res?, ms3, xc3, _stats) :=
            synthInstanceV2? ctxLocal ps1.cfg ps1.idt ps1.reg ps1.filter ps1.xcache ms2 goalInst
              none false ps1.maxSynthSteps
          let ps2 := { ps1 with metaState := ms3, xcache := xc3 }
          match res? with
          | none =>
            (.failed (.noInstanceFound goalInst), ps2)
          | some instVal =>
            let assignCfg := { ps2.cfg with assignSyntheticOpaque := true }
            let (ok, ms4) := isDefEqV2 ctxLocal assignCfg 64 ps2.metaState (Expr.mkMVar decl.mvarId) instVal
            if ok then
              -- Ensure direct assignment if `isDefEqV2` succeeded via indirect chain
              let ms5 :=
                if ms4.elabState.mctx.isExprAssigned decl.mvarId then ms4
                else ms4.assignExprMVar decl.mvarId instVal
              (.solved, { ps2 with metaState := ms5, solvedCount := ps2.solvedCount + 1 })
            else
              (.failed (.noInstanceFound goalInst), { ps2 with metaState := ms4 })

    | .coercion srcTy dstTy term =>
      let (srcInst, ms1) := instantiateMVarsV2 ps.metaState 64 srcTy
      let (dstInst, ms2) := instantiateMVarsV2 ms1 64 dstTy
      let (termInst, ms3) := instantiateMVarsV2 ms2 64 term
      let ps1 := { ps with metaState := ms3 }
      -- Check if head of src or dst is still an unassigned MVar
      let srcHead := getAppFn (stripMData srcInst)
      let dstHead := getAppFn (stripMData dstInst)
      let headBlocks : Array Ix.Name :=
        let b1 := match srcHead with
          | .mvar mv _ => if ps1.isAssigned mv then #[] else #[mv]
          | _ => #[]
        match dstHead with
        | .mvar mv _ => if ps1.isAssigned mv then b1 else b1.push mv
        | _ => b1
      if !headBlocks.isEmpty then
        (.postponed headBlocks, ps1)
      else
        let (out, ps2) := handlers.resolveCoercion ctxLocal ps1 decl srcInst dstInst termInst
        match out with
        | .solved => (.solved, { ps2 with solvedCount := ps2.solvedCount + 1 })
        | other   => (other, ps2)

    | .postPonedTerm tag stx? expTy? =>
      let (expInst?, ms1) := match expTy? with
        | some t =>
          let (t', m) := instantiateMVarsV2 ps.metaState 64 t
          (some t', m)
        | none => (none, ps.metaState)
      let ps1 := { ps with metaState := ms1 }
      let (out, ps2) := handlers.resolvePostponedTerm ctxLocal ps1 decl tag stx? expInst?
      match out with
      | .solved => (.solved, { ps2 with solvedCount := ps2.solvedCount + 1 })
      | other   => (other, ps2)

    | .defaultParam defaultExpr =>
      if !allowDefaults then
        -- Wait until higher-priority constraints finish before firing default values!
        (.postponed #[], ps)
      else
        let (defInst, ms1) := instantiateMVarsV2 ps.metaState 64 defaultExpr
        let assignCfg := { ps.cfg with assignSyntheticOpaque := true }
        let (ok, ms2) := isDefEqV2 ctxLocal assignCfg 64 ms1 (Expr.mkMVar decl.mvarId) defInst
        if ok then
          let ms3 :=
            if ms2.elabState.mctx.isExprAssigned decl.mvarId then ms2
            else ms2.assignExprMVar decl.mvarId defInst
          (.solved, { ps with metaState := ms3, solvedCount := ps.solvedCount + 1 })
        else
          (.failed (.handlerError (str% "defaultParam assignment failed type check")),
           { ps with metaState := ms2 })

    | .tactic tag script? =>
      let (out, ps1) := handlers.resolveTactic ctxLocal ps decl tag script?
      match out with
      | .solved => (.solved, { ps1 with solvedCount := ps1.solvedCount + 1 })
      | other   => (other, ps1)

/-! ## Fixpoint Synthesis Loops (`synthesizeSyntheticMVars*`) -/

/-- Run one full prioritized sweep over `items`, separating remaining postponed items and
    failed items, while tracking whether any MVar assignment occurred (`epochBefore != epochAfter`). -/
def runSynthesisPass (ctx : ElabContext) (handlers : SyntheticHandlers) (allowDefaults : Bool) :
    List SyntheticMVarDecl → PostponeState → List SyntheticMVarDecl → List (SyntheticMVarDecl × StuckReason) →
    PostponeState × List SyntheticMVarDecl × List (SyntheticMVarDecl × StuckReason)
  | [], ps, revPost, revFail => (ps, revPost.reverse, revFail.reverse)
  | decl :: rest, ps, revPost, revFail =>
    if ps.isAssigned decl.mvarId then
      runSynthesisPass ctx handlers allowDefaults rest ps revPost revFail
    else
      let (outcome, ps1) := synthesizeOneSyntheticMVar ctx handlers allowDefaults ps decl
      match outcome with
      | .solved =>
        runSynthesisPass ctx handlers allowDefaults rest ps1 revPost revFail
      | .postponed _ =>
        let decl' := { decl with postponeCount := decl.postponeCount + 1 }
        let ps2 := { ps1 with postponeEvents := ps1.postponeEvents + 1 }
        runSynthesisPass ctx handlers allowDefaults rest ps2 (decl' :: revPost) revFail
      | .failed reason =>
        runSynthesisPass ctx handlers allowDefaults rest ps1 revPost ((decl, reason) :: revFail)

/-- Try firing the single highest-priority pending `defaultParam` entry to break a stalemate
    (matching Lean 4.37's `synthesizeUsingDefault` one-at-a-time default propagation!). -/
def fireOneDefaultParam (ctx : ElabContext) (handlers : SyntheticHandlers)
    (ps : PostponeState) (pending : List SyntheticMVarDecl) :
    Bool × List SyntheticMVarDecl × PostponeState :=
  let rec go : List SyntheticMVarDecl → List SyntheticMVarDecl → PostponeState →
      Bool × List SyntheticMVarDecl × PostponeState
    | [], revSeen, st => (false, revSeen.reverse, st)
    | d :: rest, revSeen, st =>
      if d.kind.isDefaultParam && !st.isAssigned d.mvarId then
        let (out, st1) := synthesizeOneSyntheticMVar ctx handlers true st d
        match out with
        | .solved => (true, revSeen.reverse ++ rest, st1)
        | _       => go rest (d :: revSeen) st1
      else
        go rest (d :: revSeen) st
  go pending [] ps

/-- Filter out already-assigned MVars from `queue`. -/
def pruneAssignedQueue (mctx : MetavarContext) : List SyntheticMVarDecl → List SyntheticMVarDecl
  | [] => []
  | d :: rest =>
    if mctx.isExprAssigned d.mvarId then pruneAssignedQueue mctx rest
    else d :: pruneAssignedQueue mctx rest

/-- Result of running `synthesizeSyntheticMVars`. -/
structure SynthQueueResult where
  allSolved   : Bool
  remaining   : List SyntheticMVarDecl
  stuck       : Array StuckMVarReport
  state       : PostponeState
  deriving Repr, Inhabited

/-- Core fuel-bounded fixpoint loop for `synthesizeSyntheticMVars` (structural on `fuel : Nat`,
    zero `WellFounded.fix`). Terminates immediately on empty queue OR epoch stagnation! -/
def synthFixpointLoop (ctx : ElabContext) (handlers : SyntheticHandlers)
    (useDefaults : Bool) : Nat → PostponeState → PostponeState × List (SyntheticMVarDecl × StuckReason)
  | 0, ps =>
    let rem := pruneAssignedQueue ps.metaState.elabState.mctx ps.queue
    let fails := rem.map (fun d => (d, StuckReason.fuelExhausted))
    ({ ps with queue := rem }, fails)
  | fuel + 1, ps =>
    let active := sortSyntheticQueue (pruneAssignedQueue ps.metaState.elabState.mctx ps.queue)
    if active.isEmpty then
      ({ ps with queue := [] }, [])
    else
      let epochBefore := ps.assignEpoch
      -- Clear queue while running pass so handlers may enqueue newly spawned synthetic MVars!
      let psStart := { ps with queue := [], passesRun := ps.passesRun + 1 }
      let (psAfter, postponed, failed) := runSynthesisPass ctx handlers false active psStart [] []
      -- Merge newly spawned MVars + postponed + failed items that might succeed once others solve
      let newlySpawned := psAfter.queue
      let epochAfter := psAfter.assignEpoch
      let madeProgress := epochAfter != epochBefore || !newlySpawned.isEmpty
      if madeProgress then
        -- Retry failed items too when progress occurred (new MVar assignments may unblock them!)
        let retryFailed := failed.map (fun p => p.1)
        let nextQueue := pruneAssignedQueue psAfter.metaState.elabState.mctx
          (newlySpawned ++ postponed ++ retryFailed)
        synthFixpointLoop ctx handlers useDefaults fuel { psAfter with queue := nextQueue }
      else if useDefaults then
        -- No progress without defaults: try firing ONE highest-priority `defaultParam`!
        let allPending := sortSyntheticQueue (postponed ++ failed.map (fun p => p.1))
        let (fired, remAfterDef, psDef) := fireOneDefaultParam ctx handlers psAfter allPending
        if fired then
          synthFixpointLoop ctx handlers useDefaults fuel { psDef with queue := remAfterDef }
        else
          ({ psDef with queue := allPending }, failed)
      else
        let allPending := postponed ++ failed.map (fun p => p.1)
        ({ psAfter with queue := allPending }, failed)

/-- Build structured `StuckMVarReport`s for all remaining unassigned MVars in `rem`. -/
def diagnoseStuckMVars (ps : PostponeState) (rem : List SyntheticMVarDecl)
    (failed : List (SyntheticMVarDecl × StuckReason)) :
    Array StuckMVarReport × PostponeState :=
  let findFailedReason (mvId : Ix.Name) : Option StuckReason :=
    (failed.find? (fun p => Name.beqStruct p.1.mvarId mvId)).map (fun p => p.2)
  let rec go : List SyntheticMVarDecl → PostponeState → List StuckMVarReport →
      Array StuckMVarReport × PostponeState
    | [], st, revAcc => (Array.mk revAcc.reverse, st)
    | d :: rest, st, revAcc =>
      if st.isAssigned d.mvarId then
        go rest st revAcc
      else
        match findFailedReason d.mvarId with
        | some r =>
          go rest st ({ mvarId := d.mvarId, kindRank := d.kind.kindRank, reason := r } :: revAcc)
        | none =>
          if d.postponeCount >= st.maxPostponesPerMVar then
            go rest st ({ mvarId := d.mvarId, kindRank := d.kind.kindRank,
                          reason := .cycleLimitReached d.postponeCount } :: revAcc)
          else
            let (mvs, ms1) := match st.metaState.elabState.mctx.findDecl? d.mvarId with
              | some md => collectUnassignedExprMVars st.metaState md.type
              | none    => (#[], st.metaState)
            let reason :=
              if !mvs.isEmpty then StuckReason.waitingOnMVars mvs
              else match d.kind with
                | .coercion src dst _ => StuckReason.coercionFailed src dst
                | .typeClass =>
                  let ty := match ms1.elabState.mctx.findDecl? d.mvarId with
                    | some md => md.type
                    | none => Expr.mkMVar d.mvarId
                  StuckReason.noInstanceFound ty
                | _ => StuckReason.waitingOnMVars #[]
            go rest { st with metaState := ms1 }
              ({ mvarId := d.mvarId, kindRank := d.kind.kindRank, reason } :: revAcc)
  go rem ps []

/-- General Lean 4.37 `synthesizeSyntheticMVars` entry point parameterized by `mode` and `useDefaults`. -/
def synthesizeSyntheticMVars (ctx : ElabContext) (ps : PostponeState)
    (handlers : SyntheticHandlers := {}) (mode : PostponeMode := .allowPostpone)
    (useDefaults : Bool := false) (fuel : Nat := 64) : SynthQueueResult :=
  let (ps1, failed) := synthFixpointLoop ctx handlers useDefaults fuel ps
  let rem := pruneAssignedQueue ps1.metaState.elabState.mctx ps1.queue
  if rem.isEmpty then
    { allSolved := true, remaining := [], stuck := #[], state := { ps1 with queue := [] } }
  else
    match mode with
    | .allowPostpone =>
      { allSolved := false, remaining := rem, stuck := #[], state := { ps1 with queue := rem } }
    | .allowBlockedOnly =>
      let (reports, ps2) := diagnoseStuckMVars ps1 rem failed
      let hardFails := reports.filter fun r =>
        match r.reason with
        | .waitingOnMVars _ => false
        | _ => true
      { allSolved := false
        remaining := rem
        stuck     := hardFails
        state     := { ps2 with queue := rem, stuckLog := arrAppendMeta ps2.stuckLog hardFails } }
    | .noPostpone =>
      let (reports, ps2) := diagnoseStuckMVars ps1 rem failed
      { allSolved := false
        remaining := rem
        stuck     := reports
        state     := { ps2 with queue := rem, stuckLog := arrAppendMeta ps2.stuckLog reports } }

/-- Lean 4.37 `synthesizeSyntheticMVarsUsingDefault`: resolves all pending synthetic MVars,
    falling back to `defaultParam` values (e.g. `Nat` for `OfNat ?α n`) whenever constraint
    propagation reaches a fixpoint! -/
def synthesizeSyntheticMVarsUsingDefault (ctx : ElabContext) (ps : PostponeState)
    (handlers : SyntheticHandlers := {}) (fuel : Nat := 64) : SynthQueueResult :=
  synthesizeSyntheticMVars ctx ps handlers .allowPostpone true fuel

/-- Lean 4.37 `synthesizeSyntheticMVarsNoPostponing`: resolves all pending synthetic MVars
    (applying defaults if `useDefaults = true`) and emits structured `StuckMVarReport`s for
    every MVar that remains unsolved! -/
def synthesizeSyntheticMVarsNoPostponing (ctx : ElabContext) (ps : PostponeState)
    (handlers : SyntheticHandlers := {}) (useDefaults : Bool := true)
    (fuel : Nat := 64) : SynthQueueResult :=
  synthesizeSyntheticMVars ctx ps handlers .noPostpone useDefaults fuel

end Ix.Frontend.Elab.V2
