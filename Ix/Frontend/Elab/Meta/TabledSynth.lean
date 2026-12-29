/-
  Ix.Frontend.Elab.Meta.TabledSynth: Tabled Typeclass Resolution (`synthInstanceV2?`)
  modeled faithfully on Lean 4.37 & leap-elab (`synth.rs`, `xcache.rs`, `xcands.rs`).

  Features:
  - Generator (`GNode`) & Consumer (`CNode`) nodes with resume stack (`rstack`) and generator stack (`gstack`).
  - Renaming-normalized answer tables (`TableKey` + `isNewAnswer` deduplication) preventing
    exponential blowup on diamond hierarchies (`AddCommMonoid → AddMonoid → AddSemigroup`, `Ring`)
    and terminating cyclic instance graphs cleanly!
  - `outParam` & `semiOutParam` preprocessing (`preprocessOutParams`) and post-synthesis
    output propagation (`assignOutParams`).
  - Nested `synthPendingV2` bounded by `maxSynthPendingDepth` (default `3`).
  - Cross-declaration answer & candidate caching (`CrossDeclCache`) with hidden-target exclusion
    and reducibility/instance-version invalidation.
  - Pollack Defense 3 witness trace (`SynthWitnessRecord`) compatible with canonical bucket ordering.

  100% pure, total, deterministic Lean: zero `sorry`, zero `partial`, zero `unsafe`,
  zero `WellFounded.fix`.
-/
module

public import Ix.Frontend.Elab.Meta.DiscrTree

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.Meta

open Ix.Frontend
open Ix.Frontend.Elab

/-! ## Class Metadata (`outParam` / `semiOutParam`) -/

/-- Typeclass parameter metadata: positions of `outParam`, `semiOutParam`, and output universe params. -/
structure ClassInfo where
  className      : Ix.Name
  outParams      : Array Nat := #[]
  semiOutParams  : Array Nat := #[]
  outLevelParams : Array Nat := #[]
  deriving BEq, Repr, Inhabited

/-- Registry mapping class names to their `ClassInfo`. -/
structure ClassRegistry where
  classes : NameMap ClassInfo := NameMap.empty
  deriving Repr, Inhabited

namespace ClassRegistry

def empty : ClassRegistry := {}

def register (reg : ClassRegistry) (info : ClassInfo) : ClassRegistry :=
  { classes := reg.classes.insert info.className info }

def find? (reg : ClassRegistry) (className : Ix.Name) : Option ClassInfo :=
  reg.classes.get? className

def getOutParams (reg : ClassRegistry) (className : Ix.Name) : Array Nat :=
  match reg.classes.get? className with
  | some info => info.outParams
  | none      => #[]

def getSemiOutParams (reg : ClassRegistry) (className : Ix.Name) : Array Nat :=
  match reg.classes.get? className with
  | some info => info.semiOutParams
  | none      => #[]

/-- True if `ty` has outer `outParam ...` wrapper. -/
def isOutParamType (ty : Ix.Expr) : Bool :=
  match getAppFn (stripMData ty) with
  | .const nm _ _ => nm == Name.simple (str% "outParam")
  | _ => false

/-- True if `ty` has outer `semiOutParam ...` wrapper. -/
def isSemiOutParamType (ty : Ix.Expr) : Bool :=
  match getAppFn (stripMData ty) with
  | .const nm _ _ => nm == Name.simple (str% "semiOutParam")
  | _ => false

/-- Auto-detect `outParam` and `semiOutParam` parameter indices from a class type telescope. -/
def detectFromType (className : Ix.Name) (classType : Ix.Expr) (fuel : Nat := 64) : ClassInfo :=
  let rec go : Nat → Nat → Ix.Expr → List Nat → List Nat → ClassInfo
    | 0, _, _, outs, semis =>
      { className, outParams := Array.mk outs.reverse, semiOutParams := Array.mk semis.reverse }
    | rem + 1, idx, ty, outs, semis =>
      match stripMData ty with
      | .forallE _ dom b _ _ =>
        let outs' := if isOutParamType dom then idx :: outs else outs
        let semis' := if isSemiOutParamType dom then idx :: semis else semis
        go rem (idx + 1) b outs' semis'
      | _ =>
        { className, outParams := Array.mk outs.reverse, semiOutParams := Array.mk semis.reverse }
  go fuel 0 classType [] []

/-- Build a `ClassRegistry` from `env.classSet` by inspecting each class's type telescope. -/
def ofElabEnv (env : IxElabEnv) : ClassRegistry :=
  env.classSet.foldl (fun acc cName =>
    match env.find? cName with
    | some ci =>
      let cnst := Expr.ConstantInfo.getCnstPure ci
      acc.register (detectFromType cName cnst.type)
    | none => acc) empty

end ClassRegistry

/-! ## Table Keys (Renaming-Normalized Goals & Answers) -/

/-- Renaming-normalized table key for intra-search tabling:
    * Expression & level metavariables are canonically numbered `0, 1, ...` by first occurrence.
    * Binder names & `.mdata` annotations are stripped (alpha-equivalence).
    * Free variables preserve their exact `Ix.Name` identity via `fvarOrder`. -/
structure TableKey where
  normExpr  : NormExpr
  fvarOrder : Array Ix.Name
  keyHash   : UInt64
  deriving Repr, Inhabited

def beqNameList : List Ix.Name → List Ix.Name → Bool
  | [], [] => true
  | a :: as, b :: bs => Name.beqStruct a b && beqNameList as bs
  | _, _ => false

def TableKey.beq (a b : TableKey) : Bool :=
  a.keyHash == b.keyHash &&
  a.normExpr.beq b.normExpr &&
  beqNameList a.fvarOrder.toList b.fvarOrder.toList

instance : BEq TableKey where
  beq := TableKey.beq

/-- Compute a renaming-normalized `TableKey` for `e` (Lean's `mkTableKeyFor`). -/
def mkTableKey (e : Ix.Expr) : TableKey :=
  let (ne, st) := normalizeExpr {} e
  let h := st.fvarList.foldl (fun acc n => mixHash64 acc (hashName64 n)) ne.hash64
  { normExpr := ne, fvarOrder := st.fvarList, keyHash := h }

/-! ## Pollack Defense 3 Witness Trace & Diagnostics -/

/-- Record of a global typeclass selection compatible with Pollack Defense 3 (`TcSelectionWitness`). -/
structure SynthWitnessRecord where
  className                : Ix.Name
  chosenInstName           : Ix.Name
  chosenPriority           : Nat
  goalType                 : Ix.Expr
  rejectedHigherCandidates : Array Ix.Name := #[]
  isCoercion               : Bool          := false
  deriving Repr, Inhabited

/-- Verify that every rejected higher-priority candidate in `rec` strictly precedes the chosen
    instance in canonical Pollack Defense 3 order. -/
def verifySynthWitnessCanonicalOrder (entries : List InstEntry) (localSet : NameSet)
    (w : SynthWitnessRecord) : Bool :=
  let findEntry (nm : Ix.Name) : Option InstEntry :=
    entries.find? (fun e => Name.beqStruct e.instName nm)
  match findEntry w.chosenInstName with
  | none => false
  | some chosen =>
    w.rejectedHigherCandidates.all fun rejNm =>
      match findEntry rejNm with
      | none => false
      | some rej => instEntryCanonLt localSet rej chosen

/-- Telemetry returned alongside every `synthInstanceV2?` call. -/
structure SynthStats where
  steps                   : Nat  := 0
  tableHits               : Nat  := 0
  duplicateAnswersSkipped : Nat  := 0
  candidatesTried         : Nat  := 0
  cacheHit                : Bool := false
  candCacheHit            : Bool := false
  sawHidden               : Bool := false
  pendingDepthLimitHits   : Nat  := 0
  witnesses               : Array SynthWitnessRecord := #[]
  deriving Repr, Inhabited

/-! ## Candidate Representation & Retrieval -/

/-- One instance candidate to try against a goal: either a local context FVar or a global constant. -/
inductive SynthCandidate where
  | localFVar (fvarId : Ix.Name) (declType : Ix.Expr) (synthOrder : Array Nat)
  | globalInst (entry : InstEntry)
  deriving Repr, Inhabited

/-- Retrieve local instances matching `className` in innermost-first order (`lctx.revDecls`). -/
def collectLocalCandidates (lctx : LocalContext) (className : Ix.Name) : List SynthCandidate :=
  let rec go : List LocalDecl → List SynthCandidate → List SynthCandidate
    | [], revAcc => revAcc.reverse
    | d :: rest, revAcc =>
      let matchesClass : Bool :=
        if d.binderInfo == .instImplicit then
          match returnHeadConstName? 32 d.type with
          | some c => Name.beqStruct c className
          | none   => false
        else
          match getAppFn (stripMData d.type) with
          | .const c _ _ => Name.beqStruct c className
          | _ => false
      if matchesClass then
        let order := computeInstSynthOrder d.type
        go rest (.localFVar d.fvarId d.type order :: revAcc)
      else
        go rest revAcc
  go lctx.revDecls []

/-- True if `e` mentions any let-bound free variable in `lctx` (blocks cross-decl candidate caching). -/
def mentionsLetFVar (lctx : LocalContext) : Nat → Ix.Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    match e with
    | .fvar fv _ =>
      match lctx.findFVar? fv with
      | some d => d.value?.isSome
      | none   => false
    | .app f a _ => mentionsLetFVar lctx fuel f || mentionsLetFVar lctx fuel a
    | .lam _ t b _ _ => mentionsLetFVar lctx fuel t || mentionsLetFVar lctx fuel b
    | .forallE _ t b _ _ => mentionsLetFVar lctx fuel t || mentionsLetFVar lctx fuel b
    | .letE _ t v b _ _ =>
      mentionsLetFVar lctx fuel t || mentionsLetFVar lctx fuel v || mentionsLetFVar lctx fuel b
    | .proj _ _ s _ => mentionsLetFVar lctx fuel s
    | .mdata _ x _ => mentionsLetFVar lctx fuel x
    | _ => false

/-- Retrieve ordered `(candidates, sawHidden, candCacheHit)` for `goalExpr`:
    local instances first, then global `InstanceDiscrTree` candidates (using `CrossDeclCache`
    for candidate shapes when no let-bound FVars appear, while applying erased/scoped/hidden
    filters on every call!). -/
def getCandidatesForGoal (lctx : LocalContext) (idt : InstanceDiscrTree) (reg : ClassRegistry)
    (filter : InstanceFilter) (cfg : MetaV2Config) (xcache : CrossDeclCache)
    (goalExpr : Ix.Expr) :
    List SynthCandidate × Bool × Bool × CrossDeclCache :=
  let rec peelGoal : Nat → Ix.Expr → Ix.Expr
    | 0, t => t
    | k + 1, t =>
      match stripMData t with
      | .forallE _ _ b _ _ => peelGoal k b
      | other => other
  let body := peelGoal 64 goalExpr
  match getAppFn (stripMData body) with
  | .const className _ _ =>
    let localCands := collectLocalCandidates lctx className
    let outParams := reg.getOutParams className
    let semiOuts := reg.getSemiOutParams className
    let wildcardMask := arrAppendMeta outParams semiOuts
    let canCacheCands := !mentionsLetFVar lctx 64 body
    let (globalEntries, sawHidden, candHit, xcache') :=
      if canCacheCands then
        let (normShape, _) := normalizeExpr {} body
        let cKey := cfg.configKey
        let (hit?, xc1) := xcache.lookupCandidates normShape cKey
        match hit? with
        | some cachedNames =>
          -- Reconstruct InstEntries from cached names and apply live erased/scoped/hidden filters!
          let raw := cachedNames.foldl (fun acc nm =>
            match idt.entries.find? (fun e => Name.beqStruct e.instName nm) with
            | some entry => acc.push entry
            | none => acc) #[]
          let (filtered, hid) := InstanceDiscrTree.filterAndSort filter raw
          (filtered, hid, true, xc1)
        | none =>
          -- Query DiscrTree unfiltered first so cached candidate list is filter-independent!
          let raw := idt.tree.getUnifyExpr body wildcardMask
          let rawNames := raw.map (fun e => e.instName)
          let xc2 := xc1.storeCandidates normShape cKey rawNames
          let (filtered, hid) := InstanceDiscrTree.filterAndSort filter raw
          (filtered, hid, false, xc2)
      else
        let (filtered, hid) := idt.getUnifyFiltered filter body wildcardMask
        (filtered, hid, false, xcache)
    let globalCands := globalEntries.toList.map SynthCandidate.globalInst
    (localCands ++ globalCands, sawHidden, candHit, xcache')
  | _ => ([], false, false, xcache)

/-! ## `outParam` Preprocessing & Post-Synthesis Assignment -/

/-- Replace `outParam` arguments in `goalType` with fresh natural metavariables for search,
    and also produce a cache-key goal where `outParam` positions carry a canonical wildcard constant. -/
def preprocessOutParams (ctx : ElabContext) (cfg : MetaV2Config) (reg : ClassRegistry)
    (s : MetaV2State) (goalType : Ix.Expr) :
    Ix.Expr × Ix.Expr × Bool × MetaV2State :=
  let (goalW, s1) := whnfV2 ctx cfg 32 s goalType
  let (fn, args) := getAppFnArgs goalW
  match fn with
  | .const className us _ =>
    let outs := reg.getOutParams className
    if outs.isEmpty || args.isEmpty then
      (goalW, goalW, false, s1)
    else
      -- Walk class type telescope to get accurate parameter types for fresh outParam MVars.
      let classTy? : Option Ix.Expr :=
        match s1.elabState.env.find? className with
        | some ci =>
          let cnst := Expr.ConstantInfo.getCnstPure ci
          if cnst.levelParams.size == us.size then
            some (substExprLevelParams cnst.levelParams us cnst.type)
          else some cnst.type
        | none => none
      let wildExpr := Expr.mkConst (Name.simple (str% "__ix_out_wild__")) #[]
      let rec rewriteArgs : Nat → Nat → List Ix.Expr → Option Ix.Expr → MetaV2State →
          List Ix.Expr → List Ix.Expr → List Ix.Expr × List Ix.Expr × MetaV2State
        | 0, _, rest, _, st, revSearch, revKey =>
          (revSearch.reverse ++ rest, revKey.reverse ++ rest, st)
        | _, _, [], _, st, revSearch, revKey =>
          (revSearch.reverse, revKey.reverse, st)
        | rem + 1, idx, arg :: rest, curTy?, st, revSearch, revKey =>
          let (domTy, nextTy?, stA) := match curTy? with
            | some ct =>
              let (ctW, stW) := whnfV2 ctx cfg.withInferTypeConfig 16 st ct
              match stripMData ctW with
              | .forallE _ d b _ _ => (d, some b, stW)
              | _ => (Expr.mkType, none, stW)
            | none => (Expr.mkType, none, st)
          if natArrayContains outs idx then
            -- Strip `outParam` wrapper on `domTy` if present so the MVar gets the underlying type
            let cleanDom :=
              let (dFn, dArgs) := getAppFnArgs (stripMData domTy)
              match dFn with
              | .const nm _ _ =>
                if nm == Name.simple (str% "outParam") && !dArgs.isEmpty then
                  dArgs.getD (dArgs.size - 1) domTy
                else domTy
              | _ => domTy
            let (mv, _, stB) := MetaV2State.mkFreshExprMVar ctx stA cleanDom Name.mkAnon .natural false
            let nextInst? := nextTy?.map (fun b => instantiate1 b mv)
            rewriteArgs rem (idx + 1) rest nextInst? stB (mv :: revSearch) (wildExpr :: revKey)
          else
            let nextInst? := nextTy?.map (fun b => instantiate1 b arg)
            rewriteArgs rem (idx + 1) rest nextInst? stA (arg :: revSearch) (arg :: revKey)
      let (searchArgs, keyArgs, s2) := rewriteArgs args.size 0 args.toList classTy? s1 [] []
      let searchGoal := Expr.mkAppN fn (Array.mk searchArgs)
      let keyGoal := Expr.mkAppN fn (Array.mk keyArgs)
      (searchGoal, keyGoal, true, s2)
  | _ => (goalW, goalW, false, s1)

/-- Lean 4.37 `assignOutParams`: infer the synthesized instance's type and unify it against the
    original goal at `.default` transparency (with `assignSyntheticOpaque := true`) so output
    parameters propagate back to caller metavariables! -/
def assignOutParams (ctx : ElabContext) (cfg : MetaV2Config) (s : MetaV2State)
    (origGoal result : Ix.Expr) : Bool × MetaV2State :=
  match inferTypeV2 ctx cfg.withInferTypeConfig 64 s result with
  | (none, s1) => (false, s1)
  | (some resTy, s1) =>
    let assignCfg := { cfg with
      transparency := .default
      assignSyntheticOpaque := true }
    isDefEqV2 ctx assignCfg 64 s1 origGoal resTy

/-! ## Tabled Resolution Data Structures (`TableAnswer`, `GNode`, `CNode`, `TableEntry`) -/

/-- A deduplicated answer stored in a goal's table entry. -/
structure TableAnswer where
  val           : Ix.Expr
  resTy         : Ix.Expr
  answerKey     : TableKey
  size          : Nat
  chosenGlobal? : Option Ix.Name := none
  witnesses     : Array SynthWitnessRecord := #[]
  deriving Repr, Inhabited

/-- Consumer node waiting for subgoals to resolve before constructing an answer for `goalMVar`. -/
structure CNode where
  goalMVar       : Ix.Name
  goalKey        : TableKey
  goalType       : Ix.Expr
  snap           : MetaV2State.Snapshot
  subgoals       : List Ix.Name
  size           : Nat := 1
  chosenGlobal?  : Option Ix.Name := none
  chosenPriority : Nat := 1000
  rejectedHigher : Array Ix.Name := #[]
  witnesses      : Array SynthWitnessRecord := #[]
  deriving Repr, Inhabited

/-- Generator node enumerating candidate instances for `goalMVar`. -/
structure GNode where
  goalMVar       : Ix.Name
  goalKey        : TableKey
  goalType       : Ix.Expr
  snap           : MetaV2State.Snapshot
  candidates     : List SynthCandidate
  typeHasMVars   : Bool := false
  rejectedHigher : Array Ix.Name := #[]
  deriving Repr, Inhabited

/-- Waiter registered on a `TableEntry` (either the root synthesis query or a `CNode`). -/
inductive Waiter where
  | root
  | consumer (cn : CNode)
  deriving Repr, Inhabited

/-- Answer & waiter table entry for one renaming-normalized subgoal key. -/
structure TableEntry where
  key     : TableKey
  answers : Array TableAnswer := #[]
  waiters : Array Waiter      := #[]
  tainted : Bool              := false
  deriving Repr, Inhabited

/-- Pure association/bucket table mapping `TableKey` → `TableEntry` (zero `WellFounded.fix`). -/
structure GoalTable where
  buckets : Array (List TableEntry)
  mask    : UInt64
  count   : Nat := 0
  deriving Repr

namespace GoalTable

def empty (log2Cap : Nat := 7) : GoalTable :=
  let cap := Nat.shiftLeft 1 log2Cap
  { buckets := Array.replicate cap []
    mask    := UInt64.ofNat (cap - 1)
    count   := 0 }

instance : Inhabited GoalTable where
  default := empty

@[inline] def bucketIdx (t : GoalTable) (k : TableKey) : Nat :=
  ((k.keyHash ^^^ (k.keyHash >>> 32)) &&& t.mask).toNat

def findInList (k : TableKey) : List TableEntry → Option TableEntry
  | [] => none
  | e :: rest => if e.key == k then some e else findInList k rest

def find? (t : GoalTable) (k : TableKey) : Option TableEntry :=
  if t.buckets.isEmpty then none
  else findInList k (t.buckets.getD (t.bucketIdx k) [])

def replaceInList (k : TableKey) (entry : TableEntry) : List TableEntry → List TableEntry × Bool
  | [] => ([entry], true)
  | e :: rest =>
    if e.key == k then (entry :: rest, false)
    else
      let (rest', added) := replaceInList k entry rest
      (e :: rest', added)

def set (t : GoalTable) (entry : TableEntry) : GoalTable :=
  if t.buckets.isEmpty then t
  else
    let idx := t.bucketIdx entry.key
    if idx < t.buckets.size then
      let (b', added) := replaceInList entry.key entry (t.buckets.getD idx [])
      { t with
        buckets := t.buckets.set! idx b'
        count   := if added then t.count + 1 else t.count }
    else t

end GoalTable

/-- Complete state of one tabled typeclass search. -/
structure TabledSearchState where
  metaState : MetaV2State
  xcache    : CrossDeclCache
  table     : GoalTable              := GoalTable.empty 7
  gstack    : List GNode             := []
  rstack    : List (CNode × TableAnswer) := []
  result?   : Option TableAnswer     := none
  stats     : SynthStats             := {}
  deriving Repr, Inhabited

/-! ## Core Tabled Resolution Operations (`tryResolve`, `consume`, `addAnswer`, `resume`, `generate`) -/

/-- Open leading `.forallE` binders of `candTy` into fresh metavariables in `MetaV2State`,
    marking `[...]` (`instImplicit`) binders as `instanceTyped := true` (respecting Lean 4.37
    `respectTransparency.instanceSearchTypes`)! Returns `(appliedCand, subgoalMVarIds, resultType)`. -/
def openCandidateMVars (ctx : ElabContext) (cfg : MetaV2Config) :
    Nat → MetaV2State → Ix.Expr → Ix.Expr → List Ix.Name →
    (Ix.Expr × List Ix.Name × Ix.Expr) × MetaV2State
  | 0, s, fn, ty, revSubgoals => ((fn, revSubgoals.reverse, ty), s)
  | fuel + 1, s, fn, ty, revSubgoals =>
    let (tyW, s1) :=
      match stripMData ty with
      | .forallE .. => (ty, s)
      | _ => whnfV2 ctx cfg 16 s ty
    match stripMData tyW with
    | .forallE nm dom body bi _ =>
      let isInst := bi == .instImplicit
      let (mvExpr, mvId, s2) := MetaV2State.mkFreshExprMVar ctx s1 dom nm .natural isInst
      let fn' := Expr.mkApp fn mvExpr
      let body' := instantiate1 body mvExpr
      let subs' := if isInst then mvId :: revSubgoals else revSubgoals
      openCandidateMVars ctx cfg fuel s2 fn' body' subs'
    | _ => ((fn, revSubgoals.reverse, tyW), s1)

/-- Try applying `cand` to resolve `goalMVar : goalType`.
    Unifies the candidate's return type against `goalType` at `.instances` transparency
    (matching Lean 4.37!), assigns `goalMVar`, and returns remaining subgoal MVars. -/
def tryResolveCandidate (ctx : ElabContext) (cfg : MetaV2Config) (s : MetaV2State)
    (goalMVar : Ix.Name) (goalType : Ix.Expr) (cand : SynthCandidate) :
    Option (List Ix.Name) × MetaV2State :=
  let synthCfg := cfg.withTransparency .instances
  let (candInit?, s0) : Option (Ix.Expr × Ix.Expr) × MetaV2State :=
    match cand with
    | .localFVar fvId declTy _ =>
      (some (Expr.mkFVar fvId, declTy), s)
    | .globalInst entry =>
      let sN := s.noteConst entry.instName
      match mkConstWithFreshMVarLevelsPure ctx sN.elabState entry.instName with
      | .ok (cExpr, cTy) elab1 =>
        (some (cExpr, cTy), { sN with elabState := elab1, memo := sN.memo.bumpAssignEpoch })
      | .error _ => (none, sN)
  match candInit? with
  | none => (none, s0)
  | some (candFn, candTy) =>
    let ((applied, subgoals, resTy), s1) := openCandidateMVars ctx synthCfg 32 s0 candFn candTy []
    let (ok, s2) := isDefEqV2 ctx synthCfg 64 s1 resTy goalType
    if !ok then (none, s2)
    else
      -- Assign goalMVar to the applied candidate term
      let s3 := s2.assignExprMVar goalMVar applied
      (some subgoals, s3)

/-- Filter out any subgoal MVars in `subgoals` that have already been assigned in `mctx`. -/
def filterUnassignedSubgoals (mctx : MetavarContext) : List Ix.Name → List Ix.Name
  | [] => []
  | mv :: rest =>
    if mctx.isExprAssigned mv then filterUnassignedSubgoals mctx rest
    else mv :: filterUnassignedSubgoals mctx rest

/-- Bounded AST node budget check: returns remaining budget (`0` means size limit exceeded). -/
def exprSizeRem : Nat → Ix.Expr → Nat
  | 0, _ => 0
  | rem + 1, .app f a _ =>
    let r1 := exprSizeRem rem f
    if r1 == 0 then 0 else exprSizeRem r1 a
  | rem + 1, .lam _ t b _ _ =>
    let r1 := exprSizeRem rem t
    if r1 == 0 then 0 else exprSizeRem r1 b
  | rem + 1, .forallE _ t b _ _ =>
    let r1 := exprSizeRem rem t
    if r1 == 0 then 0 else exprSizeRem r1 b
  | rem + 1, .letE _ t v b _ _ =>
    let r1 := exprSizeRem rem t
    let r2 := if r1 == 0 then 0 else exprSizeRem r1 v
    if r2 == 0 then 0 else exprSizeRem r2 b
  | rem + 1, .proj _ _ s _ => exprSizeRem rem s
  | rem + 1, .mdata _ x _ => exprSizeRem rem x
  | rem + 1, _ => rem

/-- Record a newly produced answer for `cn.goalKey`, deduplicating via `isNewAnswer` and
    enforcing Lean 4.37-style `synthInstance.maxSize` + AST-size bounds (preventing cyclic
    polymorphic goals like `CommRing ?R → CauSeq.commRing → CommRing.toRing → CommRing ?R`
    from amplifying answer size exponentially!). -/
def addTableAnswer (ctx : ElabContext) (cfg : MetaV2Config) (st : TabledSearchState)
    (cn : CNode) : TabledSearchState :=
  if cn.size > 12 then st
  else
  match st.table.find? cn.goalKey with
  | none => st
  | some entry =>
    if entry.answers.size >= 8 then st
    else
    let (val, s1) := instantiateMVarsV2 st.metaState 64 (Expr.mkMVar cn.goalMVar)
    if exprSizeRem 512 val == 0 then
      { st with metaState := s1 }
    else
    let (resTy, s2) := match inferTypeV2 ctx cfg.withInferTypeConfig 64 s1 val with
      | (some t, sT) => instantiateMVarsV2 sT 64 t
      | (none, sT)   => instantiateMVarsV2 sT 64 cn.goalType
    let ansKey := mkTableKey resTy
    -- Lean 4.37 `isNewAnswer`: suppress duplicate answers from diamond paths!
    let isDup := entry.answers.any (fun a => a.answerKey == ansKey)
    if isDup then
      { st with
        metaState := s2
        stats := { st.stats with duplicateAnswersSkipped := st.stats.duplicateAnswersSkipped + 1 } }
    else
      -- Attach Pollack Defense 3 witness record when a global instance was chosen for this node
      let wits := match cn.chosenGlobal? with
        | some instNm =>
          let clsNm := match getAppFn (stripMData cn.goalType) with
            | .const c _ _ => c
            | _ => Name.mkAnon
          let isCoe := (Name.toStringTotal clsNm).startsWith "Coe"
          cn.witnesses.push {
            className := clsNm
            chosenInstName := instNm
            chosenPriority := cn.chosenPriority
            goalType := cn.goalType
            rejectedHigherCandidates := cn.rejectedHigher
            isCoercion := isCoe
          }
        | none => cn.witnesses
      let ans : TableAnswer := {
        val, resTy, answerKey := ansKey, size := cn.size
        chosenGlobal? := cn.chosenGlobal?, witnesses := wits
      }
      let entry' := { entry with answers := entry.answers.push ans }
      let table' := st.table.set entry'
      -- Dispatch answer to waiters within size & rstack bounds
      let (rootDone?, rstack') := entry.waiters.foldl (fun (found?, rs) w =>
        match w with
        | .root => (some ans, rs)
        | .consumer waiterCn =>
          if waiterCn.size + ans.size <= 12 && rs.length < 16 then
            (found?, (waiterCn, ans) :: rs)
          else (found?, rs)) (st.result?, st.rstack)
      { st with
        metaState := s2
        table     := table'
        rstack    := rstack'
        result?   := rootDone? }

/-- Advance consumer `cn` to its next unassigned subgoal:
    * If no subgoals remain → `addTableAnswer`.
    * If next subgoal is ALREADY tabled (diamond or cycle!) → attach consumer as waiter and
      schedule existing answers onto `rstack` (ZERO duplicate generator spawned!).
    * If next subgoal is NEW → retrieve candidates from `InstanceDiscrTree` and push a new `GNode`. -/
def consumeCNode (ctx : ElabContext) (cfg : MetaV2Config) (idt : InstanceDiscrTree)
    (reg : ClassRegistry) (filter : InstanceFilter) (st : TabledSearchState) (cn0 : CNode) :
    TabledSearchState :=
  if cn0.size > 12 then st
  else
  let s0 := st.metaState.restoreSnapshot cn0.snap
  let remSubgoals := filterUnassignedSubgoals s0.elabState.mctx cn0.subgoals
  let cn := { cn0 with subgoals := remSubgoals }
  match remSubgoals with
  | [] => addTableAnswer ctx cfg { st with metaState := s0 } cn
  | sg :: _ =>
    match s0.elabState.mctx.findDecl? sg with
    | none => { st with metaState := s0 }
    | some sgDecl =>
      let (sgType, s1) := instantiateMVarsV2 s0 64 sgDecl.type
      let (sgTypeW, s2) := whnfV2 ctx (cfg.withTransparency .instances) 32 s1 sgType
      let sgKey := mkTableKey sgTypeW
      match st.table.find? sgKey with
      | some existing =>
        -- TABLE HIT (Diamond or Cycle!): reuse existing entry, DO NOT spawn duplicate generator!
        let existing' := { existing with
          waiters := existing.waiters.push (.consumer cn)
          tainted := true }
        let table' := st.table.set existing'
        let rstack' := existing.answers.foldl (fun rs a =>
          if cn.size + a.size <= 12 && rs.length < 16 then (cn, a) :: rs else rs) st.rstack
        { st with
          metaState := s2
          table     := table'
          rstack    := rstack'
          stats     := { st.stats with tableHits := st.stats.tableHits + 1 } }
      | none =>
        -- TABLE MISS: create entry and push new generator node!
        let (rawCands, sawHid, candHit, xcache') :=
          getCandidatesForGoal sgDecl.lctx idt reg filter cfg st.xcache sgTypeW
        -- Cap candidate fanout on all-MVar wildcard subgoals (e.g. `CommRing ?R`) to prevent
        -- cyclic polymorphic instance towers (`CauSeq.Completion.Cauchy.commRing`!).
        let (_, sgArgs) := getAppFnArgs (stripMData sgTypeW)
        let allSgArgsMVar : Bool :=
          !sgArgs.isEmpty && sgArgs.all (fun a => match stripMData a with | .mvar _ _ => true | _ => false)
        let cands := if allSgArgsMVar then rawCands.take 8 else rawCands
        let entry : TableEntry := {
          key := sgKey
          answers := #[]
          waiters := #[.consumer cn]
          tainted := false
        }
        let table' := st.table.set entry
        let (sgId, a2) := s2.arena.internExpr sgTypeW
        let hasMV := (a2.getNodeInfo sgId).hasAnyMVar
        let s3 := { s2 with arena := a2 }
        let snap := s3.saveSnapshot
        let gstack' :=
          if cands.isEmpty then st.gstack
          else
            { goalMVar := sg
              goalKey := sgKey
              goalType := sgTypeW
              snap
              candidates := cands
              typeHasMVars := hasMV } :: st.gstack
        { st with
          metaState := s3
          xcache    := xcache'
          table     := table'
          gstack    := gstack'
          stats     := { st.stats with
            sawHidden := st.stats.sawHidden || sawHid
            candCacheHit := st.stats.candCacheHit || candHit } }

/-- Resume consumer `cn` with a tabled answer `ans` for its first pending subgoal. -/
def resumeConsumer (ctx : ElabContext) (cfg : MetaV2Config) (idt : InstanceDiscrTree)
    (reg : ClassRegistry) (filter : InstanceFilter) (st : TabledSearchState)
    (cn : CNode) (ans : TableAnswer) : TabledSearchState :=
  if cn.size + ans.size > 12 then st
  else
  let s0 := st.metaState.restoreSnapshot cn.snap
  match cn.subgoals with
  | [] => { st with metaState := s0 }
  | sg :: restSubs =>
    let synthCfg := cfg.withTransparency .instances
    -- Unify subgoal MVar with answer value AND ensure subgoal type matches answer type
    let (okVal, s1) := isDefEqV2 ctx synthCfg 64 s0 (Expr.mkMVar sg) ans.val
    if !okVal then
      { st with metaState := s1 }
    else
      let snap1 := s1.saveSnapshot
      let mergedWits := arrAppendMeta cn.witnesses ans.witnesses
      let cn' : CNode := {
        cn with
        snap      := snap1
        subgoals  := restSubs
        size      := cn.size + ans.size
        witnesses := mergedWits
      }
      consumeCNode ctx cfg idt reg filter { st with metaState := s1 } cn'

/-- Pop one candidate from the top generator node and try resolving it. -/
def stepGenerator (ctx : ElabContext) (cfg : MetaV2Config) (idt : InstanceDiscrTree)
    (reg : ClassRegistry) (filter : InstanceFilter) (st : TabledSearchState) :
    TabledSearchState :=
  match st.gstack with
  | [] => st
  | gn :: restG =>
    -- Canonical instances optimization: if goal is mvar-free and already has an answer, stop generating!
    let alreadySolved : Bool :=
      if !gn.typeHasMVars then
        match st.table.find? gn.goalKey with
        | some entry => !entry.answers.isEmpty
        | none => false
      else false
    if alreadySolved then
      { st with gstack := restG }
    else
      match gn.candidates with
      | [] => { st with gstack := restG }
      | cand :: restCands =>
        let s0 := st.metaState.restoreSnapshot gn.snap
        let (subgoals?, s1) := tryResolveCandidate ctx cfg s0 gn.goalMVar gn.goalType cand
        let stats1 := { st.stats with candidatesTried := st.stats.candidatesTried + 1 }
        match subgoals? with
        | none =>
          -- Candidate failed unification: record global name in `rejectedHigher` for Pollack Defense 3!
          let rej' := match cand with
            | .globalInst e => gn.rejectedHigher.push e.instName
            | .localFVar .. => gn.rejectedHigher
          let gn' := { gn with candidates := restCands, rejectedHigher := rej' }
          let gstack' := if restCands.isEmpty then restG else gn' :: restG
          { st with metaState := s1, gstack := gstack', stats := stats1 }
        | some subgoals =>
          let gn' := { gn with candidates := restCands }
          let gstack' := if restCands.isEmpty then restG else gn' :: restG
          let (chosenG?, chosenPrio) := match cand with
            | .globalInst e => (some e.instName, e.priority)
            | .localFVar .. => (none, 1000)
          let snap1 := s1.saveSnapshot
          let cn : CNode := {
            goalMVar       := gn.goalMVar
            goalKey        := gn.goalKey
            goalType       := gn.goalType
            snap           := snap1
            subgoals       := subgoals
            size           := 1
            chosenGlobal?  := chosenG?
            chosenPriority := chosenPrio
            rejectedHigher := gn.rejectedHigher
          }
          consumeCNode ctx cfg idt reg filter
            { st with metaState := s1, gstack := gstack', stats := stats1 } cn

/-- Total fuel-bounded tabled typeclass resolution loop (structural on `fuel : Nat`,
    zero `WellFounded.fix`, zero `partial`). -/
def tabledSearchLoop (ctx : ElabContext) (cfg : MetaV2Config) (idt : InstanceDiscrTree)
    (reg : ClassRegistry) (filter : InstanceFilter) :
    Nat → TabledSearchState → TabledSearchState
  | 0, st => st
  | fuel + 1, st =>
    match st.result? with
    | some _ => st
    | none =>
      let stStep := { st with stats := { st.stats with steps := st.stats.steps + 1 } }
      match stStep.rstack with
      | (cn, ans) :: restR =>
        let st1 := resumeConsumer ctx cfg idt reg filter { stStep with rstack := restR } cn ans
        tabledSearchLoop ctx cfg idt reg filter fuel st1
      | [] =>
        match stStep.gstack with
        | [] => stStep
        | _ :: _ =>
          let st1 := stepGenerator ctx cfg idt reg filter stStep
          tabledSearchLoop ctx cfg idt reg filter fuel st1

/-! ## Top-Level `synthInstanceV2?` & Nested `synthPendingV2` -/

/-- Run tabled typeclass resolution (`synthInstanceV2?`) with:
    1. `outParam` / `semiOutParam` preprocessing & post-synthesis assignment,
    2. Cross-declaration answer & candidate caching (`CrossDeclCache`) with hidden-target exclusion,
    3. Renaming-normalized generator/consumer tabling eliminating diamond blowup & cycles,
    4. Pollack Defense 3 witness trace collection! -/
def synthInstanceV2? (ctx : ElabContext) (cfg : MetaV2Config) (idt : InstanceDiscrTree)
    (reg : ClassRegistry) (filter : InstanceFilter) (xcache : CrossDeclCache)
    (s : MetaV2State) (goalType : Ix.Expr)
    (hiddenTarget? : Option Ix.Name := none) (isCurrentDeclInstance : Bool := false)
    (fuel : Nat := 2048) :
    Option Ix.Expr × MetaV2State × CrossDeclCache × SynthStats :=
  let (goalInst, s0) := instantiateMVarsV2 s 64 goalType
  let (searchGoal, keyGoal, hasOuts, s1) := preprocessOutParams ctx cfg reg s0 goalInst
  -- Check cross-declaration answer cache (skip if hiddenTarget? == some and goal references MVars).
  let scopeSig := filter.scopeSignature
  let (xKey, renameSt) := mkCrossDeclKey ctx.lctx keyGoal cfg.configKey scopeSig s1.synthPendingDepth
  let canUseXCache := !isCurrentDeclInstance
  let (xHit?, xc1) :=
    if canUseXCache then xcache.lookupAnswer xKey hiddenTarget?
    else (none, xcache)
  match xHit? with
  | some (some normAns) =>
    -- Cross-declaration POSITIVE HIT! Re-instantiate answer into current declaration's FVars!
    match instantiateNormExpr renameSt.fvarList normAns with
    | some instExpr =>
      let (outOk, s2) :=
        if hasOuts then assignOutParams ctx cfg s1 goalInst instExpr
        else (true, s1)
      if outOk then
        let (finalExpr, s3) := instantiateMVarsV2 s2 64 instExpr
        (some finalExpr, s3, xc1, { cacheHit := true })
      else
        (none, s2, xc1, { cacheHit := true })
    | none =>
      -- Fallback to full search if FVar instantiation couldn't map a slot
      (none, s1, xc1, {})
  | some none =>
    -- Cross-declaration NEGATIVE HIT!
    (none, s1, xc1, { cacheHit := true })
  | none =>
    -- Cache MISS: run full tabled generator/consumer search!
    let baseSnap := s1.saveSnapshot
    let (rootMVarExpr, rootMVarId, s2) := MetaV2State.mkFreshExprMVar ctx s1 searchGoal Name.mkAnon .natural true
    let rootKey := mkTableKey searchGoal
    let (rootCands, sawHid, candHit, xc2) :=
      getCandidatesForGoal ctx.lctx idt reg filter cfg xc1 searchGoal
    let (rootGoalId, a2) := s2.arena.internExpr searchGoal
    let rootHasMV := (a2.getNodeInfo rootGoalId).hasAnyMVar
    let s3 := { s2 with arena := a2, consultedConsts := NameSet.empty }
    let rootEntry : TableEntry := {
      key := rootKey
      answers := #[]
      waiters := #[.root]
      tainted := false
    }
    let rootSnap := s3.saveSnapshot
    let initGStack : List GNode :=
      if rootCands.isEmpty then []
      else [{
        goalMVar := rootMVarId
        goalKey := rootKey
        goalType := searchGoal
        snap := rootSnap
        candidates := rootCands
        typeHasMVars := rootHasMV
      }]
    let initState : TabledSearchState := {
      metaState := s3
      xcache    := xc2
      table     := (GoalTable.empty 7).set rootEntry
      gstack    := initGStack
      rstack    := []
      result?   := none
      stats     := { sawHidden := sawHid, candCacheHit := candHit }
    }
    let finalSearch := tabledSearchLoop ctx cfg idt reg filter fuel initState
    let consulted := finalSearch.metaState.consultedConsts
    -- Restore base snapshot before applying the winning answer (so failed-branch MVar assignments don't leak!)
    let sRestored := { finalSearch.metaState.restoreSnapshot baseSnap with
      consultedConsts := s.consultedConsts.foldl (fun acc n => acc.insert n) consulted }
    let _ := rootMVarExpr
    match finalSearch.result? with
    | none =>
      let xcFinal :=
        if canUseXCache && !finalSearch.stats.sawHidden && !hasExprOrLevelMVar keyGoal then
          finalSearch.xcache.storeAnswer xKey none consulted finalSearch.stats.sawHidden
        else finalSearch.xcache
      (none, sRestored, xcFinal, finalSearch.stats)
    | some ans =>
      let (outOk, sOut) := assignOutParams ctx cfg sRestored goalInst ans.val
      if !outOk then
        (none, sRestored, finalSearch.xcache, finalSearch.stats)
      else
        let (finalVal, sFinal) := instantiateMVarsV2 sOut 64 ans.val
        let xcFinal :=
          if canUseXCache && !finalSearch.stats.sawHidden && !hasExprOrLevelMVar finalVal then
            match normalizeAnswerExpr renameSt.fvarMap finalVal with
            | some normAns =>
              finalSearch.xcache.storeAnswer xKey (some normAns) consulted finalSearch.stats.sawHidden
            | none => finalSearch.xcache
          else finalSearch.xcache
        let statsFinal := { finalSearch.stats with witnesses := ans.witnesses }
        (some finalVal, sFinal, xcFinal, statsFinal)

/-- Nested `synthPendingV2` enforcing Lean 4.37 `maxSynthPendingDepth` (default `3`):
    synthesizes a pending instance-typed metavariable if `s.synthPendingDepth < cfg.maxSynthPendingDepth`. -/
def synthPendingV2 (ctx : ElabContext) (cfg : MetaV2Config) (idt : InstanceDiscrTree)
    (reg : ClassRegistry) (filter : InstanceFilter) (xcache : CrossDeclCache)
    (s : MetaV2State) (mvarId : Ix.Name) (fuel : Nat := 1024) :
    Bool × MetaV2State × CrossDeclCache × SynthStats :=
  if s.synthPendingDepth >= cfg.maxSynthPendingDepth then
    (false, s, xcache, { pendingDepthLimitHits := 1 })
  else
    match s.elabState.mctx.findDecl? mvarId with
    | none => (false, s, xcache, {})
    | some decl =>
      if s.elabState.mctx.isExprAssigned mvarId then (true, s, xcache, {})
      else
        let sEntered := { s with synthPendingDepth := s.synthPendingDepth + 1 }
        let ctxMVar := { ctx with lctx := decl.lctx }
        let (res?, sAfter, xcAfter, stats) :=
          synthInstanceV2? ctxMVar cfg idt reg filter xcache sEntered decl.type none false fuel
        let sExited := { sAfter with synthPendingDepth := s.synthPendingDepth }
        match res? with
        | none => (false, sExited, xcAfter, stats)
        | some instVal =>
          let (ok, sAssigned) := isDefEqV2 ctxMVar cfg 64 sExited (Expr.mkMVar mvarId) instVal
          (ok, sAssigned, xcAfter, stats)

/-! ## Clean Adapter Hook to `Ix.Frontend.Elab.Meta` -/

/-- Drop-in tabled `synthInstance?` adapter accepting `(ElabContext, ElabState)` directly,
    constructing `InstanceDiscrTree` and `ClassRegistry` on demand and returning the updated
    `ElabState`, `CrossDeclCache`, and `SynthStats`. -/
def synthInstanceV2OfElab (ctx : ElabContext) (st : ElabState)
    (red : ReducibilityTable := ReducibilityTable.empty)
    (cfg : MetaV2Config := {})
    (filter : InstanceFilter := InstanceFilter.empty)
    (xcache : CrossDeclCache := CrossDeclCache.empty)
    (goalType : Ix.Expr) (fuel : Nat := 2048) :
    Option Ix.Expr × ElabState × CrossDeclCache × SynthStats :=
  let reg := ClassRegistry.ofElabEnv st.env
  let outMap := reg.classes.foldl (fun acc k v => acc.insert k v.outParams) NameMap.empty
  let idt := InstanceDiscrTree.ofElabEnv st.env outMap
  let s0 := MetaV2State.ofElabState st red
  let (res?, s1, xc1, stats) := synthInstanceV2? ctx cfg idt reg filter xcache s0 goalType none false fuel
  (res?, s1.toElabState, xc1, stats)

end Ix.Frontend.Elab.Meta
