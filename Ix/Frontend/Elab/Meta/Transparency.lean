/-
  Ix.Frontend.Elab.Meta.Transparency: Full Lean 4.37 transparency & reducibility engine,
  `respectTransparency` / `respectTransparency.types` assignment rules, `smartUnfolding`
  (`_sunfold` + `sunfoldMatch` / `sunfoldMatchAlt`), lazy delta height/heuristic ordering,
  and fast `isProofQuick` / `isPropQuick` predicates avoiding full `inferType`.

  100% pure, total, deterministic Lean: zero `sorry`, zero `partial`, zero `unsafe`,
  zero `WellFounded.fix`.
-/
module

public import Ix.Frontend.Elab.Meta.Memo

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.Meta

open Ix.Frontend
open Ix.Frontend.Elab

/-! ## Lean 4.37 TransparencyMode & ReducibilityStatus -/

/-- Full Lean 4.37 transparency hierarchy (including `.implicit` for `respectTransparency`). -/
inductive TransparencyMode where
  | none
  | reducible
  | instances
  | implicit
  | default
  | all
  deriving BEq, DecidableEq, Repr, Inhabited

namespace TransparencyMode

@[inline] def rank : TransparencyMode → Nat
  | .none      => 0
  | .reducible => 1
  | .instances => 2
  | .implicit  => 3
  | .default   => 4
  | .all       => 5

@[inline] def toBits : TransparencyMode → UInt64
  | .none      => 0
  | .reducible => 1
  | .instances => 2
  | .implicit  => 3
  | .default   => 4
  | .all       => 5

@[inline] def le (a b : TransparencyMode) : Bool :=
  Nat.ble a.rank b.rank

/-- Return the more permissive of `cur` and `floor` (Lean's `withAtLeastTransparency`). -/
@[inline] def atLeast (cur floor : TransparencyMode) : TransparencyMode :=
  if Nat.ble cur.rank floor.rank then floor else cur

end TransparencyMode

/-- Full Lean 4.37 declaration reducibility status. -/
inductive ReducibilityStatus where
  | reducible
  | semireducible
  | irreducible
  | implicitReducible
  | instanceReducible
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Structure eta mode matching Lean 4.37 `Meta.EtaStructMode`. -/
inductive EtaStructMode where
  | all
  | notClasses
  | none
  deriving BEq, DecidableEq, Repr, Inhabited

namespace EtaStructMode

@[inline] def toBits : EtaStructMode → UInt64
  | .all        => 0
  | .notClasses => 1
  | .none       => 2

end EtaStructMode

/-- Three-valued logic (`LBool`) for quick proof/prop checks without full `inferType`. -/
inductive LBool where
  | false
  | true
  | undef
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Metavariable kind (Lean 4.37 `MetavarKind`). -/
inductive MVarKind where
  | natural
  | synthetic
  | syntheticOpaque
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Per-metavariable metadata supporting `respectTransparency` & instance-typed assignments. -/
structure MVarMeta where
  kind          : MVarKind := .natural
  instanceTyped : Bool     := false
  depth         : Nat      := 0
  deriving BEq, Repr, Inhabited

/-! ## Reducibility & Matcher Metadata Tables -/

/-- Pure reducibility overlay over `IxElabEnv` + `Lean.ReducibilityHints`,
    tracking `@[reducible]`, `@[irreducible]`, `@[implicit_reducible]`, `@[instance]`,
    `@[match_pattern]` constants, and reducibility version counter. -/
structure ReducibilityTable where
  statuses      : NameMap ReducibilityStatus := NameMap.empty
  matchPatterns : NameSet                    := NameSet.empty
  version       : Nat                        := 1
  deriving Repr, Inhabited

namespace ReducibilityTable

def empty : ReducibilityTable := {}

def setStatus (t : ReducibilityTable) (nm : Ix.Name) (st : ReducibilityStatus) : ReducibilityTable :=
  { t with statuses := t.statuses.insert nm st, version := t.version + 1 }

def addMatchPattern (t : ReducibilityTable) (nm : Ix.Name) : ReducibilityTable :=
  { t with matchPatterns := t.matchPatterns.insert nm }

/-- Resolve effective `ReducibilityStatus` for `nm`: explicit attribute wins over `ReducibilityHints`. -/
def getStatus (t : ReducibilityTable) (env : IxElabEnv) (nm : Ix.Name) : ReducibilityStatus :=
  match t.statuses.get? nm with
  | some st => st
  | none =>
    match env.find? nm with
    | some (.defnInfo dval) =>
      match dval.hints with
      | .abbrev    => .reducible
      | .opaque    => .irreducible
      | .regular _ => .semireducible
    | _ => .irreducible

/-- Lean 4.37 `canUnfoldDefault`: whether a constant with status `r` unfolds under `mode`. -/
@[inline] def canUnfoldStatus (mode : TransparencyMode) (r : ReducibilityStatus) : Bool :=
  match mode with
  | .none      => false
  | .all       => true
  | .default   => r != .irreducible
  | .implicit  => r == .reducible || r == .instanceReducible || r == .implicitReducible
  | .instances => r == .reducible || r == .instanceReducible
  | .reducible => r == .reducible

/-- Built-in matcher-discriminant definitions Lean's `canUnfoldAtMatcher` always allows. -/
def isBuiltInMatcherUnfold (nm : Ix.Name) : Bool :=
  nm == Name.mkStr2 (str% "OfNat") (str% "ofNat") ||
  nm == Name.mkStr2 (str% "NatCast") (str% "natCast") ||
  nm == Name.mkStr2 (str% "Zero") (str% "zero") ||
  nm == Name.mkStr2 (str% "One") (str% "one") ||
  nm == Name.simple (str% "decEq") ||
  nm == Name.mkStr2 (str% "Nat") (str% "decEq") ||
  nm == Name.mkStr2 (str% "Char") (str% "ofNat") ||
  nm == Name.mkStr2 (str% "String") (str% "decEq") ||
  nm == Name.mkStr2 (str% "Fin") (str% "ofNat") ||
  nm == Name.mkStr2 (str% "HMod") (str% "hMod") ||
  nm == Name.mkStr2 (str% "Mod") (str% "mod")

/-- Whether `nm` may be δ-unfolded under `mode` (and optional `atMatcher` rule). -/
def canUnfold (t : ReducibilityTable) (env : IxElabEnv) (mode : TransparencyMode)
    (nm : Ix.Name) (atMatcher : Bool := false) : Bool :=
  match env.find? nm with
  | some (.defnInfo _) =>
    let st := t.getStatus env nm
    if canUnfoldStatus mode st then true
    else if atMatcher then t.matchPatterns.contains nm || isBuiltInMatcherUnfold nm
    else false
  | _ => false

end ReducibilityTable

/-- Matcher rule for `smartUnfolding` (`sunfoldMatch` / `sunfoldMatchAlt`):
    maps constructor head name to `(altIdx, numFields)` for a registered matcher constant. -/
structure MatcherRule where
  ctorName  : Ix.Name
  altIdx    : Nat
  numFields : Nat
  deriving BEq, Repr, Inhabited

/-- Registered auxiliary matcher info (e.g., `foo.match_1`) for `smartUnfolding`. -/
structure MatcherInfo where
  matcherName : Ix.Name
  numParams   : Nat
  numDiscrs   : Nat
  numAlts     : Nat
  rules       : List MatcherRule := []
  catchAllAlt? : Option Nat := none
  deriving Repr, Inhabited

/-! ## MetaV2 Configuration & `respectTransparency` Options -/

/-- Complete Lean 4.37 MetaV2 reduction & definitional equality configuration. -/
structure MetaV2Config where
  transparency               : TransparencyMode := .default
  /-- `backward.isDefEq.respectTransparency` (Lean 4.35–4.37 default: `true`). -/
  respectTransparency        : Bool             := true
  /-- `backward.isDefEq.respectTransparency.types` (default: `true`). -/
  respectTransparencyTypes   : Bool             := true
  /-- `backward.isDefEq.respectTransparency.instanceSearchTypes` (default: `true`). -/
  respectInstanceSearchTypes : Bool             := true
  /-- Enable `_sunfold` + `sunfoldMatch`/`sunfoldMatchAlt` smart unfolding. -/
  smartUnfolding             : Bool             := true
  /-- Enable proof irrelevance in `isDefEq`. -/
  proofIrrelevance           : Bool             := true
  /-- Structure eta reduction mode. -/
  etaStruct                  : EtaStructMode    := .all
  /-- Enable ζ (let) and ζ-δ (local let fvar) reduction. -/
  zeta                       : Bool             := true
  zetaDelta                  : Bool             := true
  beta                       : Bool             := true
  iota                       : Bool             := true
  /-- Allow assigning `.syntheticOpaque` MVars (e.g., inside `assignOutParams`). -/
  assignSyntheticOpaque      : Bool             := false
  /-- True while normalizing matcher discriminants (`canUnfoldAtMatcher`). -/
  atMatcher                  : Bool             := false
  /-- Maximum nested `synthPending` depth (Mathlib / Lean 4.37 default: `3`). -/
  maxSynthPendingDepth       : Nat              := 3
  deriving BEq, Repr, Inhabited

namespace MetaV2Config

@[inline] def respectTransparencyAtTypes (cfg : MetaV2Config) : Bool :=
  cfg.respectTransparency && cfg.respectTransparencyTypes

@[inline] def withTransparency (cfg : MetaV2Config) (m : TransparencyMode) : MetaV2Config :=
  { cfg with transparency := m }

@[inline] def withAtLeast (cfg : MetaV2Config) (m : TransparencyMode) : MetaV2Config :=
  { cfg with transparency := cfg.transparency.atLeast m }

/-- Config used for comparing implicit arguments & assignment types when `respectTransparency` is enabled. -/
@[inline] def withImplicitConfig (cfg : MetaV2Config) : MetaV2Config :=
  { cfg with
    transparency := cfg.transparency.atLeast .implicit
    beta := true, iota := true, zeta := true }

/-- Legacy config used for assignment type checks when `respectTransparency.types` is disabled. -/
@[inline] def withInferTypeConfig (cfg : MetaV2Config) : MetaV2Config :=
  { cfg with
    transparency := cfg.transparency.atLeast .default
    beta := true, iota := true, zeta := true }

/-- Pack all reduction-affecting configuration flags into a deterministic 64-bit memo key. -/
def configKey (cfg : MetaV2Config) : UInt64 :=
  let b (v : Bool) (shift : UInt64) : UInt64 := if v then (1 : UInt64) <<< shift else 0
  cfg.transparency.toBits |||
  (cfg.etaStruct.toBits <<< 4) |||
  b cfg.respectTransparency 8 |||
  b cfg.respectTransparencyTypes 9 |||
  b cfg.respectInstanceSearchTypes 10 |||
  b cfg.smartUnfolding 11 |||
  b cfg.proofIrrelevance 12 |||
  b cfg.zeta 13 |||
  b cfg.zetaDelta 14 |||
  b cfg.beta 15 |||
  b cfg.iota 16 |||
  b cfg.assignSyntheticOpaque 17 |||
  b cfg.atMatcher 18

end MetaV2Config

/-! ## Lazy Delta Height & Heuristic Ordering -/

/-- Action returned by lazy delta heuristic comparison. -/
inductive LazyDeltaAction where
  | none
  | unfoldLeft
  | unfoldRight
  | unfoldBoth
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Reducibility height of a definition constant (Lean 4.37 `getHeight`):
    `.abbrev` gets max height so abbreviations unfold before regular definitions;
    `.regular h` gets `h`; `.opaque` gets `0`. -/
def constHeight? (env : IxElabEnv) (nm : Ix.Name) : Option Nat :=
  match env.find? nm with
  | some (.defnInfo dval) =>
    match dval.hints with
    | .abbrev    => some 0xFFFFFFFF
    | .regular h => some h.toNat
    | .opaque    => some 0
  | _ => none

/-- Choose which side(s) to δ-unfold in lazy delta reduction, respecting `TransparencyMode`
    and unfolding higher-height definitions first (matching Lean's `lazyDeltaReductionStep`). -/
def chooseLazyDeltaStep (red : ReducibilityTable) (env : IxElabEnv) (mode : TransparencyMode)
    (lhsConst? rhsConst? : Option Ix.Name) (atMatcher : Bool := false) : LazyDeltaAction :=
  let canL := match lhsConst? with
    | some c => red.canUnfold env mode c atMatcher
    | none   => false
  let canR := match rhsConst? with
    | some c => red.canUnfold env mode c atMatcher
    | none   => false
  match canL, canR with
  | false, false => .none
  | true,  false => .unfoldLeft
  | false, true  => .unfoldRight
  | true,  true  =>
    let hL := (lhsConst?.bind (constHeight? env)).getD 0
    let hR := (rhsConst?.bind (constHeight? env)).getD 0
    if hL > hR then .unfoldLeft
    else if hR > hL then .unfoldRight
    else .unfoldBoth

/-! ## Smart Unfolding Annotations (`sunfoldMatch`, `sunfoldMatchAlt`) -/

def sunfoldMatchTag    : Ix.Name := Name.simple (str% "sunfoldMatch")
def sunfoldMatchAltTag : Ix.Name := Name.simple (str% "sunfoldMatchAlt")

/-- Wrap `e` with Lean's `sunfoldMatch` `.mdata` annotation. -/
def mkSunfoldMatch (e : Ix.Expr) : Ix.Expr :=
  Expr.mkMData #[(sunfoldMatchTag, .ofBool true)] e

/-- Wrap `e` with Lean's `sunfoldMatchAlt` `.mdata` annotation. -/
def mkSunfoldMatchAlt (e : Ix.Expr) : Ix.Expr :=
  Expr.mkMData #[(sunfoldMatchAltTag, .ofBool true)] e

/-- Check if an `.mdata` kv array carries a specific annotation key. -/
def hasMDataKey (key : Ix.Name) : List (Ix.Name × Ix.DataValue) → Bool
  | [] => false
  | (k, _) :: rest => if Name.beqStruct k key then true else hasMDataKey key rest

def isSunfoldMatchExpr : Ix.Expr → Option Ix.Expr
  | .mdata d inner _ => if hasMDataKey sunfoldMatchTag d.toList then some inner else none
  | _ => none

def isSunfoldMatchAltExpr : Ix.Expr → Option Ix.Expr
  | .mdata d inner _ => if hasMDataKey sunfoldMatchAltTag d.toList then some inner else none
  | _ => none

/-- Look up the `<c>._sunfold` auxiliary definition for `c`, if present in `env`. -/
def findSunfoldDef? (env : IxElabEnv) (c : Ix.Name) : Option Ix.DefinitionVal :=
  let sunfName := Name.mkStr c (str% "_sunfold")
  match env.find? sunfName with
  | some (.defnInfo dval) => some dval
  | _ => none

/-! ## Fast Proof-Irrelevance Quick Predicates (`isPropQuick`, `isProofQuick`) -/

/-- True if level `u` is provably zero. -/
def isLevelZeroQuick : Ix.Level → Bool
  | .zero _ => true
  | .max a b _ => isLevelZeroQuick a && isLevelZeroQuick b
  | .imax _ b _ => isLevelZeroQuick b
  | _ => false

/-- True if level `u` is provably strictly greater than zero (`Sort (u + 1)`). -/
def isLevelNeverZeroQuick : Ix.Level → Bool
  | .succ _ _ => true
  | .max a b _ => isLevelNeverZeroQuick a || isLevelNeverZeroQuick b
  | .imax _ b _ => isLevelNeverZeroQuick b
  | _ => false

/-- Retrieve the head type of a constant, FVar, or MVar without running full `inferType`. -/
def quickHeadType? (env : IxElabEnv) (lctx : LocalContext) (mctx : MetavarContext) :
    Ix.Expr → Option Ix.Expr
  | .const nm us _ =>
    match env.find? nm with
    | some ci =>
      let cnst := Expr.ConstantInfo.getCnstPure ci
      if cnst.levelParams.isEmpty then some cnst.type
      else if cnst.levelParams.size == us.size then
        some (substExprLevelParams cnst.levelParams us cnst.type)
      else none
    | none => none
  | .fvar fv _ =>
    match lctx.findFVar? fv with
    | some d => some d.type
    | none   => none
  | .mvar mv _ =>
    match mctx.findDecl? mv with
    | some d => some d.type
    | none   => none
  | _ => none

/-- Check whether `e` (stripped of `outParam` / `semiOutParam`) applied to `numArgs` args yields `Prop`. -/
def checkSortPropQuick : Nat → Ix.Expr → Nat → LBool
  | 0, _, _ => .undef
  | fuel + 1, e, numArgs =>
    match e with
    | .sort u _ =>
      if numArgs == 0 then
        if isLevelNeverZeroQuick u then .false
        else if isLevelZeroQuick u then .true
        else .undef
      else .undef
    | .forallE _ _ b _ _ =>
      if numArgs == 0 then .false
      else checkSortPropQuick fuel b (numArgs - 1)
    | .letE _ _ _ b _ _ => checkSortPropQuick fuel b numArgs
    | .mdata _ x _ => checkSortPropQuick fuel x numArgs
    | .app f a _ =>
      match stripMData f with
      | .const nm _ _ =>
        if nm == Name.simple (str% "outParam") || nm == Name.simple (str% "semiOutParam") then
          checkSortPropQuick fuel a numArgs
        else .undef
      | _ => .undef
    | _ => .undef

/-- Fast `isPropQuick`: determines whether `e : Prop` (i.e., `e` is a proposition type)
    without running full `inferType`. Returns `.undef` only when reduction/inference is genuinely needed. -/
def isPropQuick (env : IxElabEnv) (lctx : LocalContext) (mctx : MetavarContext) :
    Nat → Ix.Expr → LBool
  | 0, _ => .undef
  | fuel + 1, e =>
    match e with
    | .lit _ _ | .sort _ _ | .lam .. => .false
    | .bvar _ _ | .proj .. => .undef
    | .mdata _ x _ => isPropQuick env lctx mctx fuel x
    | .letE _ _ _ b _ _ => isPropQuick env lctx mctx fuel b
    | .forallE _ _ b _ _ => isPropQuick env lctx mctx fuel b
    | .const .. | .fvar .. | .mvar .. =>
      match quickHeadType? env lctx mctx e with
      | some ty => checkSortPropQuick fuel ty 0
      | none    => .undef
    | .app _ _ _ =>
      let (fn, args) := getAppFnArgs e
      match fn with
      | .const .. | .fvar .. | .mvar .. =>
        match quickHeadType? env lctx mctx fn with
        | some ty => checkSortPropQuick fuel ty args.size
        | none    => .undef
      | .lam _ _ b _ _ =>
        if args.isEmpty then .false
        else isPropQuick env lctx mctx fuel b
      | .letE _ _ _ b _ _ => isPropQuick env lctx mctx fuel b
      | _ => .undef

/-- Helper for `isProofQuick`: checks whether the return type of a telescope `t` after `n` arrows
    is a proposition. Returns `Sum.inl LBool` when resolved, or `Sum.inr (bvarIdx, numArgs)`
    when the return head is an enclosing binder variable (resolved as we unwind!). -/
def isArrowPropositionQuick (env : IxElabEnv) (lctx : LocalContext) (mctx : MetavarContext) :
    Nat → Ix.Expr → Nat → Sum LBool (Nat × Nat)
  | 0, _, _ => .inl .undef
  | fuel + 1, t, n =>
    match t with
    | .mdata _ x _ => isArrowPropositionQuick env lctx mctx fuel x n
    | .letE _ d _ b _ _ =>
      match isArrowPropositionQuick env lctx mctx fuel b n with
      | .inr (0, numArgs) => .inl (checkSortPropQuick fuel d numArgs)
      | .inr (i + 1, numArgs) => .inr (i, numArgs)
      | res => res
    | .forallE _ d b _ _ =>
      if n > 0 then
        match isArrowPropositionQuick env lctx mctx fuel b (n - 1) with
        | .inr (0, numArgs) => .inl (checkSortPropQuick fuel d numArgs)
        | .inr (i + 1, numArgs) => .inr (i, numArgs)
        | res => res
      else
        .inl (isPropQuick env lctx mctx fuel t)
    | .bvar i _ =>
      if n == 0 then .inr (i, 0) else .inl .undef
    | _ =>
      if n == 0 then
        let (fn, args) := getAppFnArgs t
        match fn with
        | .bvar i _ => .inr (i, args.size)
        | _ => .inl (isPropQuick env lctx mctx fuel t)
      else .inl .undef

/-- Fast `isProofQuick`: determines whether `e` is a proof (its type is a `Prop`) without
    calling full `inferType`! Matches Lean 4.37's `Meta.isProofQuick`. -/
def isProofQuick (env : IxElabEnv) (lctx : LocalContext) (mctx : MetavarContext) :
    Nat → Ix.Expr → LBool
  | 0, _ => .undef
  | fuel + 1, e =>
    match e with
    | .lit _ _ | .sort _ _ | .forallE .. => .false
    | .bvar _ _ | .proj .. => .undef
    | .mdata _ x _ => isProofQuick env lctx mctx fuel x
    | .lam _ _ b _ _ => isProofQuick env lctx mctx fuel b
    | .letE _ _ _ b _ _ => isProofQuick env lctx mctx fuel b
    | .const .. | .fvar .. | .mvar .. =>
      match quickHeadType? env lctx mctx e with
      | some ty =>
        match isArrowPropositionQuick env lctx mctx fuel ty 0 with
        | .inl r => r
        | .inr _ => .undef
      | none => .undef
    | .app _ _ _ =>
      let (fn, args) := getAppFnArgs e
      match fn with
      | .const .. | .fvar .. | .mvar .. =>
        match quickHeadType? env lctx mctx fn with
        | some ty =>
          match isArrowPropositionQuick env lctx mctx fuel ty args.size with
          | .inl r => r
          | .inr _ => .undef
        | none => .undef
      | .lam _ _ b _ _ =>
        if args.isEmpty then isProofQuick env lctx mctx fuel b
        else isProofQuick env lctx mctx fuel b
      | .letE _ _ _ b _ _ => isProofQuick env lctx mctx fuel b
      | _ => .undef

/-! ## MetaV2 Engine State & Adapter Hooks to `Ix.Frontend.Elab.Meta` -/

/-- Extended MetaCore v2 state bundling `ElabState` (adapter to `Ix.Frontend.Elab.Meta`),
    the hash-consed `TermArena`, epoch-stamped `MetaMemoTables`, `ReducibilityTable`,
    per-MVar metadata, matcher registry, and diagnostic telemetry. -/
structure MetaV2State where
  elabState          : ElabState            := {}
  arena              : TermArena            := TermArena.empty
  memo               : MetaMemoTables       := MetaMemoTables.empty
  red                : ReducibilityTable    := ReducibilityTable.empty
  mvarMeta           : NameMap MVarMeta     := NameMap.empty
  matchers           : NameMap MatcherInfo  := NameMap.empty
  consultedConsts    : NameSet              := NameSet.empty
  quickProofHits     : Nat                  := 0
  quickProofFallbacks : Nat                 := 0
  sunfoldHits        : Nat                  := 0
  respectTransRejects : Nat                 := 0
  synthPendingDepth  : Nat                  := 0
  defEqBudget        : Nat                  := 256
  deriving Repr, Inhabited

namespace MetaV2State

/-- Construct a `MetaV2State` wrapping an existing `ElabState` (clean zero-copy adapter!). -/
def ofElabState (st : ElabState) (red : ReducibilityTable := ReducibilityTable.empty) : MetaV2State :=
  { elabState := st, red }

/-- Extract the updated `ElabState` back to `Ix.Frontend.Elab.Meta`. -/
@[inline] def toElabState (s : MetaV2State) : ElabState := s.elabState

/-- Snapshot of rollback-sensitive metavariable state for backtracking / `checkpointDefEq`. -/
structure Snapshot where
  mctx     : MetavarContext
  nextId   : Nat
  mvarMeta : NameMap MVarMeta
  deriving Repr, Inhabited

def saveSnapshot (s : MetaV2State) : Snapshot :=
  { mctx := s.elabState.mctx, nextId := s.elabState.nextId, mvarMeta := s.mvarMeta }

def restoreSnapshot (s : MetaV2State) (snap : Snapshot) : MetaV2State :=
  { s with
    elabState := { s.elabState with mctx := snap.mctx, nextId := snap.nextId }
    mvarMeta  := snap.mvarMeta
    memo      := s.memo.bumpAssignEpoch }

@[inline] def getMVarMeta (s : MetaV2State) (mvarId : Ix.Name) : MVarMeta :=
  (s.mvarMeta.get? mvarId).getD {}

/-- Allocate a fresh expression metavariable with explicit `MVarKind` and `instanceTyped` flag. -/
def mkFreshExprMVar (ctx : ElabContext) (s : MetaV2State) (type : Ix.Expr)
    (userName : Ix.Name := Name.mkAnon) (kind : MVarKind := .natural)
    (instanceTyped : Bool := false) (depth : Nat := 0) : Ix.Expr × Ix.Name × MetaV2State :=
  let (mvarId, st1) := mkFreshNamePure s.elabState (str% "_mvar")
  let decl : MetavarDecl := { mvarId, userName, lctx := ctx.lctx, type }
  let st2 := { st1 with mctx := st1.mctx.addExprMVarDecl decl }
  let meta_ : MVarMeta := { kind, instanceTyped, depth }
  (Expr.mkMVar mvarId, mvarId, { s with elabState := st2, mvarMeta := s.mvarMeta.insert mvarId meta_ })

/-- Assign an expression metavariable and bump `memo.assignEpoch` in O(1). -/
def assignExprMVar (s : MetaV2State) (mvarId : Ix.Name) (val : Ix.Expr) : MetaV2State :=
  { s with
    elabState := { s.elabState with mctx := s.elabState.mctx.assignExpr mvarId val }
    memo      := s.memo.bumpAssignEpoch }

/-- Assign a universe level metavariable and bump `memo.assignEpoch` in O(1). -/
def assignLevelMVar (s : MetaV2State) (uvarId : Ix.Name) (lvl : Ix.Level) : MetaV2State :=
  { s with
    elabState := { s.elabState with mctx := s.elabState.mctx.assignLevel uvarId lvl }
    memo      := s.memo.bumpAssignEpoch }

/-- Record a consulted constant name (for cross-declaration hidden-target tracking). -/
@[inline] def noteConst (s : MetaV2State) (nm : Ix.Name) : MetaV2State :=
  { s with consultedConsts := s.consultedConsts.insert nm }

end MetaV2State

/-! ## Epoch-Memoized `instantiateMVarsV2` -/

/-- Instantiate assigned expression & universe metavariables using `TermArena` `hasAnyMVar`
    O(1) short-circuiting and assignment-epoch-stamped `MetaMemoTables.instMVars`. -/
def instantiateMVarsV2 (s : MetaV2State) (fuel : Nat) (e : Ix.Expr) : Ix.Expr × MetaV2State :=
  let mctx := s.elabState.mctx
  if mctx.exprAssigns.isEmpty && mctx.lvlAssigns.isEmpty && mctx.delayedAssigns.isEmpty then
    (e, s)
  else
    let (eid, a1) := s.arena.internExpr e
    if !(a1.getNodeInfo eid).hasAnyMVar then
      (e, { s with arena := a1 })
    else
      let (hit?, memo1) := s.memo.lookupInstMVars eid
      match hit? with
      | some resId =>
        (a1.exportExpr 1024 resId, { s with arena := a1, memo := memo1 })
      | none =>
        let res := instantiateMVarsPure mctx fuel e
        let (resId, a2) := a1.internExpr res
        let memo2 := memo1.storeInstMVars eid resId
        (res, { s with arena := a2, memo := memo2 })

/-! ## Smart Unfolding & Transparency-Aware `whnfV2` -/

def findMatcherRule (ctorName : Ix.Name) : List MatcherRule → Option MatcherRule
  | [] => none
  | r :: rest => if Name.beqStruct r.ctorName ctorName then some r else findMatcherRule ctorName rest

/-- Reduce a registered matcher or recursor inside `sunfoldMatch` using `whnfStep`. -/
def tryReduceSunfoldMatcher (whnfStep : MetaV2Config → MetaV2State → Ix.Expr → Ix.Expr × MetaV2State)
    (cfg : MetaV2Config) (s : MetaV2State) (e : Ix.Expr) : Option (Ix.Expr × MetaV2State) :=
  let (fn, args) := getAppFnArgs (stripMData e)
  match fn with
  | .const nm us _ =>
    let matcherCfg := { cfg with atMatcher := true }
    match s.matchers.get? nm with
    | some minfo =>
      -- Layout: [params (numParams), motive (1), discrs (numDiscrs), alts (numAlts), extra...]
      let discrStart := minfo.numParams + 1
      let altsStart := discrStart + minfo.numDiscrs
      if altsStart + minfo.numAlts <= args.size && minfo.numDiscrs >= 1 then
        let (discrW, s1) := whnfStep matcherCfg s (args.getD discrStart e)
        let discrExp := match stripMData discrW with
          | .lit (.natVal 0) _ => Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "zero")) #[]
          | .lit (.natVal (k + 1)) _ =>
            Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "succ")) #[]) (Expr.mkNatLit k)
          | other => other
        let (dFn, dArgs) := getAppFnArgs discrExp
        let reduced? : Option Ix.Expr :=
          match dFn with
          | .const ctorName _ _ =>
            match findMatcherRule ctorName minfo.rules with
            | some rule =>
              if dArgs.size >= rule.numFields && altsStart + rule.altIdx < args.size then
                let fields := arrExtractMeta dArgs (dArgs.size - rule.numFields) dArgs.size
                let altFn := args.getD (altsStart + rule.altIdx) e
                let extra := arrExtractMeta args (altsStart + minfo.numAlts) args.size
                some (Expr.mkAppN (Expr.mkAppN altFn fields) extra)
              else none
            | none =>
              match minfo.catchAllAlt? with
              | some altIdx =>
                if altsStart + altIdx < args.size then
                  let altFn := args.getD (altsStart + altIdx) e
                  let extra := arrExtractMeta args (altsStart + minfo.numAlts) args.size
                  some (Expr.mkAppN (Expr.mkApp altFn discrW) extra)
                else none
              | none => none
          | _ => none
        match reduced? with
        | some r => some (r, s1)
        | none => none
      else none
    | none =>
      -- Also support recursor-based `_sunfold` matchers directly!
      match s.elabState.env.find? nm with
      | some (.recInfo rval) =>
        let majorIdx := rval.numParams + rval.numMotives + rval.numMinors + rval.numIndices
        if majorIdx < args.size then
          let (majorW, s1) := whnfStep matcherCfg s (args.getD majorIdx e)
          let majorExp := match stripMData majorW with
            | .lit (.natVal 0) _ => Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "zero")) #[]
            | .lit (.natVal (k + 1)) _ =>
              Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "succ")) #[]) (Expr.mkNatLit k)
            | other => other
          let (mFn, mArgs) := getAppFnArgs majorExp
          match mFn with
          | .const ctorName _ _ =>
            match findRecRulePure ctorName rval.rules.toList with
            | some rule =>
              if mArgs.size >= rval.numParams + rule.nfields then
                let fields := arrExtractMeta mArgs (mArgs.size - rule.nfields) mArgs.size
                let pmm := arrExtractMeta args 0 (rval.numParams + rval.numMotives + rval.numMinors)
                let extra := arrExtractMeta args (majorIdx + 1) args.size
                let rhsInst := substExprLevelParams rval.cnst.levelParams us rule.rhs
                let applied := Expr.mkAppN rhsInst (arrAppendMeta (arrAppendMeta pmm fields) extra)
                some (applied, s1)
              else none
            | none => none
          | _ => none
        else none
      | _ => none
  | _ => none

/-- Beta-reduce `(fun x => body) a₀ a₁ ...` without expanding inner annotations (for `_sunfold`). -/
def betaReduceHeadOnly : Nat → Ix.Expr → Ix.Expr
  | 0, e => e
  | fuel + 1, e =>
    let (fn, args) := getAppFnArgs e
    if args.isEmpty then e
    else match fn with
      | .lam _ _ body _ _ =>
        let a0 := args.getD 0 fn
        let rest := arrExtractMeta args 1 args.size
        betaReduceHeadOnly fuel (Expr.mkAppN (instantiate1 body a0) rest)
      | _ => e

/-- Decompose `f a₁ ... aₙ` into `(f, #[a₁, ..., aₙ])` WITHOUT stripping `.mdata` on `f`
    (preserves `sunfoldMatchAlt` annotations on matcher alternative heads!). -/
def getAppFnArgsPreserveMDataAux : Ix.Expr → List Ix.Expr → Ix.Expr × Array Ix.Expr
  | .app f a _, acc => getAppFnArgsPreserveMDataAux f (a :: acc)
  | e, acc          => (e, Array.mk acc)

def getAppFnArgsPreserveMData (e : Ix.Expr) : Ix.Expr × Array Ix.Expr :=
  getAppFnArgsPreserveMDataAux e []

/-- Smart unfolding traversal (Lean 4.37 `smartUnfoldingReduce`):
    reduces `@[sunfoldMatch]` nodes and STOPS immediately at `@[sunfoldMatchAlt]`! -/
def smartUnfoldingVisit (whnfStep : MetaV2Config → MetaV2State → Ix.Expr → Ix.Expr × MetaV2State)
    (cfg : MetaV2Config) : Nat → MetaV2State → Ix.Expr → Option (Ix.Expr × MetaV2State)
  | 0, _, _ => none
  | fuel + 1, s, e =>
    match isSunfoldMatchExpr e with
    | some matchExpr =>
      match tryReduceSunfoldMatcher whnfStep cfg s matchExpr with
      | none => none
      | some (reduced, s1) =>
        match isSunfoldMatchAltExpr reduced with
        | some alt =>
          some (betaReduceHeadOnly 32 alt, { s1 with sunfoldHits := s1.sunfoldHits + 1 })
        | none =>
          -- Handle `(sunfoldMatchAlt (fun x => ...)) field₀ ...` WITHOUT stripping `sunfoldMatchAlt`!
          let (rFn, rArgs) := getAppFnArgsPreserveMData reduced
          match isSunfoldMatchAltExpr rFn with
          | some altFn =>
            let final := betaReduceHeadOnly 32 (Expr.mkAppN altFn rArgs)
            some (final, { s1 with sunfoldHits := s1.sunfoldHits + 1 })
          | none =>
            let reducedBeta := betaReduceHeadOnly 32 reduced
            match isSunfoldMatchAltExpr reducedBeta with
            | some alt => some (alt, { s1 with sunfoldHits := s1.sunfoldHits + 1 })
            | none => smartUnfoldingVisit whnfStep cfg fuel s1 reducedBeta
    | none =>
      match isSunfoldMatchAltExpr e with
      | some alt => some (alt, s)
      | none =>
        match e with
        | .letE _ _ v b _ _ =>
          smartUnfoldingVisit whnfStep cfg fuel s (instantiate1 b v)
        | .app f arg _ =>
          match smartUnfoldingVisit whnfStep cfg fuel s f with
          | none => none
          | some (f', s1) =>
            match smartUnfoldingVisit whnfStep cfg fuel s1 arg with
            | none => none
            | some (arg', s2) => some (betaReduceHeadOnly 16 (Expr.mkApp f' arg'), s2)
        | .proj tn idx x _ =>
          match smartUnfoldingVisit whnfStep cfg fuel s x with
          | none => none
          | some (x', s1) => some (Expr.mkProj tn idx x', s1)
        | .mdata d x _ =>
          match smartUnfoldingVisit whnfStep cfg fuel s x with
          | none => none
          | some (x', s1) => some (Expr.mkMData d x', s1)
        | _ => some (e, s)

/-- Perform one δ-unfolding step on `nm us args`, using `smartUnfolding` (`_sunfold`) when enabled.
    Returns `none` if `nm` is not unfoldable under `cfg.transparency` or if `_sunfold` is stuck. -/
def deltaUnfoldStep (whnfStep : MetaV2Config → MetaV2State → Ix.Expr → Ix.Expr × MetaV2State)
    (cfg : MetaV2Config) (s : MetaV2State) (nm : Ix.Name) (us : Array Ix.Level)
    (args : Array Ix.Expr) : Option (Ix.Expr × MetaV2State) :=
  let env := s.elabState.env
  if !s.red.canUnfold env cfg.transparency nm cfg.atMatcher then none
  else
    let s0 := s.noteConst nm
    if cfg.smartUnfolding then
      match findSunfoldDef? env nm with
      | some sunfDef =>
        let body := substExprLevelParams sunfDef.cnst.levelParams us sunfDef.value
        let applied := betaReduceHeadOnly 32 (Expr.mkAppN body args)
        smartUnfoldingVisit whnfStep cfg 32 s0 applied
      | none =>
        match env.find? nm with
        | some (.defnInfo dval) =>
          let body := substExprLevelParams dval.cnst.levelParams us dval.value
          some (Expr.mkAppN body args, s0)
        | _ => none
    else
      match env.find? nm with
      | some (.defnInfo dval) =>
        let body := substExprLevelParams dval.cnst.levelParams us dval.value
        some (Expr.mkAppN body args, s0)
      | _ => none

/-- Weak-Head Normal Form (`whnfCoreV2` — NO δ-unfolding of global definitions):
    performs assigned MVar unfolding, β, ζ, ζ-δ, ι (recursor), projection, and Nat/String primitives. -/
def whnfCoreV2 (ctx : ElabContext) (cfg : MetaV2Config) :
    Nat → MetaV2State → Ix.Expr → Ix.Expr × MetaV2State
  | 0, s, e => (stripMData e, s)
  | fuel + 1, s, e =>
    let e := stripMData e
    match e with
    | .mvar mvarId _ =>
      match s.elabState.mctx.getExprAssignment? mvarId with
      | some val => whnfCoreV2 ctx cfg fuel s val
      | none     => (e, s)
    | .fvar fvarId _ =>
      if !cfg.zetaDelta then (e, s)
      else match ctx.lctx.findFVar? fvarId with
        | some decl =>
          match decl.value? with
          | some val => whnfCoreV2 ctx cfg fuel s val
          | none     => (e, s)
        | none => (e, s)
    | .letE _ _ v b _ _ =>
      if !cfg.zeta then (e, s)
      else whnfCoreV2 ctx cfg fuel s (instantiate1 b v)
    | .proj typeName idx struct _ =>
      let (sWhnf, s1) := whnfCoreV2 ctx cfg fuel s struct
      let sExpanded := match sWhnf with
        | .lit (.strVal str) _ => strLitToCtorExpr str
        | other => other
      let (ctorFn, ctorArgs) := getAppFnArgs sExpanded
      match ctorFn with
      | .const ctorName _ _ =>
        match s1.elabState.env.find? ctorName with
        | some (.ctorInfo cval) =>
          if cval.induct == typeName && cval.numParams + idx < ctorArgs.size then
            whnfCoreV2 ctx cfg fuel s1 (ctorArgs.getD (cval.numParams + idx) e)
          else (Expr.mkProj typeName idx sWhnf, s1)
        | _ => (Expr.mkProj typeName idx sWhnf, s1)
      | _ => (Expr.mkProj typeName idx sWhnf, s1)
    | .app _ _ _ =>
      let (fn, args) := getAppFnArgs e
      let (fnW, s1) := whnfCoreV2 ctx cfg fuel s fn
      let (headFn, headArgs) := getAppFnArgs fnW
      let allArgs := arrAppendMeta headArgs args
      match headFn with
      | .lam _ _ body _ _ =>
        if !cfg.beta || allArgs.isEmpty then (Expr.mkAppN headFn allArgs, s1)
        else
          let firstArg := allArgs.getD 0 headFn
          let restArgs := arrExtractMeta allArgs 1 allArgs.size
          whnfCoreV2 ctx cfg fuel s1 (Expr.mkAppN (instantiate1 body firstArg) restArgs)
      | .const nm us _ =>
        let primHit? : Option (Ix.Expr × MetaV2State) :=
          if allArgs.size == 1 && isUnaryPrimName nm then
            let (a0, sA) := whnfCoreV2 ctx cfg fuel s1 (allArgs.getD 0 headFn)
            (tryReduceUnaryPrim nm a0).map (fun r => (r, sA))
          else if allArgs.size == 2 && isBinaryPrimName nm then
            let (a0, sA) := whnfCoreV2 ctx cfg fuel s1 (allArgs.getD 0 headFn)
            let (a1, sB) := whnfCoreV2 ctx cfg fuel sA (allArgs.getD 1 headFn)
            (tryReduceBinaryPrim nm a0 a1).map (fun r => (r, sB))
          else none
        match primHit? with
        | some res => res
        | none =>
          if !cfg.iota then (Expr.mkAppN headFn allArgs, s1)
          else match s1.elabState.env.find? nm with
            | some (.recInfo rval) =>
              let majorIdx := rval.numParams + rval.numMotives + rval.numMinors + rval.numIndices
              if majorIdx < allArgs.size then
                let (majorW, s2) := whnfCoreV2 ctx cfg fuel s1 (allArgs.getD majorIdx headFn)
                let majorExp := match majorW with
                  | .lit (.natVal 0) _ => Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "zero")) #[]
                  | .lit (.natVal (k + 1)) _ =>
                    Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "succ")) #[]) (Expr.mkNatLit k)
                  | .lit (.strVal str) _ => strLitToCtorExpr str
                  | other => other
                let (mFn, mArgs) := getAppFnArgs majorExp
                match mFn with
                | .const ctorName _ _ =>
                  match findRecRulePure ctorName rval.rules.toList with
                  | some rule =>
                    if mArgs.size >= rval.numParams + rule.nfields then
                      let fields := arrExtractMeta mArgs (mArgs.size - rule.nfields) mArgs.size
                      let pmm := arrExtractMeta allArgs 0 (rval.numParams + rval.numMotives + rval.numMinors)
                      let extra := arrExtractMeta allArgs (majorIdx + 1) allArgs.size
                      let rhsInst := substExprLevelParams rval.cnst.levelParams us rule.rhs
                      let applied := Expr.mkAppN rhsInst (arrAppendMeta (arrAppendMeta pmm fields) extra)
                      whnfCoreV2 ctx cfg fuel s2 applied
                    else (Expr.mkAppN headFn allArgs, s2)
                  | none => (Expr.mkAppN headFn allArgs, s2)
                | _ => (Expr.mkAppN headFn allArgs, s2)
              else (Expr.mkAppN headFn allArgs, s1)
            | _ => (Expr.mkAppN headFn allArgs, s1)
      | _ => (Expr.mkAppN headFn allArgs, s1)
    | _ => (e, s)

/-- Full transparency-aware, `smartUnfolding`-aware, epoch-memoized Weak-Head Normal Form (`whnfV2`). -/
def whnfV2 (ctx : ElabContext) (cfg : MetaV2Config) :
    Nat → MetaV2State → Ix.Expr → Ix.Expr × MetaV2State
  | 0, s, e => (stripMData e, s)
  | fuel + 1, s, e =>
    let (eid, a1) := s.arena.internExpr e
    let info := a1.getNodeInfo eid
    let cKey := cfg.configKey
    let (hit?, memo1) := s.memo.lookupWhnf info.hasAnyMVar eid cKey
    let s0 := { s with arena := a1, memo := memo1 }
    match hit? with
    | some cachedId => (s0.arena.exportExpr 1024 cachedId, s0)
    | none =>
      let (core, s1) := whnfCoreV2 ctx cfg fuel s0 e
      let (res, s2) := match core with
        | .const nm us _ =>
          match deltaUnfoldStep (fun c st x => whnfV2 ctx c fuel st x) cfg s1 nm us #[] with
          | some (unfolded, sU) => whnfV2 ctx cfg fuel sU unfolded
          | none => (core, s1)
        | .app _ _ _ =>
          let (headFn, allArgs) := getAppFnArgs core
          match headFn with
          | .const nm us _ =>
            match deltaUnfoldStep (fun c st x => whnfV2 ctx c fuel st x) cfg s1 nm us allArgs with
            | some (unfolded, sU) => whnfV2 ctx cfg fuel sU unfolded
            | none => (core, s1)
          | _ => (core, s1)
        | .proj typeName idx struct _ =>
          -- Try unfolding the projection target under `cfg` so projections through defs reduce!
          let (sW, sP) := whnfV2 ctx cfg fuel s1 struct
          if sW == struct then (core, sP)
          else whnfV2 ctx cfg fuel sP (Expr.mkProj typeName idx sW)
        | _ => (core, s1)
      let (resId, a2) := s2.arena.internExpr res
      let memo2 := s2.memo.storeWhnf info.hasAnyMVar eid cKey resId
      (res, { s2 with arena := a2, memo := memo2 })

/-! ## Epoch-Memoized `inferTypeV2` & Proof Irrelevance Fast Path -/

/-- Type inference (`inferTypeV2`) backed by `MetaMemoTables.inferClosed` / `inferMVar`
    and transparency-aware `whnfV2`. -/
def inferTypeV2 (ctx : ElabContext) (cfg : MetaV2Config) :
    Nat → MetaV2State → Ix.Expr → Option Ix.Expr × MetaV2State
  | 0, s, _ => (none, s)
  | fuel + 1, s, e =>
    let e := stripMData e
    let (eid, a1) := s.arena.internExpr e
    let info := a1.getNodeInfo eid
    let (hit?, memo1) := s.memo.lookupInferType info.hasAnyMVar eid
    let s0 := { s with arena := a1, memo := memo1 }
    match hit? with
    | some tyId => (some (s0.arena.exportExpr 1024 tyId), s0)
    | none =>
      let (res?, sOut) := match e with
        | .bvar _ _ => (none, s0)
        | .fvar fv _ =>
          match ctx.lctx.findFVar? fv with
          | some d => (some d.type, s0)
          | none   => (none, s0)
        | .mvar mv _ =>
          match s0.elabState.mctx.getExprAssignment? mv with
          | some val => inferTypeV2 ctx cfg fuel s0 val
          | none =>
            match s0.elabState.mctx.findDecl? mv with
            | some d => (some d.type, s0)
            | none   => (none, s0)
        | .sort u _ =>
          let u' := if !hasLevelMVar u || s0.elabState.mctx.lvlAssigns.isEmpty then u
            else instantiateLevelMVarsPure s0.elabState.mctx 32 u
          (some (Expr.mkSort (Level.mkSucc (normalizeLevel u'))), s0)
        | .lit (.natVal _) _ => (some (Expr.mkConst (Name.simple (str% "Nat")) #[]), s0)
        | .lit (.strVal _) _ => (some (Expr.mkConst (Name.simple (str% "String")) #[]), s0)
        | .const nm us _ =>
          let sC := s0.noteConst nm
          match inferConstTypePure ctx sC.elabState nm us with
          | .ok ty st1 => (some ty, { sC with elabState := st1 })
          | .error _   => (none, sC)
        | .app f a _ =>
          match inferAppFastTyPure e with
          | some ty => (some ty, s0)
          | none =>
            match inferTypeV2 ctx cfg fuel s0 f with
            | (none, s1) => (none, s1)
            | (some fTy, s1) =>
              let (fTyW, s2) := whnfV2 ctx cfg.withInferTypeConfig fuel s1 fTy
              match stripMData fTyW with
              | .forallE _ _ body _ _ => (some (instantiate1 body a), s2)
              | _ => (none, s2)
        | .lam nm dom body bi _ =>
          let (fvarId, fvarExpr, ctx', elab1) := pushLocalDeclPure ctx s0.elabState nm dom bi default
          let s1 := { s0 with elabState := elab1, memo := s0.memo.bumpLCtxEpoch }
          match inferTypeV2 ctx' cfg fuel s1 (instantiate1 body fvarExpr) with
          | (none, s2) => (none, { s2 with memo := s2.memo.bumpLCtxEpoch })
          | (some bodyTy, s2) =>
            (some (Expr.mkForallE nm dom (abstractFVar fvarId bodyTy) bi),
             { s2 with memo := s2.memo.bumpLCtxEpoch })
        | .forallE nm dom body bi _ =>
          match inferTypeV2 ctx cfg fuel s0 dom with
          | (none, s1) => (none, s1)
          | (some domTy, s1) =>
            let (domW, s2) := whnfV2 ctx cfg.withInferTypeConfig fuel s1 domTy
            let (u1, elab2) := match stripMData domW with
              | .sort u _ => (normalizeLevel u, s2.elabState)
              | _ => mkFreshLevelMVarPure s2.elabState
            let s3 := { s2 with elabState := elab2 }
            let (bodyRes?, s4) :=
              if !hasLooseBVars body then inferTypeV2 ctx cfg fuel s3 body
              else
                let (_, fv, ctx', elab3) := pushLocalDeclPure ctx s3.elabState nm dom bi default
                let s3' := { s3 with elabState := elab3, memo := s3.memo.bumpLCtxEpoch }
                let (r, sB) := inferTypeV2 ctx' cfg fuel s3' (instantiate1 body fv)
                (r, { sB with memo := sB.memo.bumpLCtxEpoch })
            match bodyRes? with
            | none => (none, s4)
            | some bodyTy =>
              let (bodyW, s5) := whnfV2 ctx cfg.withInferTypeConfig fuel s4 bodyTy
              let (u2, elab5) := match stripMData bodyW with
                | .sort u _ => (normalizeLevel u, s5.elabState)
                | _ => mkFreshLevelMVarPure s5.elabState
              (some (Expr.mkSort (normalizeLevel (Level.mkIMax u1 u2))),
               { s5 with elabState := elab5 })
        | .letE nm ty val body _ _ =>
          let (_, fv, ctx', elab1) := pushLocalDeclPure ctx s0.elabState nm ty .default default (some val) (some .value) false
          let s1 := { s0 with elabState := elab1, memo := s0.memo.bumpLCtxEpoch }
          let (r, s2) := inferTypeV2 ctx' cfg fuel s1 (instantiate1 body fv)
          (r, { s2 with memo := s2.memo.bumpLCtxEpoch })
        | .proj structName idx struct _ =>
          match inferTypeV2 ctx cfg fuel s0 struct with
          | (none, s1) => (none, s1)
          | (some sTy, s1) =>
            match inferProjFieldTypePure ctx s1.elabState fuel structName idx struct sTy with
            | .ok ty elab2 => (some ty, { s1 with elabState := elab2 })
            | .error _     => (none, s1)
        | .mdata _ x _ => inferTypeV2 ctx cfg fuel s0 x
      match res? with
      | none => (none, sOut)
      | some ty =>
        let (tyId, a2) := sOut.arena.internExpr ty
        let memo2 := sOut.memo.storeInferType info.hasAnyMVar eid tyId
        (some ty, { sOut with arena := a2, memo := memo2 })

/-- Fast `isPropFast`: uses `isPropQuick` first; falls back to `inferTypeV2` only on `.undef`. -/
def isPropFast (ctx : ElabContext) (cfg : MetaV2Config) (fuel : Nat) (s : MetaV2State)
    (e : Ix.Expr) : Bool × MetaV2State :=
  match isPropQuick s.elabState.env ctx.lctx s.elabState.mctx 32 e with
  | .true  => (true,  { s with quickProofHits := s.quickProofHits + 1 })
  | .false => (false, { s with quickProofHits := s.quickProofHits + 1 })
  | .undef =>
    let s1 := { s with quickProofFallbacks := s.quickProofFallbacks + 1 }
    match inferTypeV2 ctx cfg fuel s1 e with
    | (none, s2) => (false, s2)
    | (some ty, s2) =>
      let (tyW, s3) := whnfV2 ctx cfg.withInferTypeConfig fuel s2 ty
      match stripMData tyW with
      | .sort u _ => (isLevelZeroQuick (normalizeLevel u), s3)
      | _ => (false, s3)

/-- Fast `isProofFast`: uses `isProofQuick` first; falls back to `inferTypeV2` only on `.undef`. -/
def isProofFast (ctx : ElabContext) (cfg : MetaV2Config) (fuel : Nat) (s : MetaV2State)
    (e : Ix.Expr) : Bool × MetaV2State :=
  match isProofQuick s.elabState.env ctx.lctx s.elabState.mctx 32 e with
  | .true  => (true,  { s with quickProofHits := s.quickProofHits + 1 })
  | .false => (false, { s with quickProofHits := s.quickProofHits + 1 })
  | .undef =>
    let s1 := { s with quickProofFallbacks := s.quickProofFallbacks + 1 }
    match inferTypeV2 ctx cfg fuel s1 e with
    | (none, s2) => (false, s2)
    | (some ty, s2) => isPropFast ctx cfg fuel s2 ty

/-! ## `respectTransparency` & `isDefEqV2` -/

/-- Extract leading binder infos of a function type (up to `n` arguments) for transparency-aware
    application argument comparison (`respectTransparency`). -/
def extractArgBinderInfos (ctx : ElabContext) (cfg : MetaV2Config) (s : MetaV2State)
    (fn : Ix.Expr) (n : Nat) : List Lean.BinderInfo × MetaV2State :=
  match inferTypeV2 ctx cfg.withInferTypeConfig 32 s fn with
  | (none, s1) => ([], s1)
  | (some fnTy, s1) =>
    let rec go : Nat → MetaV2State → Ix.Expr → List Lean.BinderInfo → List Lean.BinderInfo × MetaV2State
      | 0, st, _, revAcc => (revAcc.reverse, st)
      | rem + 1, st, ty, revAcc =>
        let (tyW, st1) := whnfV2 ctx cfg.withInferTypeConfig 16 st ty
        match stripMData tyW with
        | .forallE _ _ b bi _ => go rem st1 b (bi :: revAcc)
        | _ => (revAcc.reverse, st1)
    go n s1 fnTy []

/-- Check whether `v` satisfies Lean 4.37 `checkTypesAndAssign` for metavariable `mvarId`,
    enforcing `respectTransparency`, `respectTransparency.types`, and `instanceTyped` rules! -/
def checkTypesAndAssignV2
    (defEqRec : ElabContext → MetaV2Config → MetaV2State → Ix.Expr → Ix.Expr → Bool × MetaV2State)
    (ctx : ElabContext) (cfg : MetaV2Config) (s : MetaV2State)
    (mvarId : Ix.Name) (rhs : Ix.Expr) : Bool × MetaV2State :=
  let mMeta := s.getMVarMeta mvarId
  if mMeta.kind == .syntheticOpaque && !cfg.assignSyntheticOpaque then
    (false, { s with respectTransRejects := s.respectTransRejects + 1 })
  else
    let (rhsInst, s1) := instantiateMVarsV2 s 32 rhs
    let (rhsId, a1) := s1.arena.internExpr rhsInst
    let s2 := { s1 with arena := a1 }
    if s2.arena.occursCheckMVar mvarId 1024 rhsId then
      (false, s2)
    else
      match s2.elabState.mctx.findDecl? mvarId with
      | none => (true, s2.assignExprMVar mvarId rhsInst)
      | some decl =>
        let (mtInst, s3) := instantiateMVarsV2 s2 32 decl.type
        match inferTypeV2 ctx cfg.withInferTypeConfig 32 s3 rhsInst with
        | (none, s4) =>
          -- If rhs has an un-inferable type (e.g. partial local test term), accept only in legacy mode
          if cfg.respectTransparencyAtTypes then
            (false, { s4 with respectTransRejects := s4.respectTransRejects + 1 })
          else (true, s4.assignExprMVar mvarId rhsInst)
        | (some vt, s4) =>
          let (vtInst, s5) := instantiateMVarsV2 s4 32 vt
          let snap := s5.saveSnapshot
          if cfg.respectInstanceSearchTypes && mMeta.instanceTyped then
            -- Lean 4.37 `checkTypesForInstanceTypedMVarAssignment`:
            -- Instance-typed metavariables MUST match types at `.instances` transparency!
            let (okInst, s6) := defEqRec ctx (cfg.withTransparency .instances) s5 mtInst vtInst
            if okInst then
              (true, s6.assignExprMVar mvarId rhsInst)
            else
              -- Roll back any tentative assignments from the failed type check
              let sRoll := s6.restoreSnapshot snap
              (false, { sRoll with respectTransRejects := sRoll.respectTransRejects + 1 })
          else
            -- Lean 4.37 `respectTransparency.types`:
            -- When enabled, compare `mt` and `vt` at `.implicit` transparency (NEVER unfolding
            -- semireducible `def`s!); when disabled, compare at `.default` transparency.
            let checkCfg :=
              if cfg.respectTransparencyAtTypes then
                cfg.withTransparency .implicit
              else
                cfg.withInferTypeConfig
            let (okTy, s6) := defEqRec ctx checkCfg s5 mtInst vtInst
            if okTy then
              (true, s6.assignExprMVar mvarId rhsInst)
            else
              let sRoll := s6.restoreSnapshot snap
              (false, { sRoll with respectTransRejects := sRoll.respectTransRejects + 1 })

/-- Miller pattern assignment with full `respectTransparency` & `respectTransparency.types` checking. -/
def assignMVarPatternV2
    (defEqRec : ElabContext → MetaV2Config → MetaV2State → Ix.Expr → Ix.Expr → Bool × MetaV2State)
    (ctx : ElabContext) (cfg : MetaV2Config) (s : MetaV2State)
    (mvarId : Ix.Name) (args : Array Ix.Expr) (rhs : Ix.Expr) : Bool × MetaV2State :=
  if args.isEmpty then
    checkTypesAndAssignV2 defEqRec ctx cfg s mvarId rhs
  else
    let rec nameMem (t : Ix.Name) : List Ix.Name → Bool
      | [] => false
      | x :: xs => if Name.beqStruct x t then true else nameMem t xs
    let rec collectDistinctFVars : List Ix.Expr → List Ix.Name → Option (List Ix.Name)
      | [], revAcc => some revAcc.reverse
      | arg :: rest, revAcc =>
        match stripMData arg with
        | .fvar fvId _ =>
          if nameMem fvId revAcc then none else collectDistinctFVars rest (fvId :: revAcc)
        | _ => none
    match collectDistinctFVars args.toList [] with
    | none => (false, s)
    | some fvarIds =>
      let lamVal := mkLambdaFVarsList ctx.lctx fvarIds rhs
      checkTypesAndAssignV2 defEqRec ctx cfg s mvarId lamVal

/-- Compare argument spines pairwise, respecting `respectTransparency` for implicit/instance binders. -/
def compareArgsV2
    (defEqRec : ElabContext → MetaV2Config → MetaV2State → Ix.Expr → Ix.Expr → Bool × MetaV2State)
    (ctx : ElabContext) (cfg : MetaV2Config) (s : MetaV2State) :
    List Ix.Expr → List Ix.Expr → List Lean.BinderInfo → Bool × MetaV2State
  | [], [], _ => (true, s)
  | a :: as, b :: bs, bis =>
    let (bi, restBis) := match bis with
      | bi :: r => (bi, r)
      | []      => (Lean.BinderInfo.default, [])
    let argCfg :=
      if cfg.respectTransparency then
        match bi with
        | .instImplicit => cfg.withAtLeast .instances
        | .implicit | .strictImplicit => cfg.withAtLeast .implicit
        | .default => cfg
      else
        match bi with
        | .instImplicit | .implicit | .strictImplicit => cfg.withAtLeast .default
        | .default => cfg
    let (ok, s1) := defEqRec ctx argCfg s a b
    if ok then compareArgsV2 defEqRec ctx cfg s1 as bs restBis else (false, s1)
  | _, _, _ => (false, s)

/-- Helper: compare two lists of universe levels inside `MetaV2State`, bumping `assignEpoch` on change. -/
def allLevelDefEqV2 (s : MetaV2State) (fuel : Nat) (us vs : List Ix.Level) : Bool × MetaV2State :=
  let (ok, elab1) := allLevelDefEqPure s.elabState fuel us vs
  if ok then (true, { s with elabState := elab1, memo := s.memo.bumpAssignEpoch })
  else (false, s)

/-- Extract the head constant name of an expression, if any. -/
def headConstName? (e : Ix.Expr) : Option Ix.Name :=
  match getAppFn (stripMData e) with
  | .const nm _ _ => some nm
  | _ => none

/-- Linear-budget core worker for `isDefEqV2`: strictly decrements `s.defEqBudget` across
    ALL recursive calls (including across `restoreSnapshot` rollbacks!) so `isDefEqV2` can NEVER
    explode exponentially or grow `TermArena` unboundedly on deep Mathlib algebraic diamonds!
    Non-mutual structural recursion on `fuel : Nat` (zero `WellFounded.fix`, zero `partial`). -/
def isDefEqV2Core (ctx : ElabContext) (cfg : MetaV2Config) :
    Nat → MetaV2State → Ix.Expr → Ix.Expr → Bool × MetaV2State
  | 0, s, t, u => (stripMData t == stripMData u, s)
  | fuel + 1, s0, t0, u0 =>
    if s0.defEqBudget == 0 then (stripMData t0 == stripMData u0, s0)
    else
    let s := { s0 with defEqBudget := s0.defEqBudget - 1 }
    let innerFuel := min fuel 24
    let recEq (c : ElabContext) (cf : MetaV2Config) (st : MetaV2State) (a b : Ix.Expr) :=
      isDefEqV2Core c cf fuel st a b
    let (t1, s1) := instantiateMVarsV2 s 32 (stripMData t0)
    let (u1, s2) := instantiateMVarsV2 s1 32 (stripMData u0)
    if t1 == u1 then (true, s2)
    else
      let (tId, a1) := s2.arena.internExpr t1
      let (uId, a2) := a1.internExpr u1
      let s3 := { s2 with arena := a2 }
      if tId == uId then (true, s3)
      else
        let cKey := cfg.configKey
        let (cacheHit?, memo1) := s3.memo.lookupDefEq tId uId cKey
        let s4 := { s3 with memo := memo1 }
        match cacheHit? with
        | some eq => (eq, s4)
        | none =>
          -- Step 1: Fast proof irrelevance using `isProofQuick` (avoids full `inferType`!).
          let (proofIrrel?, s5) :=
            if !cfg.proofIrrelevance then (none, s4)
            else
              let (isPt, sP1) := isProofFast ctx cfg innerFuel s4 t1
              if !isPt then (none, sP1)
              else
                let (isPu, sP2) := isProofFast ctx cfg innerFuel sP1 u1
                if !isPu then (none, sP2)
                else
                  match inferTypeV2 ctx cfg.withInferTypeConfig innerFuel sP2 t1 with
                  | (some tyT, sT) =>
                    match inferTypeV2 ctx cfg.withInferTypeConfig innerFuel sT u1 with
                    | (some tyU, sU) =>
                      let (eqTy, sEq) := recEq ctx cfg sU tyT tyU
                      (some eqTy, sEq)
                    | (none, sU) => (none, sU)
                  | (none, sT) => (none, sT)
          let (result, sFinal) := match proofIrrel? with
            | some b => (b, s5)
            | none =>
              -- Step 2: Head metavariable assignment (with `respectTransparency` checks!).
              let (tFn, tArgs) := getAppFnArgs t1
              let (uFn, uArgs) := getAppFnArgs u1
              match tFn, uFn with
              | .mvar m1 _, .mvar m2 _ =>
                if Name.beqStruct m1 m2 then
                  let (sameOk, sM) := compareArgsV2 recEq ctx cfg s5 tArgs.toList uArgs.toList []
                  if sameOk then (true, sM)
                  else
                    let (ok1, sM1) := assignMVarPatternV2 recEq ctx cfg sM m1 tArgs u1
                    if ok1 then (true, sM1)
                    else assignMVarPatternV2 recEq ctx cfg sM1 m2 uArgs t1
                else
                  let (ok1, sM1) := assignMVarPatternV2 recEq ctx cfg s5 m1 tArgs u1
                  if ok1 then (true, sM1)
                  else assignMVarPatternV2 recEq ctx cfg sM1 m2 uArgs t1
              | .mvar m1 _, _ =>
                let (ok1, sM1) := assignMVarPatternV2 recEq ctx cfg s5 m1 tArgs u1
                if ok1 then (true, sM1)
                else
                  let (uW, sW) := whnfV2 ctx cfg innerFuel sM1 u1
                  if uW == u1 then (false, sW)
                  else assignMVarPatternV2 recEq ctx cfg sW m1 tArgs uW
              | _, .mvar m2 _ =>
                let (ok2, sM2) := assignMVarPatternV2 recEq ctx cfg s5 m2 uArgs t1
                if ok2 then (true, sM2)
                else
                  let (tW, sW) := whnfV2 ctx cfg innerFuel sM2 t1
                  if tW == t1 then (false, sW)
                  else assignMVarPatternV2 recEq ctx cfg sW m2 uArgs tW
              | _, _ =>
                -- Step 3: Core WHNF (no δ-unfolding yet!)
                let (tCore, sC1) := whnfCoreV2 ctx cfg innerFuel s5 t1
                let (uCore, sC2) := whnfCoreV2 ctx cfg innerFuel sC1 u1
                if tCore == uCore then (true, sC2)
                else
                  -- Check Nat literal equality after core WHNF
                  let natEq? : Option Bool :=
                    match evalNatLit? 16 tCore, evalNatLit? 16 uCore with
                    | some n1, some n2 => some (Nat.beq n1 n2)
                    | _, _ => none
                  match natEq? with
                  | some b => (b, sC2)
                  | none =>
                    -- Step 4: Structural binder / sort / literal / eta comparison
                    match tCore, uCore with
                    | .sort lv1 _, .sort lv2 _ =>
                      let (ok, elab1) := isLevelDefEqPure sC2.elabState 32 lv1 lv2
                      if ok then (true, { sC2 with elabState := elab1, memo := sC2.memo.bumpAssignEpoch })
                      else (false, sC2)
                    | .bvar i _, .bvar j _ => (Nat.beq i j, sC2)
                    | .lit l1 _, .lit l2 _ => (beqLiteralPure l1 l2, sC2)
                    | .lam nm1 d1 b1 bi1 _, .lam _ d2 b2 _ _ =>
                      let (domOk, sD) := recEq ctx cfg sC2 d1 d2
                      if !domOk then (false, sD)
                      else
                        let (_, fv, ctx', elab1) := pushLocalDeclPure ctx sD.elabState nm1 d1 bi1 default
                        let sB0 := { sD with elabState := elab1, memo := sD.memo.bumpLCtxEpoch }
                        let (bOk, sB1) := recEq ctx' cfg sB0 (instantiate1 b1 fv) (instantiate1 b2 fv)
                        (bOk, { sB1 with memo := sB1.memo.bumpLCtxEpoch })
                    | .lam nm1 d1 b1 bi1 _, _ =>
                      -- Function eta on left
                      let (_, fv, ctx', elab1) := pushLocalDeclPure ctx sC2.elabState nm1 d1 bi1 default
                      let sB0 := { sC2 with elabState := elab1, memo := sC2.memo.bumpLCtxEpoch }
                      let (bOk, sB1) := recEq ctx' cfg sB0 (instantiate1 b1 fv) (Expr.mkApp uCore fv)
                      (bOk, { sB1 with memo := sB1.memo.bumpLCtxEpoch })
                    | _, .lam nm2 d2 b2 bi2 _ =>
                      -- Function eta on right
                      let (_, fv, ctx', elab1) := pushLocalDeclPure ctx sC2.elabState nm2 d2 bi2 default
                      let sB0 := { sC2 with elabState := elab1, memo := sC2.memo.bumpLCtxEpoch }
                      let (bOk, sB1) := recEq ctx' cfg sB0 (Expr.mkApp tCore fv) (instantiate1 b2 fv)
                      (bOk, { sB1 with memo := sB1.memo.bumpLCtxEpoch })
                    | .forallE nm1 d1 b1 bi1 _, .forallE _ d2 b2 _ _ =>
                      let (domOk, sD) := recEq ctx cfg sC2 d1 d2
                      if !domOk then (false, sD)
                      else
                        let (_, fv, ctx', elab1) := pushLocalDeclPure ctx sD.elabState nm1 d1 bi1 default
                        let sB0 := { sD with elabState := elab1, memo := sD.memo.bumpLCtxEpoch }
                        let (bOk, sB1) := recEq ctx' cfg sB0 (instantiate1 b1 fv) (instantiate1 b2 fv)
                        (bOk, { sB1 with memo := sB1.memo.bumpLCtxEpoch })
                    | _, _ =>
                      -- Step 5: Same-head fast structural comparison before lazy δ-unfolding!
                      let (tcFn, tcArgs) := getAppFnArgs tCore
                      let (ucFn, ucArgs) := getAppFnArgs uCore
                      let (sameHeadOk, sH) :=
                        match tcFn, ucFn with
                        | .const c1 us1 _, .const c2 us2 _ =>
                          if Name.beqStruct c1 c2 && tcArgs.size == ucArgs.size then
                            let snap := sC2.saveSnapshot
                            let (lOk, sL) := allLevelDefEqV2 sC2 32 us1.toList us2.toList
                            if !lOk then (false, sL.restoreSnapshot snap)
                            else
                              let (bis, sBI) := extractArgBinderInfos ctx cfg sL tcFn tcArgs.size
                              let (aOk, sA) := compareArgsV2 recEq ctx cfg sBI tcArgs.toList ucArgs.toList bis
                              if aOk then (true, sA) else (false, sA.restoreSnapshot snap)
                          else (false, sC2)
                        | .fvar f1 _, .fvar f2 _ =>
                          if Name.beqStruct f1 f2 && tcArgs.size == ucArgs.size then
                            let (bis, sBI) := extractArgBinderInfos ctx cfg sC2 tcFn tcArgs.size
                            compareArgsV2 recEq ctx cfg sBI tcArgs.toList ucArgs.toList bis
                          else (false, sC2)
                        | .proj sn1 i1 e1 _, .proj sn2 i2 e2 _ =>
                          if Name.beqStruct sn1 sn2 && Nat.beq i1 i2 && tcArgs.size == ucArgs.size then
                            let (eOk, sE) := recEq ctx cfg sC2 e1 e2
                            if eOk then compareArgsV2 recEq ctx cfg sE tcArgs.toList ucArgs.toList []
                            else (false, sE)
                          else (false, sC2)
                        | _, _ => (false, sC2)
                      if sameHeadOk then (true, sH)
                      else
                        -- Step 6: Lazy delta reduction using Lean 4.37 height/heuristic ordering!
                        let cL? := headConstName? tCore
                        let cR? := headConstName? uCore
                        match chooseLazyDeltaStep sH.red sH.elabState.env cfg.transparency cL? cR? cfg.atMatcher with
                        | .none => (false, sH)
                        | .unfoldLeft =>
                          match tcFn with
                          | .const nm us _ =>
                            match deltaUnfoldStep (fun c st x => whnfV2 ctx c innerFuel st x) cfg sH nm us tcArgs with
                            | some (t', sU) => recEq ctx cfg sU t' uCore
                            | none => (false, sH)
                          | _ => (false, sH)
                        | .unfoldRight =>
                          match ucFn with
                          | .const nm us _ =>
                            match deltaUnfoldStep (fun c st x => whnfV2 ctx c innerFuel st x) cfg sH nm us ucArgs with
                            | some (u', sU) => recEq ctx cfg sU tCore u'
                            | none => (false, sH)
                          | _ => (false, sH)
                        | .unfoldBoth =>
                          let (t', sU1, didL) := match tcFn with
                            | .const nm us _ =>
                              match deltaUnfoldStep (fun c st x => whnfV2 ctx c innerFuel st x) cfg sH nm us tcArgs with
                              | some (x, st) => (x, st, true)
                              | none => (tCore, sH, false)
                            | _ => (tCore, sH, false)
                          let (u', sU2, didR) := match ucFn with
                            | .const nm us _ =>
                              match deltaUnfoldStep (fun c st x => whnfV2 ctx c innerFuel st x) cfg sU1 nm us ucArgs with
                              | some (x, st) => (x, st, true)
                              | none => (uCore, sU1, false)
                            | _ => (uCore, sU1, false)
                          if didL || didR then recEq ctx cfg sU2 t' u'
                          else (false, sU2)
          -- Store result in transient defeq memo
          let memoFinal := sFinal.memo.storeDefEq tId uId cKey result
          (result, { sFinal with memo := memoFinal })

/-- Full Lean 4.37 transparency-aware, proof-irrelevance-fast, lazy-delta-ordered `isDefEqV2`!
    Backed by linear-budget `isDefEqV2Core` (`defEqBudget := 256`). -/
def isDefEqV2 (ctx : ElabContext) (cfg : MetaV2Config)
    (fuel : Nat) (s : MetaV2State) (t u : Ix.Expr) : Bool × MetaV2State :=
  let (ok, sOut) := isDefEqV2Core ctx cfg fuel { s with defEqBudget := 256 } t u
  (ok, { sOut with defEqBudget := s.defEqBudget })

/-! ## Clean Adapter Hooks to `Ix.Frontend.Elab.Meta` -/

/-- Drop-in transparency-aware `whnf` adapter over `(ElabContext, ElabState)`. -/
def whnfWithTransparency (ctx : ElabContext) (st : ElabState) (red : ReducibilityTable)
    (mode : TransparencyMode) (fuel : Nat) (e : Ix.Expr) : Ix.Expr :=
  let s0 := MetaV2State.ofElabState st red
  let cfg : MetaV2Config := { transparency := mode }
  (whnfV2 ctx cfg fuel s0 e).1

/-- Drop-in transparency-aware `isDefEq` adapter over `(ElabContext, ElabState)`. -/
def isDefEqWithConfig (ctx : ElabContext) (st : ElabState) (red : ReducibilityTable)
    (cfg : MetaV2Config) (fuel : Nat) (t u : Ix.Expr) : Bool × ElabState :=
  let s0 := MetaV2State.ofElabState st red
  let (eq, s1) := isDefEqV2 ctx cfg fuel s0 t u
  (eq, s1.toElabState)

end Ix.Frontend.Elab.Meta
