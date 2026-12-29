/-
  Ix.Frontend.Elab.MetaIrBridge: Pure, Total, Deterministic `MetaHost` Bridge Connecting
  `Ix.Frontend.MetaIr.Engine` (`MetaIr.runWithHost`) to Live `IxElabEnv` / `ElabState` /
  `MetaCore` v2 (`Transparency`, `DiscrTree`, `TabledSynth`) / `Elab.V2` (`Postpone`, `SimpV2`).

  Provides:
  - Handle-interned host state (`IxElabMetaHost`) mapping `Val.exprHandle`, `Val.levelHandle`,
    `Val.envHandle`, `Val.nameHandle`, and `Val.extStateHandle` cleanly to live `Ix.Expr`,
    `Ix.Level`, `IxElabEnv`, `Ix.Name`, and virtual extension states.
  - Complete `MetaHost IxElabMetaHost` instance servicing:
    * `whnf` / `kernelWhnf` → `Meta.whnfV2`
    * `inferType` → `Meta.inferTypeV2`
    * `isExprDefEq` / `kernelIsDefEq` → `Meta.isDefEqV2`
    * `isLevelDefEq` → `isLevelDefEqPure`
    * `synthInstance` → `Meta.synthInstanceV2?` (with `DiscrTree` + `ClassRegistry` + `CrossDeclCache`)
    * `synthPending` / `synthesizeSyntheticMVars` → `V2.synthesizeSyntheticMVarsUsingDefault`
    * `instantiateExprMVars` / `instantiateLevelMVars` → `Meta.instantiateMVarsV2` / `instantiateLevelMVarsPure`
    * `elabAddDecl` / `elabAddDeclWithoutChecking` / `kernelAddDecl` / `kernelAddDeclWithoutChecking`
      → live `IxElabEnv.addConst` + index refresh (`PostponeState.refreshIndices`)!
    * `simpMainCore` → `V2.simpV2` (cycle-free, `DiscrTree`-indexed, proof-producing!)
    * `exprEqual`, `exprEqv`, `exprHasLooseBVar`, `exprInstantiate1`, `exprInstantiate`,
      `exprInstantiateRev`, `exprLiftLooseBVars`, `exprAbstract`, `exprDbgToString`,
      `exprLt`, `levelEq`, `envExtGetState`, `envExtSetState`.
  - Pure `runMetaIrOnElabState` helper executing a Lean 4.37 `.ir` entry point against a live
    `ElabState` and returning the updated `(Val, IrState, IxElabMetaHost)`.

  Zero `IO`, zero `sorry`, zero `partial`, zero `unsafe`, zero `WellFounded.fix`.
-/
module

public import Ix.Frontend.MetaIr.Engine
public import Ix.Frontend.Elab.V2.DotNotation
public import Ix.Frontend.Elab.V2.SimpV2

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.MetaIrBridge

open Ix.Frontend
open Ix.Frontend.Elab
open Ix.Frontend.Elab.Meta
open Ix.Frontend.Elab.V2
open Ix.Frontend.MetaIr

/-! ## Name Conversion (`IrName` ↔ `Ix.Name`) -/

/-- Convert a `MetaIr.IrName` into an `Ix.Name` (structural on `IrName`). -/
def irNameToIxName : IrName → Ix.Name
  | .anonymous => Name.mkAnon
  | .str p s   => Name.mkStr (irNameToIxName p) s
  | .num p n   => Name.mkNat (irNameToIxName p) n

/-- Convert an `Ix.Name` into a `MetaIr.IrName` (structural on `Ix.Name`). -/
def ixNameToIrName : Ix.Name → IrName
  | .anonymous _ => .anonymous
  | .str p s _   => .str (ixNameToIrName p) s
  | .num p n _   => .num (ixNameToIrName p) n

/-! ## Live `IxElabMetaHost` State -/

/-- Handle-indexed bridge state connecting `MetaIr` execution to live `IxElabEnv`,
    `ElabState`, `PostponeState` (`MetaV2State` + `InstanceDiscrTree` + `ClassRegistry`
    + `CrossDeclCache`), and `SimpTheorems`. -/
structure IxElabMetaHost where
  ctx           : ElabContext      := {}
  ps            : PostponeState    := {}
  simpDb        : SimpTheorems     := SimpTheorems.empty
  exprHandles   : Array Ix.Expr    := #[]
  levelHandles  : Array Ix.Level   := #[]
  envHandles    : Array IxElabEnv  := #[]
  extStates     : Array Val        := #[]
  addedDecls    : Array Ix.Name    := #[]
  callbacksRun  : Nat              := 0
  deriving Inhabited

/-- Compact deterministic expression formatter for `MetaIr` diagnostics and `exprDbgToString`. -/
def ppExprShort : Nat → Ix.Expr → String
  | 0, _ => "..."
  | fuel + 1, e =>
    match e with
    | .bvar i _ => s!"#{i}"
    | .fvar n _ => Name.toStringTotal n
    | .mvar n _ => s!"?{Name.toStringTotal n}"
    | .sort _ _ => "Sort"
    | .const n _ _ => Name.toStringTotal n
    | .app f a _ => s!"({ppExprShort fuel f} {ppExprShort fuel a})"
    | .lam n _ b _ _ => s!"(fun {Name.toStringTotal n} => {ppExprShort fuel b})"
    | .forallE n _ b _ _ => s!"(forall {Name.toStringTotal n}, {ppExprShort fuel b})"
    | .letE n _ _ b _ _ => s!"(let {Name.toStringTotal n} := ...; {ppExprShort fuel b})"
    | .lit (.natVal n) _ => toString n
    | .lit (.strVal s) _ => s!"\"{s}\""
    | .mdata _ x _ => ppExprShort fuel x
    | .proj n i s _ => s!"({ppExprShort fuel s}).{Name.toStringTotal n}.{i}"

namespace IxElabMetaHost

/-- Initialize an `IxElabMetaHost` from a live `(ctx, st)` pair, pre-registering handle `0`
    for `st.env` and building `InstanceDiscrTree` + `ClassRegistry` once. -/
def ofElabState (ctx : ElabContext) (st : ElabState)
    (red : ReducibilityTable := ReducibilityTable.empty)
    (cfg : MetaV2Config := {})
    (simpDb : SimpTheorems := SimpTheorems.empty) : IxElabMetaHost :=
  let ps := PostponeState.ofElabState st red cfg
  { ctx
    ps
    simpDb
    envHandles := #[st.env] }

/-- Extract the live `ElabState` (including all MVar assignments and added declarations). -/
@[inline] def elabState (h : IxElabMetaHost) : ElabState :=
  h.ps.metaState.elabState

/-- Extract the live `IxElabEnv`. -/
@[inline] def env (h : IxElabMetaHost) : IxElabEnv :=
  h.ps.metaState.elabState.env

/-- Intern an `Ix.Expr` into `h.exprHandles`, returning `(Val.exprHandle id, host')`. -/
def internExpr (h : IxElabMetaHost) (e : Ix.Expr) : Val × IxElabMetaHost :=
  let id := h.exprHandles.size
  (.exprHandle id, { h with exprHandles := h.exprHandles.push e })

/-- Intern an `Ix.Level` into `h.levelHandles`, returning `(Val.levelHandle id, host')`. -/
def internLevel (h : IxElabMetaHost) (u : Ix.Level) : Val × IxElabMetaHost :=
  let id := h.levelHandles.size
  (.levelHandle id, { h with levelHandles := h.levelHandles.push u })

/-- Intern an `IxElabEnv` into `h.envHandles`, returning `(Val.envHandle id, host')`. -/
def internEnv (h : IxElabMetaHost) (e : IxElabEnv) : Val × IxElabMetaHost :=
  let id := h.envHandles.size
  (.envHandle id, { h with envHandles := h.envHandles.push e })

/-- Look up an `Ix.Expr` from a `Val.exprHandle`. -/
def getExpr? (h : IxElabMetaHost) : Val → Option Ix.Expr
  | .exprHandle id => h.exprHandles[id]?
  | _ => none

/-- Look up an `Ix.Level` from a `Val.levelHandle`. -/
def getLevel? (h : IxElabMetaHost) : Val → Option Ix.Level
  | .levelHandle id => h.levelHandles[id]?
  | _ => none

/-- Extract an `Ix.Name` from `Val.nameHandle` or `Val.str`. -/
def getName? : Val → Option Ix.Name
  | .nameHandle nm => some (irNameToIxName nm)
  | .str s =>
    if s.isEmpty then some Name.mkAnon
    else some ((s.splitOn ".").foldl (fun acc part => Name.mkStr acc part) Name.mkAnon)
  | _ => none

/-- Update `MetaV2State` inside `h.ps`. -/
@[inline] def withMetaState (h : IxElabMetaHost) (ms : MetaV2State) : IxElabMetaHost :=
  { h with ps := { h.ps with metaState := ms } }

/-- Update `IxElabEnv` inside `h.ps`, refreshing `ClassRegistry` & `InstanceDiscrTree` and
    storing a fresh `envHandle`. -/
def addConstToHost (h : IxElabMetaHost) (ci : Ix.ConstantInfo) : Val × IxElabMetaHost :=
  let nm := (Expr.ConstantInfo.getCnstPure ci).name
  let env1 := h.env.addConst ci
  let elab1 := { h.elabState with env := env1 }
  let ms1 := { h.ps.metaState with
    elabState := elab1
    memo := h.ps.metaState.memo.bumpAssignEpoch }
  let ps1 := ({ h.ps with metaState := ms1 }).refreshIndices
  let h1 := { h with ps := ps1, addedDecls := h.addedDecls.push nm }
  h1.internEnv env1

/-- Decode an `Ix.ConstantInfo` from a `MetaIr.Val` declaration argument:
    - tag 0 (axiom): `#[name, levelParamsArr, typeExpr]`
    - tag 1 (defn):  `#[name, levelParamsArr, typeExpr, valExpr]`
    - tag 2 (thm):   `#[name, levelParamsArr, typeExpr, proofExpr]`
    - tag 3 (opaque): `#[name, levelParamsArr, typeExpr, valExpr]` -/
def decodeDeclFromVal (h : IxElabMetaHost) (v : Val) : Except IrError Ix.ConstantInfo := do
  let decodeLvls (lvVal : Val) : Array Ix.Name :=
    match lvVal with
    | .array xs => xs.filterMap getName?
    | _ => #[]
  match v with
  | .ctor 0 objs _ =>
    let some nm := objs[0]?.bind getName? | .error (.typeMismatch "Decl.axiom name" v.toDebugString)
    let lvls := match objs[1]? with | some lv => decodeLvls lv | none => #[]
    let some ty := objs[2]?.bind h.getExpr? | .error (.typeMismatch "Decl.axiom type" v.toDebugString)
    .ok (.axiomInfo { cnst := { name := nm, levelParams := lvls, type := ty }, isUnsafe := false })
  | .ctor 1 objs _ =>
    let some nm := objs[0]?.bind getName? | .error (.typeMismatch "Decl.defn name" v.toDebugString)
    let lvls := match objs[1]? with | some lv => decodeLvls lv | none => #[]
    let some ty := objs[2]?.bind h.getExpr? | .error (.typeMismatch "Decl.defn type" v.toDebugString)
    let some val := objs[3]?.bind h.getExpr? | .error (.typeMismatch "Decl.defn value" v.toDebugString)
    .ok (.defnInfo {
      cnst := { name := nm, levelParams := lvls, type := ty }
      value := val, hints := .regular 1, safety := .safe, all := #[nm]
    })
  | .ctor 2 objs _ =>
    let some nm := objs[0]?.bind getName? | .error (.typeMismatch "Decl.thm name" v.toDebugString)
    let lvls := match objs[1]? with | some lv => decodeLvls lv | none => #[]
    let some ty := objs[2]?.bind h.getExpr? | .error (.typeMismatch "Decl.thm type" v.toDebugString)
    let some val := objs[3]?.bind h.getExpr? | .error (.typeMismatch "Decl.thm proof" v.toDebugString)
    .ok (.thmInfo {
      cnst := { name := nm, levelParams := lvls, type := ty }
      value := val, all := #[nm]
    })
  | .ctor 3 objs _ =>
    let some nm := objs[0]?.bind getName? | .error (.typeMismatch "Decl.opaque name" v.toDebugString)
    let lvls := match objs[1]? with | some lv => decodeLvls lv | none => #[]
    let some ty := objs[2]?.bind h.getExpr? | .error (.typeMismatch "Decl.opaque type" v.toDebugString)
    let some val := objs[3]?.bind h.getExpr? | .error (.typeMismatch "Decl.opaque value" v.toDebugString)
    .ok (.opaqueInfo {
      cnst := { name := nm, levelParams := lvls, type := ty }
      value := val, isUnsafe := false, all := #[nm]
    })
  | other =>
    .error (.typeMismatch "Decl ctor (0=axiom, 1=defn, 2=thm, 3=opaque)" other.toDebugString)

/-- Require argument `idx` as `Ix.Expr` from `args`. -/
def reqExprArg (h : IxElabMetaHost) (args : Array Val) (idx : Nat) (label : String) :
    Except IrError Ix.Expr :=
  match args[idx]? with
  | some v =>
    match h.getExpr? v with
    | some e => .ok e
    | none => .error (.typeMismatch label v.toDebugString)
  | none => .error (.arityMismatch label (idx + 1) args.size)

/-- Require argument `idx` as `Ix.Level` from `args`. -/
def reqLevelArg (h : IxElabMetaHost) (args : Array Val) (idx : Nat) (label : String) :
    Except IrError Ix.Level :=
  match args[idx]? with
  | some v =>
    match h.getLevel? v with
    | some u => .ok u
    | none => .error (.typeMismatch label v.toDebugString)
  | none => .error (.arityMismatch label (idx + 1) args.size)

/-- Extract an `Array Ix.Expr` from a `Val.array` of `exprHandle`s. -/
def decodeExprArray (h : IxElabMetaHost) : Val → Except IrError (Array Ix.Expr)
  | .array xs =>
    let rec go : List Val → List Ix.Expr → Except IrError (Array Ix.Expr)
      | [], revAcc => .ok (Array.mk revAcc.reverse)
      | v :: rest, revAcc =>
        match h.getExpr? v with
        | some e => go rest (e :: revAcc)
        | none => .error (.typeMismatch "Expr handle in Array" v.toDebugString)
    go xs.toList []
  | other => .error (.typeMismatch "Array Expr" other.toDebugString)

/-- Service a single `MetaCallbackOp` from `MetaIr.Engine` against the live `IxElabMetaHost`. -/
def handleCallbackCore (h0 : IxElabMetaHost) (op : MetaCallbackOp)
    (args : Array Val) (st : IrState) : Except IrError (Val × IrState × IxElabMetaHost) :=
  let h := { h0 with callbacksRun := h0.callbacksRun + 1 }
  match op with
  -- 1. Pure Expr & Level primitives
  | .exprEqual | .exprEqv | .exprEqualBudgeted | .exprEqvBudgeted => do
    let e1 ← reqExprArg h args 0 "exprEqual arg0"
    let e2 ← reqExprArg h args 1 "exprEqual arg1"
    .ok (Val.ofBool (Expr.beqStruct e1 e2), st, h)
  | .exprHasLooseBVar => do
    let e ← reqExprArg h args 0 "exprHasLooseBVar arg0"
    let idx := (args[1]?.bind Val.asNat?).getD 0
    .ok (Val.ofBool (hasLooseBVarsAt e idx), st, h)
  | .exprInstantiate1 => do
    let b ← reqExprArg h args 0 "exprInstantiate1 body"
    let a ← reqExprArg h args 1 "exprInstantiate1 arg"
    let (v, h1) := h.internExpr (instantiate1 b a)
    .ok (v, st, h1)
  | .exprInstantiate => do
    let b ← reqExprArg h args 0 "exprInstantiate body"
    let some arrVal := args[1]? | .error (.arityMismatch "exprInstantiate" 2 args.size)
    let substs ← decodeExprArray h arrVal
    let (v, h1) := h.internExpr (instantiateRev b (Array.mk substs.toList.reverse))
    .ok (v, st, h1)
  | .exprInstantiateRev => do
    let b ← reqExprArg h args 0 "exprInstantiateRev body"
    let some arrVal := args[1]? | .error (.arityMismatch "exprInstantiateRev" 2 args.size)
    let substs ← decodeExprArray h arrVal
    let (v, h1) := h.internExpr (instantiateRev b substs)
    .ok (v, st, h1)
  | .exprLiftLooseBVars => do
    let e ← reqExprArg h args 0 "exprLiftLooseBVars expr"
    let cutoff := (args[1]?.bind Val.asNat?).getD 0
    let delta := (args[2]?.bind Val.asNat?).getD 0
    let (v, h1) := h.internExpr (liftLooseBVars e delta cutoff)
    .ok (v, st, h1)
  | .exprAbstract => do
    let e ← reqExprArg h args 0 "exprAbstract expr"
    let some fvVal := args[1]? | .error (.arityMismatch "exprAbstract" 2 args.size)
    let fvs ← decodeExprArray h fvVal
    let res := fvs.foldl (fun acc fvExpr =>
      match stripMData fvExpr with
      | .fvar fvId _ => abstractFVar fvId acc
      | _ => acc) e
    let (v, h1) := h.internExpr res
    .ok (v, st, h1)
  | .exprDbgToString => do
    let e ← reqExprArg h args 0 "exprDbgToString expr"
    .ok (.str (ppExprShort 32 e), st, h)
  | .exprLt | .exprQuickLt => do
    let e1 ← reqExprArg h args 0 "exprLt arg0"
    let e2 ← reqExprArg h args 1 "exprLt arg1"
    .ok (Val.ofBool (exprCmp 64 e1 e2 == .lt), st, h)
  | .levelEq => do
    let u1 ← reqLevelArg h args 0 "levelEq arg0"
    let u2 ← reqLevelArg h args 1 "levelEq arg1"
    .ok (Val.ofBool (normalizeLevel u1 == normalizeLevel u2), st, h)

  -- 2. Live `MetaCore` v2 Engine Queries (`whnf`, `inferType`, `isDefEq`, `synthInstance?`)
  | .whnf | .kernelWhnf => do
    let e ← reqExprArg h args 0 "whnf expr"
    let cfg := if op == .kernelWhnf then { h.ps.cfg with transparency := .all } else h.ps.cfg
    let (res, ms1) := whnfV2 h.ctx cfg 128 h.ps.metaState e
    let h1 := h.withMetaState ms1
    let (v, h2) := h1.internExpr res
    .ok (v, st, h2)
  | .inferType => do
    let e ← reqExprArg h args 0 "inferType expr"
    let (ty?, ms1) := inferTypeV2 h.ctx h.ps.cfg.withInferTypeConfig 128 h.ps.metaState e
    let h1 := h.withMetaState ms1
    match ty? with
    | some ty =>
      let (v, h2) := h1.internExpr ty
      .ok (Val.optSome v, st, h2)
    | none =>
      .ok (Val.optNone, st, h1)
  | .isExprDefEq | .kernelIsDefEq => do
    let e1 ← reqExprArg h args 0 "isExprDefEq arg0"
    let e2 ← reqExprArg h args 1 "isExprDefEq arg1"
    let cfg := if op == .kernelIsDefEq then { h.ps.cfg with transparency := .all } else h.ps.cfg
    let (ok, ms1) := isDefEqV2 h.ctx cfg 128 h.ps.metaState e1 e2
    .ok (Val.ofBool ok, st, h.withMetaState ms1)
  | .isLevelDefEq => do
    let u1 ← reqLevelArg h args 0 "isLevelDefEq arg0"
    let u2 ← reqLevelArg h args 1 "isLevelDefEq arg1"
    let (ok, elab1) := isLevelDefEqPure h.elabState 32 u1 u2
    let ms1 := { h.ps.metaState with elabState := elab1, memo := h.ps.metaState.memo.bumpAssignEpoch }
    .ok (Val.ofBool ok, st, h.withMetaState ms1)
  | .synthInstance => do
    let goal ← reqExprArg h args 0 "synthInstance goal"
    let (res?, ms1, xc1, _stats) :=
      synthInstanceV2? h.ctx h.ps.cfg h.ps.idt h.ps.reg h.ps.filter h.ps.xcache h.ps.metaState goal
    let h1 := { h with ps := { h.ps with metaState := ms1, xcache := xc1 } }
    match res? with
    | some inst =>
      let (v, h2) := h1.internExpr inst
      .ok (Val.optSome v, st, h2)
    | none =>
      .ok (Val.optNone, st, h1)
  | .synthPending | .synthesizeSyntheticMVars =>
    let qRes := synthesizeSyntheticMVarsUsingDefault h.ctx h.ps (mkV2SyntheticHandlers {}) 32
    .ok (Val.ofBool qRes.allSolved, st, { h with ps := qRes.state })
  | .instantiateExprMVars => do
    let e ← reqExprArg h args 0 "instantiateExprMVars expr"
    let (res, ms1) := instantiateMVarsV2 h.ps.metaState 64 e
    let h1 := h.withMetaState ms1
    let (v, h2) := h1.internExpr res
    .ok (v, st, h2)
  | .instantiateLevelMVars => do
    let u ← reqLevelArg h args 0 "instantiateLevelMVars level"
    let res := normalizeLevel (instantiateLevelMVarsPure h.elabState.mctx 32 u)
    let (v, h1) := h.internLevel res
    .ok (v, st, h1)

  -- 3. Environment Mutation (`addDecl`) & Proof-Producing `SimpV2`
  | .elabAddDecl | .elabAddDeclWithoutChecking | .kernelAddDecl | .kernelAddDeclWithoutChecking => do
    let some declVal := args[0]? | .error (.arityMismatch "addDecl" 1 args.size)
    let ci ← h.decodeDeclFromVal declVal
    let cnst := Expr.ConstantInfo.getCnstPure ci
    -- Enforce Pollack Defense 5 fail-closed on MetaIr-added declarations!
    let checkSafe : Bool :=
      match ci with
      | .defnInfo d => d.safety == .safe
      | .axiomInfo a => !a.isUnsafe
      | .opaqueInfo o => !o.isUnsafe
      | _ => true
    if !checkSafe then
      .error (.impureExternNotAllowed s!"unsafe/partial MetaIr addDecl '{Name.toStringTotal cnst.name}'")
    else if op == .elabAddDecl || op == .kernelAddDecl then
      -- Type-check value against declared type when checked `addDecl` is requested!
      match ci with
      | .defnInfo d =>
        let (vTy?, ms1) := inferTypeV2 h.ctx h.ps.cfg.withInferTypeConfig 128 h.ps.metaState d.value
        let h1 := h.withMetaState ms1
        match vTy? with
        | none => .error (.typeMismatch "well-typed defn value" (Name.toStringTotal d.cnst.name))
        | some vTy =>
          let (ok, ms2) := isDefEqV2 h1.ctx h1.ps.cfg 128 h1.ps.metaState vTy d.cnst.type
          if !ok then
            .error (.typeMismatch (ppExprShort 16 d.cnst.type) (ppExprShort 16 vTy))
          else
            let (envV, h2) := (h1.withMetaState ms2).addConstToHost ci
            .ok (envV, st, h2)
      | .thmInfo t =>
        let (vTy?, ms1) := inferTypeV2 h.ctx h.ps.cfg.withInferTypeConfig 128 h.ps.metaState t.value
        let h1 := h.withMetaState ms1
        match vTy? with
        | none => .error (.typeMismatch "well-typed thm proof" (Name.toStringTotal t.cnst.name))
        | some vTy =>
          let (ok, ms2) := isDefEqV2 h1.ctx h1.ps.cfg 128 h1.ps.metaState vTy t.cnst.type
          if !ok then
            .error (.typeMismatch (ppExprShort 16 t.cnst.type) (ppExprShort 16 vTy))
          else
            let (envV, h2) := (h1.withMetaState ms2).addConstToHost ci
            .ok (envV, st, h2)
      | _ =>
        let (envV, h1) := h.addConstToHost ci
        .ok (envV, st, h1)
    else
      let (envV, h1) := h.addConstToHost ci
      .ok (envV, st, h1)

  | .simpMainCore => do
    let target ← reqExprArg h args 0 "simpMainCore target"
    let simpCfg : SimpConfig := { maxSteps := 512, maxDischargeDepth := 2, useCanonicalOrder := true }
    let (sRes, sSt) := simpV2 h.ctx simpCfg h.simpDb h.ps.metaState target 64
    let h1 := h.withMetaState sSt.metaState
    let (eVal, h2) := h1.internExpr sRes.expr
    let (pfVal, h3) := match sRes.proof? with
      | some p =>
        let (pv, hx) := h2.internExpr p
        (Val.optSome pv, hx)
      | none => (Val.optNone, h2)
    .ok (Val.pair eVal pfVal, st, h3)

  | .envExtGetState =>
    let extId := (args[0]?.bind Val.asNat?).getD 0
    let v := h.extStates.getD extId Val.unit
    .ok (v, st, h)

  | .envExtSetState =>
    let extId := (args[0]?.bind Val.asNat?).getD 0
    let newVal := args.getD 1 Val.unit
    let padded :=
      if extId < h.extStates.size then h.extStates
      else h.extStates ++ Array.replicate (extId + 1 - h.extStates.size) Val.unit
    let updated :=
      if hLt : extId < padded.size then padded.set extId newVal hLt else padded
    .ok (Val.unit, st, { h with extStates := updated })

  | other =>
    .error (.hostCallbackUnavailable (reprStr other))

/-- `MetaHost` typeclass instance bridging `Ix.Frontend.MetaIr.Engine` directly to live
    `IxElabEnv` / `ElabState` / `MetaCore` v2 / `Elab.V2`! -/
instance : MetaHost IxElabMetaHost where
  handleCallback := IxElabMetaHost.handleCallbackCore

end IxElabMetaHost

/-- Execute a Lean 4.37 `.ir` entry point `entry` against a live `IxElabMetaHost` (connected to
    `IxElabEnv`, `MetaCore` v2, `PostponeState`, and `SimpV2`) via `MetaIr.runWithHost`. -/
def runMetaIrWithElabHost (prog : IrProg) (entry : IrName) (args : Array Val)
    (irState : IrState) (host : IxElabMetaHost) :
    Except IrError (Val × IrState × IxElabMetaHost) :=
  MetaIr.runWithHost prog entry args irState host

end Ix.Frontend.Elab.MetaIrBridge

end
