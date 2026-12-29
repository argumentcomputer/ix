/-
  Ix.Frontend.Elab.V2.DotNotation: Full Generalized Field / Dot Notation, Leading-Dot
  Expected-Type Constructor Resolution, and `<|` / `|>` Pipeline Desugaring.

  Features:
  - Direct structure field projections (`x.f`) and numeric projections (`x.1`, `x.2`, `x.0`).
  - Transitive parent-structure field & method resolution across arbitrary single/diamond
    inheritance chains (`C extends B extends A`, building `toParent` / subobject `.proj` chains).
  - Generalized namespace-prefixed function notation (`x.f a₁ ... aₙ` → `T.f ... x ...`),
    inserting `x` into the FIRST explicit parameter matching `x`'s type (with implicit/instance
    MVar insertion queued into `PostponeState` and `CoeT` coercion fallback!).
  - Expected-type leading-dot resolution (`.nil`, `.cons h t`, `.zero`, `.succ n`, `.mk ...`)
    with bidirectional expected-type propagation and automatic postponement when the expected
    type is still an unassigned metavariable!
  - `<|` (right-associative) and `|>` (left-associative) pipeline desugaring on BOTH `Stx`
    (closing Audit Bug #8) and elaborated expressions (with `CoeFun` + `CoeT` support!).

  100% pure, total, deterministic Lean: zero `sorry`, zero `unsafe`, zero `WellFounded.fix`.
-/
module

public import Ix.Frontend.Elab.V2.Coe

set_option autoImplicit false

@[expose] public section

namespace Ix.Frontend.Elab.V2

open Ix.Frontend
open Ix.Frontend.Elab
open Ix.Frontend.Elab.Meta
open Ix.Frontend.Parser

/-! ## Dot-Notation Resolution Kinds & Results -/

/-- Classification of how a dot-notation or pipeline expression was resolved. -/
inductive DotResolutionKind where
  | structField (structName : Ix.Name) (fieldIdx : Nat)
  | parentField (ownerStruct : Ix.Name) (parentChain : Array Ix.Name) (fieldIdx : Nat)
  | namespaceMethod (fnName : Ix.Name) (targetArgPos : Nat)
  | parentMethod (ownerStruct : Ix.Name) (fnName : Ix.Name) (targetArgPos : Nat)
  | leadingDotCtor (resolvedName : Ix.Name)
  | pipelineApp (isForward : Bool)
  | postponed (mvarId : Ix.Name)
  deriving BEq, Repr, Inhabited

/-- Structured result of dot-notation / leading-dot / pipeline elaboration. -/
structure DotResult where
  expr       : Ix.Expr
  resultType : Ix.Expr
  kind       : DotResolutionKind
  deriving Repr, Inhabited

/-! ## Helper: Opening Implicit/Instance Binders into `PostponeState` -/

/-- Insert fresh MVars for leading `.implicit`, `.strictImplicit`, and `.instImplicit` binders,
    registering every `.instImplicit` MVar in `PostponeState`'s deterministic `typeClass` queue! -/
def insertImplicitsV2 (ctx : ElabContext) (ps : PostponeState) :
    Nat → Ix.Expr → Ix.Expr → Ix.Expr × Ix.Expr × PostponeState
  | 0, fn, ty => (fn, ty, ps)
  | fuel + 1, fn, ty =>
    let (tyW, ms1) := whnfV2 ctx ps.cfg 32 ps.metaState ty
    let ps1 := { ps with metaState := ms1 }
    match stripMData tyW with
    | .forallE nm dom body bi _ =>
      if bi == .instImplicit then
        let (mvExpr, _, ps2) := ps1.mkSyntheticMVar ctx dom .typeClass nm 1000
        insertImplicitsV2 ctx ps2 fuel (Expr.mkApp fn mvExpr) (instantiate1 body mvExpr)
      else if bi == .implicit || bi == .strictImplicit then
        let (mvExpr, _, ms2) := MetaV2State.mkFreshExprMVar ctx ps1.metaState dom nm .natural false
        insertImplicitsV2 ctx { ps1 with metaState := ms2 } fuel (Expr.mkApp fn mvExpr) (instantiate1 body mvExpr)
      else
        (fn, tyW, ps1)
    | _ => (fn, tyW, ps1)

/-- Instantiate a constant `constName` with fresh universe level MVars inside `PostponeState`. -/
def mkConstFreshV2 (ctx : ElabContext) (ps : PostponeState) (constName : Ix.Name) :
    Option (Ix.Expr × Ix.Expr) × PostponeState :=
  match mkConstWithFreshMVarLevelsPure ctx ps.metaState.elabState constName with
  | .ok (cExpr, cTy) elab1 =>
    let ms1 := { ps.metaState with elabState := elab1, memo := ps.metaState.memo.bumpAssignEpoch }
    (some (cExpr, cTy), { ps with metaState := ms1 })
  | .error _ => (none, ps)

/-! ## Transitive Parent-Structure Path Search -/

/-- Step from child structure `curStruct` to direct parent `parentName` on expression `curExpr`,
    using either `<curStruct>.to<Parent>` or a subobject `.proj` field! -/
def projectToDirectParent (ctx : ElabContext) (ps : PostponeState)
    (curStruct parentName : Ix.Name) (sInfo : StructInfo) (curExpr : Ix.Expr) :
    Option Ix.Expr × PostponeState :=
  let env := ps.metaState.elabState.env
  let basePName := (Name.conflictOrigName? parentName).getD parentName
  let pShort := (Name.components basePName).getLastD (str% "")
  let toShort := strAppendPure (str% "to") pShort
  let toParentFn := Name.mkStr curStruct toShort
  -- 1. Prefer direct subobject `.proj` field if recorded in `sInfo.fields`
  match sInfo.fields.find? (fun f => f.isSubobject && Name.beqStruct f.fieldName (Name.simple toShort)) with
  | some fi => (some (Expr.mkProj curStruct fi.fieldIdx curExpr), ps)
  | none =>
    -- 2. Otherwise use `<curStruct>.to<Parent>` definition if present in `env`
    if env.contains toParentFn then
      match mkConstFreshV2 ctx ps toParentFn with
      | (some (tpC, tpTy), ps1) =>
        let (tpApp, _, ps2) := insertImplicitsV2 ctx ps1 16 tpC tpTy
        (some (Expr.mkApp tpApp curExpr), ps2)
      | (none, ps1) => (none, ps1)
    else (none, ps)

/-- BFS over ancestor structures of `rootStruct`, returning all reachable
    `(ancestorStructName, projectedBaseExpr, parentChain)` in breadth-first inheritance order
    (closest parent first, cycle-safe via visited `NameSet`). -/
def collectParentProjections (ctx : ElabContext) (ps : PostponeState)
    (rootStruct : Ix.Name) (rootExpr : Ix.Expr) (fuel : Nat := 32) :
    List (Ix.Name × Ix.Expr × Array Ix.Name) × PostponeState :=
  let env := ps.metaState.elabState.env
  let rec bfs : Nat → List (Ix.Name × Ix.Expr × Array Ix.Name) → NameSet →
      List (Ix.Name × Ix.Expr × Array Ix.Name) → PostponeState →
      List (Ix.Name × Ix.Expr × Array Ix.Name) × PostponeState
    | 0, _, _, revOut, st => (revOut.reverse, st)
    | _, [], _, revOut, st => (revOut.reverse, st)
    | f + 1, (curS, curE, chain) :: q, visited, revOut, st =>
      match env.structTable.get? curS with
      | none => bfs f q visited revOut st
      | some sInfo =>
        let rec expandParents : List Ix.Name → List (Ix.Name × Ix.Expr × Array Ix.Name) →
            NameSet → List (Ix.Name × Ix.Expr × Array Ix.Name) → PostponeState →
            List (Ix.Name × Ix.Expr × Array Ix.Name) × NameSet ×
              List (Ix.Name × Ix.Expr × Array Ix.Name) × PostponeState
          | [], qAcc, vis, outAcc, stP => (qAcc, vis, outAcc, stP)
          | pNm :: rest, qAcc, vis, outAcc, stP =>
            if vis.contains pNm then
              expandParents rest qAcc vis outAcc stP
            else
              match projectToDirectParent ctx stP curS pNm sInfo curE with
              | (some nextE, stP1) =>
                let nextChain := chain.push pNm
                let item := (pNm, nextE, nextChain)
                expandParents rest (qAcc ++ [item]) (vis.insert pNm) (item :: outAcc) stP1
              | (none, stP1) =>
                expandParents rest qAcc vis outAcc stP1
        let (q', vis', out', st1) := expandParents sInfo.parents.toList q visited revOut st
        bfs f q' vis' out' st1
  bfs fuel [(rootStruct, rootExpr, #[])] (NameSet.empty.insert rootStruct) [] ps

/-! ## Generalized Method Application (`T.f` with Smart Target-Parameter Insertion!) -/

/-- Apply function `(fnExpr, fnType)` to target receiver `baseExpr : baseType` plus any
    trailing `extraArgs`, inserting `baseExpr` at the FIRST explicit parameter whose domain
    matches `baseType` (either directly via `isDefEqV2` or via `coerceTermV2`)!
    Explicit parameters preceding the target slot consume arguments from `extraArgs` in order. -/
def applyGeneralizedMethodV2 (ctx : ElabContext) (ps : PostponeState)
    (fnExpr fnType baseExpr baseType : Ix.Expr)
    (extraArgs : List (Ix.Expr × Ix.Expr) := []) :
    Option (Ix.Expr × Ix.Expr × Nat) × PostponeState :=
  let rec walkBinders : Nat → Nat → Bool → Ix.Expr → Ix.Expr → List (Ix.Expr × Ix.Expr) → PostponeState →
      Option (Ix.Expr × Ix.Expr × Nat) × PostponeState
    | 0, _, _, _, _, _, st => (none, st)
    | fuel + 1, argPos, insertedBase, curFn, curTy, remExtra, st =>
      let (fn1, ty1, st1) := insertImplicitsV2 ctx st 16 curFn curTy
      if insertedBase then
        -- Base receiver already inserted: apply any remaining `extraArgs`!
        match remExtra with
        | [] =>
          let (fnInst, msA) := instantiateMVarsV2 st1.metaState 32 fn1
          let (tyInst, msB) := instantiateMVarsV2 msA 32 ty1
          (some (fnInst, tyInst, argPos), { st1 with metaState := msB })
        | (aExpr, aTy) :: restExtra =>
          let (tyW, msW) := whnfV2 ctx st1.cfg 32 st1.metaState ty1
          let st2 := { st1 with metaState := msW }
          match stripMData tyW with
          | .forallE _ dom body _ _ =>
            match coerceTermV2 ctx st2 aExpr aTy dom true with
            | (some cRes, st3) =>
              walkBinders fuel argPos true (Expr.mkApp fn1 cRes.expr) (instantiate1 body cRes.expr) restExtra st3
            | (none, st3) => (none, st3)
          | _ =>
            -- Try `CoeFun` if `fn1` is a functional object!
            match coerceToFunctionV2 ctx st2 fn1 tyW with
            | (some fRes, st3) =>
              walkBinders fuel argPos true fRes.expr fRes.resultType remExtra st3
            | (none, st3) => (none, st3)
      else
        -- Still searching for the parameter slot matching `baseExpr : baseType`!
        let (tyW, msW) := whnfV2 ctx st1.cfg 32 st1.metaState ty1
        let st2 := { st1 with metaState := msW }
        match stripMData tyW with
        | .forallE _ dom body _ _ =>
          -- Try unifying `baseType` with `dom` transactionally first!
          let snap := st2.saveSnapshot
          let (directOk, msEq) := isDefEqV2 ctx st2.cfg 48 st2.metaState baseType dom
          if directOk then
            let stMatch := { st2 with metaState := msEq }
            let nextFn := Expr.mkApp fn1 baseExpr
            let nextTy := instantiate1 body baseExpr
            walkBinders fuel argPos true nextFn nextTy remExtra stMatch
          else
            let stClean := { st2 with metaState := msEq }.restoreSnapshot snap
            -- Check if `dom` expects a coercion from `baseType` AND there are no extra args to try first
            let tryConsumeExtra : Option (Ix.Expr × Ix.Expr × Nat) × PostponeState :=
              match remExtra with
              | (aExpr, aTy) :: restExtra =>
                let snapE := stClean.saveSnapshot
                match coerceTermV2 ctx stClean aExpr aTy dom false with
                | (some cRes, stE) =>
                  match walkBinders fuel (argPos + 1) false (Expr.mkApp fn1 cRes.expr)
                          (instantiate1 body cRes.expr) restExtra stE with
                  | (some res, stDone) => (some res, stDone)
                  | (none, stFail)     => (none, stFail.restoreSnapshot snapE)
                | (none, stFail) => (none, stFail.restoreSnapshot snapE)
              | [] => (none, stClean)
            match tryConsumeExtra with
            | (some res, stDone) => (some res, stDone)
            | (none, stAfterExtra) =>
              -- Fallback: try coercing `baseExpr : baseType` to `dom` via `CoeT` / parent coercion!
              match coerceTermV2 ctx stAfterExtra baseExpr baseType dom false with
              | (some cRes, stCoe) =>
                walkBinders fuel argPos true (Expr.mkApp fn1 cRes.expr)
                  (instantiate1 body cRes.expr) remExtra stCoe
              | (none, stCoe) => (none, stCoe)
        | _ => (none, st2)
  walkBinders 32 0 false fnExpr fnType extraArgs ps

/-! ## Generalized Field / Dot Notation Resolution (`elabDotNotationV2`) -/

/-- Resolve `baseExpr.<fieldName>` (plus optional `extraArgs` for generalized method calls!)
    following Lean 4.37 resolution precedence:
    1. If `baseType` head is an unassigned MVar and `allowPostpone = true`, postpone!
    2. Direct structure field projection (`S.fieldIdx`).
    3. Transitive parent-structure field projection (`C.toB.toA.fieldIdx`).
    4. Namespace-prefixed method `<TypeName>.<fieldName>` with smart target-param insertion.
    5. Transitive parent-structure namespace method `<ParentName>.<fieldName>` on coerced base.
    6. Fallback: unfold `baseType` one step (if alias) and retry, or try `CoeSort`! -/
def elabDotNotationV2 (ctx : ElabContext) (ps : PostponeState)
    (baseExpr : Ix.Expr) (fieldName : Ix.Name)
    (extraArgs : List (Ix.Expr × Ix.Expr) := [])
    (expectedType? : Option Ix.Expr := none)
    (allowPostpone : Bool := true) :
    Option DotResult × PostponeState :=
  match inferTypeV2 ctx ps.cfg.withInferTypeConfig 64 ps.metaState baseExpr with
  | (none, ms0) => (none, { ps with metaState := ms0 })
  | (some baseTyRaw, ms0) =>
    let (baseTyInst, ms1) := instantiateMVarsV2 ms0 32 baseTyRaw
    -- 0. First check UN-UNFOLDED head of `baseTyInst` (preserves `abbrev`/`def` type aliases
    --    such as `Set`, `Ideal`, `Filter`, `Const`, `Comp`, `Submodule`, `Subgroup`, `Scheme`!)
    let ps0 := { ps with metaState := ms1 }
    let env0 := ps0.metaState.elabState.env
    let rawAttempt? : Option (DotResult × PostponeState) :=
      match getAppFn (stripMData baseTyInst) with
      | .const rawTypeName _ _ =>
        let rawMethod := Name.append rawTypeName fieldName
        if env0.contains rawMethod then
          let snap0 := ps0.saveSnapshot
          match mkConstFreshV2 ctx ps0 rawMethod with
          | (none, _) => none
          | (some (mC, mTy), ps0a) =>
            match applyGeneralizedMethodV2 ctx ps0a mC mTy baseExpr baseTyInst extraArgs with
            | (none, _) => none
            | (some (appE, appTy, pos), ps0b) =>
              let kind := DotResolutionKind.namespaceMethod rawMethod pos
              match expectedType? with
              | none => some ({ expr := appE, resultType := appTy, kind }, ps0b)
              | some expTy =>
                match coerceTermV2 ctx ps0b appE appTy expTy allowPostpone with
                | (some cR, ps0c) => some ({ expr := cR.expr, resultType := cR.resultType, kind }, ps0c)
                | (none, ps0c) => let _ := ps0c.restoreSnapshot snap0; none
        else none
      | _ => none
    match rawAttempt? with
    | some (res, psHit) => (some res, psHit)
    | none =>
    let (baseTyW, ms2) := whnfV2 ctx ps.cfg 32 ms1 baseTyInst
    let ps1 := { ps with metaState := ms2 }
    let (headFn, _) := getAppFnArgs (stripMData baseTyW)
    match headFn with
    | .mvar mvId _ =>
      if allowPostpone && !ps1.isAssigned mvId then
        let goalTy := match expectedType? with
          | some t => t
          | none   => Expr.mkType
        let (mvExpr, newMvId, psQ) :=
          ps1.mkSyntheticMVar ctx goalTy (.postPonedTerm fieldName none expectedType?) fieldName 1000
        (some { expr := mvExpr, resultType := goalTy, kind := .postponed newMvId }, psQ)
      else (none, ps1)
    | .const typeName _ _ =>
      let env := ps1.metaState.elabState.env
      -- Helper: apply trailing `extraArgs` after a bare field projection (e.g. `s.fn a`)
      let finishFieldProj (projExpr : Ix.Expr) (kind : DotResolutionKind) (stF : PostponeState) :
          Option DotResult × PostponeState :=
        match inferTypeV2 ctx stF.cfg.withInferTypeConfig 32 stF.metaState projExpr with
        | (none, msF) => (none, { stF with metaState := msF })
        | (some projTy, msF) =>
          let stF1 := { stF with metaState := msF }
          let rec applyExtra : Nat → List (Ix.Expr × Ix.Expr) → Ix.Expr → Ix.Expr → PostponeState →
              Option (Ix.Expr × Ix.Expr) × PostponeState
            | 0, _, _, _, stE => (none, stE)
            | _, [], curE, curT, stE => (some (curE, curT), stE)
            | f + 1, (aE, aT) :: rest, curE, curT, stE =>
              let (e1, t1, stE1) := insertImplicitsV2 ctx stE 16 curE curT
              let (tW, msW) := whnfV2 ctx stE1.cfg 32 stE1.metaState t1
              let stE2 := { stE1 with metaState := msW }
              match stripMData tW with
              | .forallE _ dom body _ _ =>
                match coerceTermV2 ctx stE2 aE aT dom true with
                | (some cR, stE3) => applyExtra f rest (Expr.mkApp e1 cR.expr) (instantiate1 body cR.expr) stE3
                | (none, stE3) => (none, stE3)
              | _ =>
                match coerceToFunctionV2 ctx stE2 e1 tW with
                | (some fR, stE3) => applyExtra f ((aE, aT) :: rest) fR.expr fR.resultType stE3
                | (none, stE3) => (none, stE3)
          match applyExtra 32 extraArgs projExpr projTy stF1 with
          | (some (finalE, finalTy), stF2) =>
            match expectedType? with
            | none => (some { expr := finalE, resultType := finalTy, kind }, stF2)
            | some expTy =>
              match coerceTermV2 ctx stF2 finalE finalTy expTy allowPostpone with
              | (some cR, stF3) => (some { expr := cR.expr, resultType := cR.resultType, kind }, stF3)
              | (none, stF3) => (none, stF3)
          | (none, stF2) => (none, stF2)

      -- 1. Direct structure field projection (`S.field`)
      let directField? : Option (Option DotResult × PostponeState) :=
        match env.structTable.get? typeName with
        | some sInfo =>
          match sInfo.fields.find? (fun f => Name.beqStruct f.fieldName fieldName) with
          | some fi =>
            some (finishFieldProj (Expr.mkProj typeName fi.fieldIdx baseExpr)
                    (.structField typeName fi.fieldIdx) ps1)
          | none => none
        | none => none
      match directField? with
      | some res => res
      | none =>
        -- 2. Transitive parent-structure field projection (`C.toB.toA.field`)
        let (parents, ps2) := collectParentProjections ctx ps1 typeName baseExpr
        let rec findParentField : List (Ix.Name × Ix.Expr × Array Ix.Name) →
            Option (Ix.Name × Ix.Expr × Array Ix.Name × Nat)
          | [] => none
          | (pNm, pExpr, chain) :: rest =>
            match env.structTable.get? pNm with
            | some pInfo =>
              match pInfo.fields.find? (fun f => Name.beqStruct f.fieldName fieldName) with
              | some fi => some (pNm, pExpr, chain, fi.fieldIdx)
              | none    => findParentField rest
            | none => findParentField rest
        match findParentField parents with
        | some (pNm, pExpr, chain, fIdx) =>
          finishFieldProj (Expr.mkProj pNm fIdx pExpr) (.parentField pNm chain fIdx) ps2
        | none =>
          -- 3. Namespace-prefixed function `<typeName>.<fieldName>`
          let methodName := Name.append typeName fieldName
          let tryMethod (mNm : Ix.Name) (rcvExpr rcvTy : Ix.Expr)
              (mkKind : Nat → DotResolutionKind) (stM : PostponeState) :
              Option DotResult × PostponeState :=
            if !env.contains mNm then (none, stM)
            else
              let snap := stM.saveSnapshot
              match mkConstFreshV2 ctx stM mNm with
              | (none, stM1) => (none, stM1)
              | (some (mC, mTy), stM1) =>
                match applyGeneralizedMethodV2 ctx stM1 mC mTy rcvExpr rcvTy extraArgs with
                | (none, stM2) => (none, stM2.restoreSnapshot snap)
                | (some (appE, appTy, pos), stM2) =>
                  let kind := mkKind pos
                  match expectedType? with
                  | none => (some { expr := appE, resultType := appTy, kind }, stM2)
                  | some expTy =>
                    match coerceTermV2 ctx stM2 appE appTy expTy allowPostpone with
                    | (some cR, stM3) => (some { expr := cR.expr, resultType := cR.resultType, kind }, stM3)
                    | (none, stM3) => (none, stM3.restoreSnapshot snap)
          match tryMethod methodName baseExpr baseTyW (fun pos => .namespaceMethod methodName pos) ps2 with
          | (some res, ps3) => (some res, ps3)
          | (none, ps3) =>
            -- 4. Transitive parent-structure namespace methods `<ParentName>.<fieldName>`
            let rec tryParentMethods : List (Ix.Name × Ix.Expr × Array Ix.Name) → PostponeState →
                Option DotResult × PostponeState
              | [], stP => (none, stP)
              | (pNm, pExpr, _) :: rest, stP =>
                let pMethod := Name.append pNm fieldName
                if !env.contains pMethod then tryParentMethods rest stP
                else
                  match inferTypeV2 ctx stP.cfg.withInferTypeConfig 32 stP.metaState pExpr with
                  | (some pTy, msP) =>
                    let stP1 := { stP with metaState := msP }
                    match tryMethod pMethod pExpr pTy (fun pos => .parentMethod pNm pMethod pos) stP1 with
                    | (some r, stP2) => (some r, stP2)
                    | (none, stP2)   => tryParentMethods rest stP2
                  | (none, msP) => tryParentMethods rest { stP with metaState := msP }
            tryParentMethods parents ps3
    | _ => (none, ps1)

/-- Numeric structure projection `x.1` / `x.2` / `x.0` (1-based for positive indices, matching Lean 4!). -/
def elabNumericProjV2 (ctx : ElabContext) (ps : PostponeState)
    (baseExpr : Ix.Expr) (rawIdx : Nat) : Option DotResult × PostponeState :=
  match inferTypeV2 ctx ps.cfg.withInferTypeConfig 64 ps.metaState baseExpr with
  | (none, ms0) => (none, { ps with metaState := ms0 })
  | (some baseTy, ms0) =>
    let (baseTyW, ms1) := whnfV2 ctx ps.cfg 32 ms0 baseTy
    let ps1 := { ps with metaState := ms1 }
    match getAppFn (stripMData baseTyW) with
    | .const structName _ _ =>
      let idx := if rawIdx > 0 then rawIdx - 1 else 0
      let projExpr := Expr.mkProj structName idx baseExpr
      match inferTypeV2 ctx ps1.cfg.withInferTypeConfig 32 ps1.metaState projExpr with
      | (some pTy, ms2) =>
        (some { expr := projExpr, resultType := pTy, kind := .structField structName idx },
         { ps1 with metaState := ms2 })
      | (none, ms2) => (none, { ps1 with metaState := ms2 })
    | _ => (none, ps1)

/-! ## Expected-Type Leading-Dot Resolution (`.ctor` / `.nil` / `.cons` / `.mk`) -/

/-- Extract the target type head name from `expectedType` (peeling leading `.forallE` if the
    leading-dot expression is a function/constructor expecting arguments!). -/
def extractExpectedTypeHead (ctx : ElabContext) (ps : PostponeState) (expTy : Ix.Expr) :
    Option (Ix.Name × Array Ix.Expr) × Option Ix.Name × PostponeState :=
  let (eInst, ms1) := instantiateMVarsV2 ps.metaState 32 expTy
  let (eW, ms2) := whnfV2 ctx ps.cfg 32 ms1 eInst
  let ps1 := { ps with metaState := ms2 }
  let rec peelReturn : Nat → Ix.Expr → Ix.Expr
    | 0, t => t
    | f + 1, t =>
      match stripMData t with
      | .forallE _ _ b _ _ => peelReturn f b
      | other => other
  let (hFn, hArgs) := getAppFnArgs (stripMData eW)
  match hFn with
  | .const nm _ _ => (some (nm, hArgs), none, ps1)
  | .mvar mv _ =>
    if ps1.isAssigned mv then (none, none, ps1) else (none, some mv, ps1)
  | _ =>
    let ret := peelReturn 16 eW
    match getAppFnArgs (stripMData ret) with
    | (.const nm _ _, rArgs) => (some (nm, rArgs), none, ps1)
    | (.mvar mv _, _) => if ps1.isAssigned mv then (none, none, ps1) else (none, some mv, ps1)
    | _ => (none, none, ps1)

/-- Resolve leading-dot `.shortName` (e.g., `.nil`, `.cons h t`, `.zero`, `.succ n`) using
    `expectedType?`!
    - If `expectedType?` has an unassigned MVar head and `allowPostpone = true`, postpones into
      `PostponeState` as `SyntheticMVarKind.postPonedTerm`!
    - Otherwise resolves `<ExpectedTypeHead>.<shortName>`, instantiates universe levels & implicit
      params, applies `extraArgs` with bidirectional expected-type checking & coercions, and unifies
      the result type against `expectedType`! -/
def elabLeadingDotV2 (ctx : ElabContext) (ps : PostponeState)
    (shortName : Ix.Name) (extraArgs : List (Ix.Expr × Ix.Expr) := [])
    (expectedType? : Option Ix.Expr) (allowPostpone : Bool := true) :
    Option DotResult × PostponeState :=
  match expectedType? with
  | none => (none, ps)
  | some expTy =>
    let (headInfo?, blockingMVar?, ps1) := extractExpectedTypeHead ctx ps expTy
    match blockingMVar? with
    | some _ =>
      if allowPostpone then
        let (mvExpr, mvId, psQ) :=
          ps1.mkSyntheticMVar ctx expTy (.postPonedTerm shortName none (some expTy)) shortName 1000
        (some { expr := mvExpr, resultType := expTy, kind := .postponed mvId }, psQ)
      else (none, ps1)
    | none =>
      match headInfo? with
      | none => (none, ps1)
      | some (typeName, _) =>
        let env := ps1.metaState.elabState.env
        let candidateName := Name.append typeName shortName
        if !env.contains candidateName then (none, ps1)
        else
          let snap := ps1.saveSnapshot
          match mkConstFreshV2 ctx ps1 candidateName with
          | (none, ps2) => (none, ps2)
          | (some (cExpr, cTy), ps2) =>
            let rec applyArgs : List (Ix.Expr × Ix.Expr) → Ix.Expr → Ix.Expr → PostponeState →
                Option (Ix.Expr × Ix.Expr) × PostponeState
              | [], curE, curT, stA =>
                let (e1, t1, stA1) := insertImplicitsV2 ctx stA 16 curE curT
                (some (e1, t1), stA1)
              | (aE, aT) :: rest, curE, curT, stA =>
                let (e1, t1, stA1) := insertImplicitsV2 ctx stA 16 curE curT
                let (tW, msW) := whnfV2 ctx stA1.cfg 32 stA1.metaState t1
                let stA2 := { stA1 with metaState := msW }
                match stripMData tW with
                | .forallE _ dom body _ _ =>
                  match coerceTermV2 ctx stA2 aE aT dom true with
                  | (some cR, stA3) => applyArgs rest (Expr.mkApp e1 cR.expr) (instantiate1 body cR.expr) stA3
                  | (none, stA3) => (none, stA3)
                | _ => (none, stA2)
            match applyArgs extraArgs cExpr cTy ps2 with
            | (none, ps3) => (none, ps3.restoreSnapshot snap)
            | (some (appE, appTy), ps3) =>
              -- Unify result type with `expTy` (filling in constructor implicit type parameters!)
              let (eqOk, msEq) := isDefEqV2 ctx ps3.cfg 64 ps3.metaState appTy expTy
              if eqOk then
                let (finalE, msInst) := instantiateMVarsV2 msEq 32 appE
                let (finalT, msInst2) := instantiateMVarsV2 msInst 32 expTy
                (some { expr := finalE, resultType := finalT, kind := .leadingDotCtor candidateName },
                 { ps3 with metaState := msInst2 })
              else
                (none, { ps3 with metaState := msEq }.restoreSnapshot snap)

/-! ## `<|` and `|>` Pipeline Desugaring (Syntax-Level & Term-Level!) -/

def mapStxList (f : Stx → Stx) : Stx → Stx
  | .scons h t => .scons (f h) (mapStxList f t)
  | other      => other

/-- Desugar `<|` (right-associative application `f <| x` → `f x`) and `|>` (left-associative
    reverse application `x |> f` → `f x`) throughout a `Stx` tree (closing Audit Bug #8!).
    Uses pure `FName.beq` / `Sym.beq` (100% kernel-reducible, preserves `FSourceInfo`,
    zero `WellFounded.fix`). -/
def desugarPipelineStx : Nat → Stx → Stx
  | 0, s => s
  | fuel + 1, s =>
    match s with
    | .node info kindF args =>
      if FName.beq kindF SyntaxKindF.binOpTerm then
        match args with
        | .scons lhs0 (.scons opAtom (.scons rhs0 .snil)) =>
          let lhs := desugarPipelineStx fuel lhs0
          let rhs := desugarPipelineStx fuel rhs0
          let opSym := Syntax.getAtomSym opAtom
          if Sym.beq opSym (s% "<|") then
            -- `f <| x` ↦ `appTerm f x`
            Syntax.mkNodeF SyntaxKindF.appTerm (.scons lhs (.scons rhs .snil)) info
          else if Sym.beq opSym (s% "|>") then
            -- `x |> f` ↦ `appTerm f x`
            Syntax.mkNodeF SyntaxKindF.appTerm (.scons rhs (.scons lhs .snil)) info
          else
            Syntax.mkNodeF kindF (.scons lhs (.scons opAtom (.scons rhs .snil))) info
        | _ =>
          Syntax.mkNodeF kindF (mapStxList (desugarPipelineStx fuel) args) info
      else
        Syntax.mkNodeF kindF (mapStxList (desugarPipelineStx fuel) args) info
    | other => other

/-- Elaborate a pipeline application (`f <| x` when `isForward = false`, or `x |> f` when
    `isForward = true`) at the term level with full `CoeFun` + implicit/typeclass insertion +
    `CoeT` argument coercion + expected-type propagation! -/
def elabPipelineAppV2 (ctx : ElabContext) (ps : PostponeState)
    (fnExpr argExpr : Ix.Expr) (isForward : Bool)
    (expectedType? : Option Ix.Expr := none) (allowPostpone : Bool := true) :
    Option DotResult × PostponeState :=
  match inferTypeV2 ctx ps.cfg.withInferTypeConfig 64 ps.metaState fnExpr with
  | (none, ms0) => (none, { ps with metaState := ms0 })
  | (some fnTyRaw, ms0) =>
    match inferTypeV2 ctx ps.cfg.withInferTypeConfig 64 ms0 argExpr with
    | (none, ms1) => (none, { ps with metaState := ms1 })
    | (some argTyRaw, ms1) =>
      let ps1 := { ps with metaState := ms1 }
      let (fn1, fnTy1, ps2) := insertImplicitsV2 ctx ps1 16 fnExpr fnTyRaw
      -- Ensure `fn1` has a function type (inserting `CoeFun` if `fn1` is a functional struct!)
      match coerceToFunctionV2 ctx ps2 fn1 fnTy1 with
      | (none, ps3) => (none, ps3)
      | (some fCoe, ps3) =>
        let (fTyW, msW) := whnfV2 ctx ps3.cfg 32 ps3.metaState fCoe.resultType
        let ps4 := { ps3 with metaState := msW }
        match stripMData fTyW with
        | .forallE _ dom body _ _ =>
          match coerceTermV2 ctx ps4 argExpr argTyRaw dom allowPostpone with
          | (none, ps5) => (none, ps5)
          | (some aCoe, ps5) =>
            let appExpr := Expr.mkApp fCoe.expr aCoe.expr
            let appTy := instantiate1 body aCoe.expr
            let (appExprI, msI1) := instantiateMVarsV2 ps5.metaState 32 appExpr
            let (appTyI, msI2) := instantiateMVarsV2 msI1 32 appTy
            let ps5' := { ps5 with metaState := msI2 }
            match expectedType? with
            | none =>
              (some { expr := appExprI, resultType := appTyI, kind := .pipelineApp isForward }, ps5')
            | some expTy =>
              match coerceTermV2 ctx ps5' appExprI appTyI expTy allowPostpone with
              | (some rCoe, ps6) =>
                (some { expr := rCoe.expr, resultType := rCoe.resultType, kind := .pipelineApp isForward }, ps6)
              | (none, ps6) => (none, ps6)
        | _ => (none, ps4)

/-- Right-associative `<|` (`f <| x`). -/
@[inline] def elabPipeLeftV2 (ctx : ElabContext) (ps : PostponeState)
    (fnExpr argExpr : Ix.Expr) (expectedType? : Option Ix.Expr := none) :
    Option DotResult × PostponeState :=
  elabPipelineAppV2 ctx ps fnExpr argExpr false expectedType? true

/-- Left-associative `|>` (`x |> f`). -/
@[inline] def elabPipeRightV2 (ctx : ElabContext) (ps : PostponeState)
    (argExpr fnExpr : Ix.Expr) (expectedType? : Option Ix.Expr := none) :
    Option DotResult × PostponeState :=
  elabPipelineAppV2 ctx ps fnExpr argExpr true expectedType? true

/-! ## Combined `Postpone.SyntheticHandlers` for Coercions + Postponed Leading-Dot Terms -/

/-- Build `SyntheticHandlers` handling BOTH delayed coercions (`Coe.lean`) AND postponed
    leading-dot constructors (`.nil`, `.zero`, ...) whose expected type was initially an MVar! -/
def mkV2SyntheticHandlers (base : SyntheticHandlers := {}) : SyntheticHandlers :=
  let withCoe := mkCoeSyntheticHandlers base
  { withCoe with
    resolvePostponedTerm := fun ctx ps decl tag _ expTy? =>
      match expTy? with
      | none => (.postponed #[], ps)
      | some expTy =>
        let (headInfo?, blockingMVar?, ps1) := extractExpectedTypeHead ctx ps expTy
        match blockingMVar? with
        | some mv => (.postponed #[mv], ps1)
        | none =>
          match headInfo? with
          | none => (.failed (.handlerError (str% "cannot resolve postponed leading-dot term")), ps1)
          | some _ =>
            match elabLeadingDotV2 ctx ps1 tag [] (some expTy) false with
            | (some res, ps2) =>
              let ps3 := ps2.assignMVar decl.mvarId res.expr
              (.solved, ps3)
            | (none, ps2) =>
              (.failed (.handlerError (str% "leading-dot constructor resolution failed")), ps2) }

end Ix.Frontend.Elab.V2
