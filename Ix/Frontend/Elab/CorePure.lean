/-
  Ix.Frontend.Elab.CorePure: 100% First-Order Monomorphic Core Elaborator for IxCCAiur.

  Eliminates all `IxElabM` (`ElabContext → ElabState → ElabRes α`) closures,
  `Bind.bind` / `IxElabM.bind` lambdas, `withLocalDecl`/`withLetDecl` CPS continuations,
  higher-order `elabRec`/`evalTacticFn`/`elabTermFn` parameters, `observing?` closures,
  and interpolated `s!"..."` error strings so `IxCCAiur` compiles the full `Ix.Frontend`
  elaborator as first-order (`fo = true`) direct-call Aiur chips!

  Shares all data types, `Meta` (`*Pure`), `AuxDecls`, `CanonBlock`, `Scope`, `SccPass`,
  and prelude seeding directly with the main `Ix.Frontend` codebase (0 Ixon/AST changes).
-/
module

public import Ix.Frontend.Elab.Command

@[expose] public section

set_option autoImplicit false

namespace Ix.Frontend.Elab

open Ix.Frontend
open Ix.Frontend.Parser
open Ix.Frontend.Canon
open Ix.Frontend.AuxDecls

/-! ## Section 1: Pure First-Order `ElabRes` Helpers & Error Construction -/

@[inline] def errPure {α : Type} (ctx : ElabContext) (msg : String) (stx? : Option Stx := none) : ElabRes α :=
  let pos? := match stx? with
    | some stx =>
      match Syntax.getPos? stx with
      | some p => some p
      | none => ctx.refPos?
    | none => ctx.refPos?
  .error { pos?, msg }

@[inline] def withRefPure {α : Type} (ctx : ElabContext) (stx : Stx) (res : ElabRes α) : ElabRes α :=
  match res with
  | .ok a st' => .ok a st'
  | .error err =>
    match err.pos? with
    | some _ => .error err
    | none   =>
      let pos? := match Syntax.getPos? stx with
        | some p => some p
        | none => ctx.refPos?
      .error { err with pos? }

@[inline] def setEnvPure (st : ElabState) (env' : IxElabEnv) : ElabState :=
  match st with
  | ⟨_, mctx, nextId, autoUnivs, letContracts⟩ =>
    env'.bindEnv fun e' => ⟨e', mctx, nextId, autoUnivs, letContracts⟩

@[inline] def setMCtxPure (st : ElabState) (mctx' : MetavarContext) : ElabState :=
  match st with
  | ⟨env, _, nextId, autoUnivs, letContracts⟩ =>
    mctx'.bindMCtx fun m' => ⟨env, m', nextId, autoUnivs, letContracts⟩

@[inline] def mkForallFVarsPure (ctx : ElabContext) (fvars : Array Ix.Name)
    (body : Ix.Expr) (retContract : Ixon.ValueContract := .shared) : Ix.Expr :=
  mkForallFVarsList ctx.lctx retContract fvars.toList body

@[inline] def mkLambdaFVarsPure (ctx : ElabContext) (fvars : Array Ix.Name)
    (body : Ix.Expr) : Ix.Expr :=
  mkLambdaFVarsList ctx.lctx fvars.toList body

@[inline] def expandMacroPureSt (st : ElabState) (fuel : Nat) (stx : Stx) : Stx :=
  if st.env.macroRules.isEmpty then stx
  else expandTopMacroPure fuel st.env.macroRules stx

/-! ## Section 2: First-Order Helpers, Universe Level & Meta Helpers -/

def addLevelSucc : Nat → Ix.Level → Ix.Level
  | 0, acc => acc
  | n + 1, acc => addLevelSucc n (Level.mkSucc acc)

def foldLevelMax : List Ix.Level → Ix.Level → Ix.Level
  | [], acc => acc
  | u :: rest, acc => foldLevelMax rest (Level.mkMax acc u)

def foldLevelIMaxRev : List Ix.Level → Ix.Level → Ix.Level
  | [], acc => acc
  | x :: rest, acc => foldLevelIMaxRev rest (Level.mkIMax x acc)

def findStructFieldByName? (fieldId : Ix.Name) : List StructFieldInfo → Option StructFieldInfo
  | [] => none
  | f :: rest => if f.fieldName == fieldId then some f else findStructFieldByName? fieldId rest

def findStructFieldIdx? (fieldId : Ix.Name) : Nat → List StructFieldInfo → Option Nat
  | _, [] => none
  | idx, f :: rest => if f.fieldName == fieldId then some idx else findStructFieldIdx? fieldId (idx + 1) rest

def findParentWithMethod? (env : IxElabEnv) (fieldId : Ix.Name) : List Ix.Name → Option Ix.Name
  | [] => none
  | pName :: rest =>
    if env.contains (Name.append pName fieldId) then some pName
    else findParentWithMethod? env fieldId rest

def findConstByAddr? (env : IxElabEnv) (addr : Address) : List Ix.Name → Option Ix.Name
  | [] => none
  | nm :: rest =>
    if Name.computeHash nm == addr || env.importMap.lookupName? nm == some addr then some nm
    else findConstByAddr? env addr rest

def findDefaultOpTarget? (symS : Sym) : List OperatorSpec → Option Ix.Name
  | [] => none
  | op :: rest =>
    if op.symbol == symS then
      match op.targetFn with
      | some f => some (FName.toIxName f)
      | none => none
    else findDefaultOpTarget? symS rest

def decodeBinderNodesLoop : List Stx → List ParsedBinderGroup → List ParsedBinderGroup
  | [], rev => rev.reverse
  | b :: rest, rev => decodeBinderNodesLoop rest (decodeBinderNode b :: rev)

def mkImplicitBinderGroups : List ParsedBinderGroup → List ParsedBinderGroup
  | [] => []
  | g :: rest => { g with binderInfo := .implicit } :: mkImplicitBinderGroups rest

def mkParamLevelsLoop : List Ix.Name → List Ix.Level → Array Ix.Level
  | [], rev => Array.mk rev.reverse
  | nm :: rest, rev => mkParamLevelsLoop rest (Level.mkParam nm :: rev)

def mkFVarExprsLoop : List Ix.Name → List Ix.Expr → Array Ix.Expr
  | [], rev => Array.mk rev.reverse
  | fv :: rest, rev => mkFVarExprsLoop rest (Expr.mkFVar fv :: rev)

def collectBinderContractsLoop (lctx : LocalContext) :
    List Ix.Name → List Ixon.BinderContract → Array Ixon.BinderContract
  | [], rev => Array.mk rev.reverse
  | fv :: rest, rev =>
    match lctx.findFVar? fv with
    | some d => collectBinderContractsLoop lctx rest (d.contract :: rev)
    | none => collectBinderContractsLoop lctx rest rev

def instForallParamsLoop : List Ix.Expr → Ix.Expr → Ix.Expr
  | [], cur => cur
  | p :: rest, cur =>
    let next := match stripMData cur with
      | .forallE _ _ b _ _ => instantiate1 b p
      | other => other
    instForallParamsLoop rest next

def addAuxDeclsToLctxLoop (lc : LocalContext) : List AuxLocalDecl → LocalContext
  | [] => lc
  | d :: rest =>
    addAuxDeclsToLctxLoop
      (lc.addDecl { fvarId := d.fvarId, userName := d.binderName, type := d.domain, binderInfo := d.binderInfo })
      rest

def dedupNamesAcc (revSeen : List Ix.Name) : List Ix.Name → List Ix.Name
  | [] => revSeen.reverse
  | nm :: rest =>
    if revSeen.contains nm then dedupNamesAcc revSeen rest
    else dedupNamesAcc (nm :: revSeen) rest

def elabLevelsFuelPure (ctx : ElabContext) :
    Nat → ElabState → List Stx → List Ix.Level → ElabRes (List Ix.Level)
  | 0, _, _, _ => errPure ctx (str% "elaborator fuel exhausted in universe level") none
  | _, st, [], revAcc => .ok revAcc.reverse st
  | fuel + 1, st, stx :: rest, revAcc =>
    let oneRes : ElabRes Ix.Level :=
      withRefPure ctx stx <|
        match stx with
        | .ident _ _ idF =>
          let id := FName.toIxName idF
          if Name.isAnonymous id || id == Name.simple (str% "_") then
            let (u, st1) := mkFreshLevelMVarPure st
            .ok u st1
          else if ctx.univParams.contains id || ctx.scope.levelNames.contains id ||
                  st.autoBoundUnivs.contains id then
            .ok (Level.mkParam id) st
          else
            let st1 : ElabState := match st with
              | ⟨env, mctx, nextId, autoUnivs, lcs⟩ => ⟨env, mctx, nextId, autoUnivs ++ [id], lcs⟩
            .ok (Level.mkParam id) st1
        | .node _ kindF args =>
          let kind := FName.toIxName kindF
          if kind == SyntaxKind.levelLit then
            let numStr := Syntax.getAtomVal (args.getD 0 .missing)
            .ok (Level.ofNat ((parseNatLiteral numStr).getD 0)) st
          else if kind == SyntaxKind.levelAdd then
            match elabLevelsFuelPure ctx fuel st [args.getD 0 .missing] [] with
            | .error e => .error e
            | .ok [base] st1 =>
              let numStr := Syntax.getAtomVal (Syntax.getArg (args.getD 2 .missing) 0)
              let offset := (parseNatLiteral numStr).getD 0
              .ok (addLevelSucc offset base) st1
            | .ok _ _ => errPure ctx (str% "expected universe level") (some stx)
          else if kind == SyntaxKind.levelMax then
            let children := Syntax.getArgs (args.getD 1 .missing)
            match elabLevelsFuelPure ctx fuel st children.toList [] with
            | .error e => .error e
            | .ok [] st1 => .ok Level.mkZero st1
            | .ok (u :: us) st1 => .ok (foldLevelMax us u) st1
          else if kind == SyntaxKind.levelIMax then
            let children := Syntax.getArgs (args.getD 1 .missing)
            match elabLevelsFuelPure ctx fuel st children.toList [] with
            | .error e => .error e
            | .ok [] st1 => .ok Level.mkZero st1
            | .ok [u] st1 => .ok u st1
            | .ok (u :: us) st1 =>
              match (u :: us).reverse with
              | last :: initRev => .ok (foldLevelIMaxRev initRev last) st1
              | [] => .ok Level.mkZero st1
          else
            errPure ctx (str% "unexpected universe level syntax") (some stx)
        | _ =>
          errPure ctx (str% "expected universe level") (some stx)
    match oneRes with
    | .error e => .error e
    | .ok u st1 => elabLevelsFuelPure ctx fuel st1 rest (u :: revAcc)

def elabLevelPure (ctx : ElabContext) (fuel : Nat) (st : ElabState) (stx : Stx) : ElabRes Ix.Level :=
  match elabLevelsFuelPure ctx (Nat.add (Nat.mul fuel 4) 16) st [stx] [] with
  | .error e => .error e
  | .ok [u] st1 => .ok u st1
  | .ok _ _ => errPure ctx (str% "expected universe level") (some stx)

def elabLevelListPure (ctx : ElabContext) (fuel : Nat) (st : ElabState) :
    List Stx → List Ix.Level → ElabRes (Array Ix.Level)
  | [], revAcc => .ok (Array.mk revAcc.reverse) st
  | s :: rest, revAcc =>
    match elabLevelPure ctx fuel st s with
    | .error e => .error e
    | .ok u st1 => elabLevelListPure ctx fuel st1 rest (u :: revAcc)

def solveInstGoalsPure (ctx : ElabContext) (fuel : Nat) (st : ElabState) :
    List Ix.Expr → ElabState
  | [] => st
  | mvar :: rest =>
    match inferTypePure ctx st fuel mvar with
    | .error _ => solveInstGoalsPure ctx fuel st rest
    | .ok mTy st1 =>
      match synthInstancePure ctx 8 st1 mTy with
      | (some instExpr, st2) =>
        let (_, st3) := isDefEqPure ctx st2 fuel mvar instExpr
        solveInstGoalsPure ctx fuel st3 rest
      | (none, st2) =>
        solveInstGoalsPure ctx fuel st2 rest

def solveAllInstGoalsPure (ctx : ElabContext) (fuel : Nat) (st : ElabState) :
    List Ix.Expr → Bool × ElabState
  | [] => (true, st)
  | mvar :: rest =>
    match inferTypePure ctx st fuel mvar with
    | .error _ => (false, st)
    | .ok mTy st1 =>
      match synthInstancePure ctx 8 st1 mTy with
      | (some instExpr, st2) =>
        let (ok, st3) := isDefEqPure ctx st2 fuel mvar instExpr
        if ok then solveAllInstGoalsPure ctx fuel st3 rest else (false, st3)
      | (none, st2) => (false, st2)

def unifyExprPairsPure (ctx : ElabContext) (fuel : Nat) (st : ElabState) :
    List (Ix.Expr × Ix.Expr) → ElabState
  | [] => st
  | (a, b) :: rest =>
    let (_, st1) := isDefEqPure ctx st fuel a b
    unifyExprPairsPure ctx fuel st1 rest

def ensureSortIfNotForallPure (ctx : ElabContext) (st : ElabState) (fuel : Nat) (ty : Ix.Expr) : ElabRes Unit :=
  match stripMData ty with
  | .forallE .. | .sort .. => .ok () st
  | _ =>
    match ensureSortPure ctx st fuel ty with
    | .error e => .error e
    | .ok _ st1 => .ok () st1

/-! ## Section 3: First-Order Projections, Identifiers, and `ensureHasTypePure` -/

def elabProjOnExprPure (ctx : ElabContext) (st : ElabState) (fuel : Nat)
    (baseExpr : Ix.Expr) (fieldStx : Stx) : ElabRes Ix.Expr :=
  if Syntax.isOfKind fieldStx SyntaxKind.numLit then
    let nStr := Syntax.getAtomVal (Syntax.getArg fieldStx 0)
    let rawIdx := (parseNatLiteral nStr).getD 0
    match inferTypePure ctx st fuel baseExpr with
    | .error e => .error e
    | .ok baseTy st1 =>
      let baseTyWhnf := whnfPure ctx st1 fuel baseTy
      let (headFn, _) := getAppFnArgs baseTyWhnf
      match headFn with
      | .const structName _ _ =>
        let idx := if rawIdx > 0 then rawIdx - 1 else 0
        .ok (Expr.mkProj structName idx baseExpr) st1
      | _ => errPure ctx (str% "cannot project index from non-structure type") (some fieldStx)
  else
    let fieldId := Syntax.getId fieldStx
    match inferTypePure ctx st fuel baseExpr with
    | .error e => .error e
    | .ok baseTy st1 =>
      let baseTyWhnf := whnfPure ctx st1 fuel baseTy
      let (headFn, _) := getAppFnArgs baseTyWhnf
      match headFn with
      | .const typeName _ _ =>
        match st1.env.structTable.get? typeName with
        | some sInfo =>
          match findStructFieldByName? fieldId sInfo.fields.toList with
          | some fInfo => .ok (Expr.mkProj typeName fInfo.fieldIdx baseExpr) st1
          | none =>
            let methodName := Name.append typeName fieldId
            if st1.env.contains methodName then
              match mkConstWithFreshMVarLevelsPure ctx st1 methodName with
              | .error e => .error e
              | .ok (mConst, mTy) st2 =>
                let ((applied, instGoals, _), st3) := insertImplicitArgsPure ctx st2 16 mConst mTy []
                let st4 := solveInstGoalsPure ctx fuel st3 instGoals.reverse
                .ok (Expr.mkApp applied baseExpr) st4
            else
              match findParentWithMethod? st1.env fieldId sInfo.parents.toList with
              | some pName =>
                let basePName := (Name.conflictOrigName? pName).getD pName
                let pShort := (Name.components basePName).getLastD (str% "")
                let toParentName := Name.mkStr typeName (Sym.toString (Sym.append (s% "to") (Sym.ofString pShort)))
                let coercedRes : ElabRes Ix.Expr :=
                  if st1.env.contains toParentName then
                    match mkConstWithFreshMVarLevelsPure ctx st1 toParentName with
                    | .error e => .error e
                    | .ok (tpConst, tpTy) st2 =>
                      let ((tpApp, tpInsts, _), st3) := insertImplicitArgsPure ctx st2 16 tpConst tpTy []
                      let st4 := solveInstGoalsPure ctx fuel st3 tpInsts.reverse
                      .ok (Expr.mkApp tpApp baseExpr) st4
                  else .ok baseExpr st1
                match coercedRes with
                | .error e => .error e
                | .ok coercedBase st5 =>
                  let pMethodName := Name.append pName fieldId
                  match mkConstWithFreshMVarLevelsPure ctx st5 pMethodName with
                  | .error e => .error e
                  | .ok (mConst, mTy) st6 =>
                    let ((applied, instGoals, _), st7) := insertImplicitArgsPure ctx st6 16 mConst mTy []
                    let st8 := solveInstGoalsPure ctx fuel st7 instGoals.reverse
                    .ok (Expr.mkApp applied coercedBase) st8
              | none => errPure ctx (str% "unknown field or method on structure") (some fieldStx)
        | none =>
          let methodName :=
            let direct := Name.append typeName fieldId
            if st1.env.contains direct then direct
            else match Name.splitMergeVariant? typeName with
              | some (origType, tag, []) =>
                let varMethod := Name.mkMergeVariant (Name.append origType fieldId) tag
                if st1.env.contains varMethod then varMethod
                else
                  let origMethod := Name.append origType fieldId
                  if st1.env.contains origMethod then origMethod else direct
              | _ => direct
          if st1.env.contains methodName then
            match mkConstWithFreshMVarLevelsPure ctx st1 methodName with
            | .error e => .error e
            | .ok (mConst, mTy) st2 =>
              let ((applied, instGoals, _), st3) := insertImplicitArgsPure ctx st2 16 mConst mTy []
              let st4 := solveInstGoalsPure ctx fuel st3 instGoals.reverse
              .ok (Expr.mkApp applied baseExpr) st4
          else errPure ctx (str% "unknown field on type") (some fieldStx)
      | _ => errPure ctx (str% "cannot project field from expression of unknown structure type") (some fieldStx)

def applyFieldProjChainPure (ctx : ElabContext) (st : ElabState) (fuel : Nat) :
    List String → Ix.Expr → ElabRes Ix.Expr
  | [], cur => .ok cur st
  | fStr :: rest, cur =>
    match elabProjOnExprPure ctx st fuel cur (Syntax.mkSimpleIdent (Name.simple fStr)) with
    | .error e => .error e
    | .ok cur' st1 => applyFieldProjChainPure ctx st1 fuel rest cur'

def elabGlobalIdentPure (ctx : ElabContext) (st : ElabState) (fuel : Nat) (idStx : Stx)
    (rawId : Ix.Name) (explicitLvls? : Option (Array Ix.Level)) (allowBoolFallback : Bool) :
    ElabRes (Ix.Expr × Ix.Expr) :=
  let resolved := resolveIdentInScopeMap ctx.scope ctx.modIdx st.env.consts rawId
  let mappedResolved :=
    if st.env.contains resolved then resolved
    else
      let addr? := match ctx.modIdx.importMap.lookupName? resolved with
        | some a => some a
        | none => st.env.importMap.lookupName? resolved
      match addr? with
      | some addr => (findConstByAddr? st.env addr st.env.constOrder).getD resolved
      | none => resolved
  if st.env.contains mappedResolved then
    match explicitLvls? with
    | some lvls =>
      let cExpr := Expr.mkConst mappedResolved lvls
      match inferTypePure ctx st fuel cExpr with
      | .error e => .error e
      | .ok cTy st1 => .ok (cExpr, cTy) st1
    | none => mkConstWithFreshMVarLevelsPure ctx st mappedResolved
  else if allowBoolFallback && rawId == Name.simple (str% "true") &&
          st.env.contains (Name.mkStr2 (str% "Bool") (str% "true")) then
    .ok (Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "true")) #[],
         Expr.mkConst (Name.simple (str% "Bool")) #[]) st
  else if allowBoolFallback && rawId == Name.simple (str% "false") &&
          st.env.contains (Name.mkStr2 (str% "Bool") (str% "false")) then
    .ok (Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "false")) #[],
         Expr.mkConst (Name.simple (str% "Bool")) #[]) st
  else
    errPure ctx (str% "unknown identifier") (some idStx)

def elabIdentWithLevelsAndTypePure (ctx : ElabContext) (st : ElabState) (fuel : Nat)
    (idStx : Stx) (explicitLvls? : Option (Array Ix.Level)) : ElabRes (Ix.Expr × Ix.Expr) :=
  let rawId := Syntax.getId idStx
  match ctx.lctx.findUserName? rawId with
  | some decl => .ok (Expr.mkFVar decl.fvarId, decl.type) st
  | none =>
    match splitRootAndFields rawId with
    | some (rootName, fieldStrs) =>
      match ctx.lctx.findUserName? rootName with
      | some rootDecl =>
        match applyFieldProjChainPure ctx st fuel fieldStrs (Expr.mkFVar rootDecl.fvarId) with
        | .error e => .error e
        | .ok curExpr st1 =>
          match inferTypePure ctx st1 fuel curExpr with
          | .error e => .error e
          | .ok curTy st2 => .ok (curExpr, curTy) st2
      | none => elabGlobalIdentPure ctx st fuel idStx rawId explicitLvls? false
    | none => elabGlobalIdentPure ctx st fuel idStx rawId explicitLvls? true

def tryParentCoercionPure (ctx : ElabContext) (st : ElabState) (fuel : Nat)
    (actNorm actWhnf expWhnf expr' expTy : Ix.Expr) : ElabRes (Option Ix.Expr) :=
  let (actHead, _) := getAppFnArgs actWhnf
  let (expHead, _) := getAppFnArgs expWhnf
  match actHead, expHead with
  | .const actStruct _ _, .const expStruct _ _ =>
    match st.env.structTable.get? actStruct with
    | some sInfo =>
      if sInfo.parents.contains expStruct then
        let pShort := (Name.components expStruct).getLastD (str% "")
        let toParentName := Name.mkStr actStruct (Sym.toString (Sym.append (s% "to") (Sym.ofString pShort)))
        if st.env.contains toParentName then
          match mkConstWithFreshMVarLevelsPure ctx st toParentName with
          | .error e => .error e
          | .ok (tpConst, tpTy) st1 =>
            let ((tpApp, tpInsts, tpAfterTy), st2) := insertImplicitArgsPure ctx st1 16 tpConst tpTy []
            match stripMData (whnfPure ctx st2 fuel tpAfterTy) with
            | .forallE _ d b _ _ =>
              let (dOk, st3) := isDefEqPure ctx st2 fuel actNorm d
              let coerced := Expr.mkApp tpApp expr'
              let retTy := instantiate1 b expr'
              let (rOk, st4) := isDefEqPure ctx st3 fuel retTy expTy
              if dOk && rOk then
                let st5 := solveInstGoalsPure ctx fuel st4 tpInsts.reverse
                .ok (some coerced) st5
              else .ok none st4
            | _ => .ok none st2
        else .ok none st
      else .ok none st
    | none => .ok none st
  | _, _ => .ok none st

def tryCoeCoercionPure (ctx : ElabContext) (st : ElabState) (fuel : Nat)
    (actNorm expr' expTy : Ix.Expr) : ElabRes (Option Ix.Expr) :=
  let coeFnName := Name.mkStr2 (str% "Coe") (str% "coe")
  let coeClsName := Name.simple (str% "Coe")
  if st.env.contains coeFnName && st.env.contains coeClsName then
    match mkConstWithFreshMVarLevelsPure ctx st coeFnName with
    | .error e => .error e
    | .ok (coeConst, coeTy) st1 =>
      let ((coeApp, coeInsts, coeAfterTy), st2) := insertImplicitArgsPure ctx st1 16 coeConst coeTy []
      match stripMData (whnfPure ctx st2 fuel coeAfterTy) with
      | .forallE _ dom b _ _ =>
        let (dOk, st3) := isDefEqPure ctx st2 fuel actNorm dom
        let coerced := Expr.mkApp coeApp expr'
        let retTy := instantiate1 b expr'
        let (rOk, st4) := isDefEqPure ctx st3 fuel retTy expTy
        if dOk && rOk then
          let (allSolved, st5) := solveAllInstGoalsPure ctx fuel st4 coeInsts.reverse
          if allSolved then .ok (some coerced) st5 else .ok none st5
        else .ok none st4
      | _ => .ok none st2
  else .ok none st

def ensureHasKnownTypePure (ctx : ElabContext) (st : ElabState) (fuel : Nat) (stx : Stx)
    (expr actualTy : Ix.Expr) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  match expectedType? with
  | none => .ok (instantiateMVarsPure st.mctx 16 expr) st
  | some expTy =>
    let expTyWhnf := whnfForallPure ctx st fuel expTy
    let shouldPeelImplicits : Bool := match stripMData expTyWhnf with
      | .forallE _ _ _ bi _ => bi == .default
      | _                   => true
    let ((expr', instGoals, actualTy'), st1) :=
      if shouldPeelImplicits then insertImplicitArgsPure ctx st 16 expr actualTy []
      else ((expr, [], actualTy), st)
    let (ok, st2) := isDefEqPure ctx st1 fuel actualTy' expTy
    if ok then
      let st3 := solveInstGoalsPure ctx fuel st2 instGoals.reverse
      .ok (instantiateMVarsPure st3.mctx 16 expr') st3
    else
      let actNorm := instantiateMVarsPure st2.mctx 16 actualTy'
      let expNorm := instantiateMVarsPure st2.mctx 16 expTy
      let actWhnf := whnfPure ctx st2 fuel actNorm
      let expWhnf := whnfPure ctx st2 fuel expNorm
      match tryParentCoercionPure ctx st2 fuel actNorm actWhnf expWhnf expr' expTy with
      | .error e => .error e
      | .ok (some coerced) st3 =>
        let st4 := solveInstGoalsPure ctx fuel st3 instGoals.reverse
        .ok (instantiateMVarsPure st4.mctx 16 coerced) st4
      | .ok none st3 =>
        match tryCoeCoercionPure ctx st3 fuel actNorm expr' expTy with
        | .error e => .error e
        | .ok (some coerced) st4 =>
          let st5 := solveInstGoalsPure ctx fuel st4 instGoals.reverse
          .ok (instantiateMVarsPure st5.mctx 16 coerced) st5
        | .ok none _ =>
          errPure ctx (str% "type mismatch") (some stx)

def ensureHasTypePure (ctx : ElabContext) (st : ElabState) (fuel : Nat) (stx : Stx)
    (expr : Ix.Expr) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  match expectedType? with
  | none => .ok (instantiateMVarsPure st.mctx 16 expr) st
  | some _ =>
    match inferTypePure ctx st fuel expr with
    | .error e => .error e
    | .ok actualTy st1 => ensureHasKnownTypePure ctx st1 fuel stx expr actualTy expectedType?

/-! ## Section 4: First-Order Core Term Elaborator (Zero Closures, Pure Structural Recursion) -/

def stxMentionsStx (nm : Ix.Name) : Stx → Bool
  | .ident _ _ idF => FName.toIxName idF == nm
  | .node _ _ as   => stxMentionsStx nm as
  | .scons h t     => if stxMentionsStx nm h then true else stxMentionsStx nm t
  | _              => false

@[inline] def stxMentionsPure (nm : Ix.Name) (_fuel : Nat) (s : Stx) : Bool :=
  stxMentionsStx nm s

def buildTuplePairsStx : List Stx → Stx
  | []      => Syntax.mkSimpleIdent (Name.mkStr2 (str% "Unit") (str% "unit"))
  | [x]     => x
  | x :: xs =>
    let rhs := buildTuplePairsStx xs
    let prodMk := Syntax.mkSimpleIdent (Name.mkStr2 (str% "Prod") (str% "mk"))
    Syntax.mkNode SyntaxKind.appTerm
      #[Syntax.mkNode SyntaxKind.appTerm #[prodMk, x], rhs]

def buildListLitStx : List Stx → Stx
  | []      => Syntax.mkSimpleIdent (Name.mkStr2 (str% "List") (str% "nil"))
  | x :: xs =>
    let tail := buildListLitStx xs
    let consId := Syntax.mkSimpleIdent (Name.mkStr2 (str% "List") (str% "cons"))
    Syntax.mkNode SyntaxKind.appTerm
      #[Syntax.mkNode SyntaxKind.appTerm #[consId, x], tail]

/-- First-order recursive callback for structural-`Nat` bidirectional term elaboration.
    Using a single recursive callback instead of a 19-way `mutual`/`termination_by`
    block eliminates Lean's 19-way `PSum` + `WellFounded.fix` packing (~5M+ tree nodes),
    matching `Parser.termStep` so `IxCCAiur` compiles `elabTermCoreGo` with compact ASTs. -/
abbrev ElabTermRec := ElabContext → ElabState → Stx → Option Ix.Expr → ElabRes Ix.Expr

def elabBindersGo (elabRec : ElabTermRec) (fuel : Nat) (c0 : ElabContext) (s0 : ElabState) :
    List FlatBinderItem → List Ix.Name → ElabRes (Array Ix.Name × ElabContext)
  | [], revFVs => .ok (Array.mk revFVs.reverse, c0) s0
  | item :: rest, revFVs =>
    let domRes : ElabRes Ix.Expr := match item.typeStx? with
      | some tyStx =>
        match elabRec c0 s0 tyStx none with
        | .error e => .error e
        | .ok ty s1 =>
          match ensureSortPure c0 s1 32 ty with
          | .error e => .error e
          | .ok _ s2 => .ok ty s2
      | none =>
        let (u, s1) := mkFreshLevelMVarPure s0
        let (mv, s2) := mkFreshExprMVarPure c0 s1 (Expr.mkSort u) item.name
        .ok mv s2
    match domRes with
    | .error e => .error e
    | .ok domTy s' =>
      let (fvId, _, c', s'') := pushLocalDeclPure c0 s' item.name domTy item.binderInfo item.contract none none false
      elabBindersGo elabRec fuel c' s'' rest (fvId :: revFVs)

def elabFunItemsGo (elabRec : ElabTermRec) (fuel : Nat) (c0 : ElabContext) (s0 : ElabState)
    (bodyStx : Stx) : List FlatBinderItem → Option Ix.Expr → Array Ix.Name → ElabRes Ix.Expr
  | [], curExp?, curFVars =>
    match elabRec c0 s0 bodyStx curExp? with
    | .error e => .error e
    | .ok bodyExpr s1 => .ok (mkLambdaFVarsPure c0 curFVars bodyExpr) s1
  | item :: restItems, curExp?, curFVars =>
    let (expDom?, nextExpFn?) := match curExp? with
      | some eTy =>
        let eTyW := whnfPure c0 s0 32 eTy
        match stripMData eTyW with
        | .forallE _ d b _ _ => (some d, some b)
        | _                  => (none, none)
      | none => (none, none)
    let domRes : ElabRes Ix.Expr := match item.typeStx? with
      | some tyStx =>
        match elabRec c0 s0 tyStx none with
        | .error e => .error e
        | .ok t s1 =>
          match ensureSortPure c0 s1 32 t with
          | .error e => .error e
          | .ok _ s2 =>
            match expDom? with
            | some expD =>
              let (_, s3) := isDefEqPure c0 s2 32 t expD
              .ok t s3
            | none => .ok t s2
      | none =>
        match expDom? with
        | some expD => .ok expD s0
        | none =>
          let (u, s1) := mkFreshTypeStarLevelMVarPure s0
          let (mv, s2) := mkFreshUntypedBinderMVarPure c0 s1 (Expr.mkSort u) item.name
          .ok mv s2
    match domRes with
    | .error e => .error e
    | .ok domTy s' =>
      let (fvId, fvExpr, c', s'') := pushLocalDeclPure c0 s' item.name domTy item.binderInfo item.contract none none false
      let nextExp? := match nextExpFn? with
        | some b => some (instantiate1 b fvExpr)
        | none => none
      elabFunItemsGo elabRec fuel c' s'' bodyStx restItems nextExp? (curFVars.push fvId)

def elabAnonElemsGo (elabRec : ElabTermRec) (fuel : Nat) (c0 : ElabContext) (s0 : ElabState) (stxRef : Stx) :
    List Stx → Ix.Expr → Ix.Expr → ElabRes Ix.Expr
  | [], curFn, _ => .ok curFn s0
  | eStx :: rest, curFn, curTy =>
    let curTyInst := instantiateMVarsPure s0.mctx 16 curTy
    let curTyWhnf := whnfPure c0 s0 fuel curTyInst
    match stripMData curTyWhnf with
    | .forallE _ d b _ _ =>
      match elabRec c0 s0 eStx (some (betaReduceExpr d)) with
      | .error e => .error e
      | .ok fValExpr s1 =>
        elabAnonElemsGo elabRec fuel c0 s1 stxRef rest (Expr.mkApp curFn fValExpr) (instantiate1 b fValExpr)
    | _ => errPure c0 (str% "too many arguments in anonymous constructor") (some stxRef)

def elabStructFieldsGo (elabRec : ElabTermRec) (fuel : Nat) (c0 : ElabContext) (s0 : ElabState) (stxRef : Stx)
    (structName : Ix.Name) (assignedMap : NameMap Stx) (baseExpr? : Option Ix.Expr) :
    List StructFieldInfo → Ix.Expr → Ix.Expr → ElabRes Ix.Expr
  | [], curFn, _ => .ok curFn s0
  | fInfo :: rest, curFn, curTy =>
    let curTyWhnf := whnfPure c0 s0 fuel curTy
    match stripMData curTyWhnf with
    | .forallE _ d b _ _ =>
      let fValRes : ElabRes Ix.Expr := match assignedMap.get? fInfo.fieldName with
        | some vStx => elabRec c0 s0 vStx (some d)
        | none =>
          match baseExpr?, fInfo.defaultVal with
          | some bExpr, _ => .ok (Expr.mkProj structName fInfo.fieldIdx bExpr) s0
          | none, some defStx => elabRec c0 s0 defStx (some d)
          | none, none => errPure c0 (str% "missing field in structure") (some stxRef)
      match fValRes with
      | .error e => .error e
      | .ok fValExpr s1 =>
        elabStructFieldsGo elabRec fuel c0 s1 stxRef structName assignedMap baseExpr? rest
          (Expr.mkApp curFn fValExpr) (instantiate1 b fValExpr)
    | _ => errPure c0 (str% "unexpected constructor type for structure") (some stxRef)

def elabCtorFieldsGo (elabRec : ElabTermRec) (fuel : Nat) (c0 : ElabContext) (s0 : ElabState) (stxRef : Stx)
    (ctorName : Ix.Name) (indUnivs : Array Ix.Level) (params : Array Ix.Expr)
    (resTy : Ix.Expr) (ctorVars? : Option (Array Ix.Name)) (catchVar? : Option Ix.Name)
    (rhsStx : Stx) : Nat → Ix.Expr → Nat → Array Ix.Name → Array Ix.Expr → ElabRes Ix.Expr
  | 0, _, _, fvarIds, fvarExprs =>
    match catchVar? with
    | some vName =>
      if !Name.isAnonymous vName then
        let ctorApp := Expr.mkAppN (Expr.mkConst ctorName indUnivs) (params ++ fvarExprs)
        match inferTypePure c0 s0 fuel ctorApp with
        | .error e => .error e
        | .ok ctorAppTy s1 =>
          let (_, _, c', s2) := pushLocalDeclPure c0 s1 vName ctorAppTy .default default (some ctorApp) (some .value) false
          match elabRec c' s2 rhsStx (some resTy) with
          | .error e => .error e
          | .ok rhsExpr s3 => .ok (mkLambdaFVarsPure c' fvarIds rhsExpr) s3
      else
        match elabRec c0 s0 rhsStx (some resTy) with
        | .error e => .error e
        | .ok rhsExpr s1 => .ok (mkLambdaFVarsPure c0 fvarIds rhsExpr) s1
    | none =>
      match elabRec c0 s0 rhsStx (some resTy) with
      | .error e => .error e
      | .ok rhsExpr s1 => .ok (mkLambdaFVarsPure c0 fvarIds rhsExpr) s1
  | rem + 1, curCtorTy, fIdx, fvarIds, fvarExprs =>
    let curW := whnfPure c0 s0 fuel curCtorTy
    match stripMData curW with
    | .forallE defName fDom fBody _ _ =>
      let userVarName := match ctorVars? with
        | some vs =>
          let vn := vs.getD fIdx Name.mkAnon
          if Name.isAnonymous vn then defName else vn
        | none => defName
      let (fvId, fvExpr, c', s1) := pushLocalDeclPure c0 s0 userVarName fDom .default default none none false
      elabCtorFieldsGo elabRec fuel c' s1 stxRef ctorName indUnivs params resTy ctorVars? catchVar? rhsStx
        rem (instantiate1 fBody fvExpr) (fIdx + 1) (fvarIds.push fvId) (fvarExprs.push fvExpr)
    | _ => errPure c0 (str% "unexpected constructor type") (some stxRef)

def findMatchAltPure (c0 : ElabContext) (s0 : ElabState) (ival : Ix.InductiveVal)
    (ctorName : Ix.Name) (cval : Ix.ConstructorVal) :
    List Stx → Option (Option (Array Ix.Name) × Option Ix.Name × Stx)
  | [] => none
  | alt :: rest =>
    let pats := Syntax.getArgs (Syntax.getArg alt 1)
    let rhsStx := Syntax.getArg alt 3
    let pat0 := pats.getD 0 .missing
    if Syntax.isOfKind pat0 SyntaxKind.anonCtor && ival.ctors.size == 1 then
      let pElems := Syntax.getArgs (Syntax.getArg pat0 1)
      if cval.numFields >= 2 && pElems.size > cval.numFields then
        let preIds := decodePatternVarsLoop (Stx.arraySlice pElems 0 (cval.numFields - 1)).toList []
        let restElems := Stx.arraySlice pElems (cval.numFields - 1) pElems.size
        let tmpId := Name.mkNat (Name.simple (str% "_anon_pat")) restElems.size
        let nestedPat := Syntax.mkNode SyntaxKind.anonCtor
          #[Syntax.mkSimpleAtom (str% "⟨"), Syntax.mkNullNode restElems, Syntax.mkSimpleAtom (str% "⟩")]
        let nestedAlt := Syntax.mkNode SyntaxKind.matchAlt
          #[Syntax.mkSimpleAtom (str% "|"), Syntax.mkNullNode #[nestedPat],
            Syntax.mkSimpleAtom (str% "=>"), rhsStx]
        let nestedMatch := Syntax.mkNode SyntaxKind.matchTerm
          #[Syntax.mkSimpleAtom (str% "match"), Syntax.mkNullNode #[Syntax.mkSimpleIdent tmpId],
            Syntax.mkSimpleAtom (str% "with"), Syntax.mkNullNode #[nestedAlt]]
        some (some (preIds.push tmpId), none, nestedMatch)
      else
        let varNames := decodePatternVarsLoop pElems.toList []
        some (some varNames, none, rhsStx)
    else
      match decodeConstructorPattern c0.scope c0.modIdx s0.env pat0 with
      | some (patCtor, varNames) =>
        if patCtor == ctorName then some (some varNames, none, rhsStx)
        else findMatchAltPure c0 s0 ival ctorName cval rest
      | none =>
        let catchVar :=
          if Syntax.isOfKind pat0 SyntaxKind.holeTerm || Syntax.getAtomVal pat0 == (str% "_") then
            Name.mkAnon
          else Syntax.getId pat0
        some (none, some catchVar, rhsStx)

def elabMatchCtorsGo (elabRec : ElabTermRec) (fuel : Nat) (c0 : ElabContext) (s0 : ElabState) (stxRef : Stx)
    (ival : Ix.InductiveVal) (alts : Array Stx) (indUnivs : Array Ix.Level)
    (params : Array Ix.Expr) (resTy : Ix.Expr) :
    List Ix.Name → List Ix.Expr → ElabRes (Array Ix.Expr)
  | [], revMinors => .ok (Array.mk revMinors.reverse) s0
  | ctorName :: restCtors, revMinors =>
    match s0.env.find? ctorName with
    | some (.ctorInfo cval) =>
      match findMatchAltPure c0 s0 ival ctorName cval alts.toList with
      | none => errPure c0 (str% "non-exhaustive match") (some stxRef)
      | some (ctorVars?, catchVar?, rhsStx) =>
        let ctorInstTy := instForallParamsLoop params.toList
          (substExprLevelParams cval.cnst.levelParams indUnivs cval.cnst.type)
        match elabCtorFieldsGo elabRec fuel c0 s0 stxRef ctorName indUnivs params resTy ctorVars? catchVar? rhsStx
                cval.numFields ctorInstTy 0 #[] #[] with
        | .error e => .error e
        | .ok minorLam s1 =>
          elabMatchCtorsGo elabRec fuel c0 s1 stxRef ival alts indUnivs params resTy restCtors (minorLam :: revMinors)
    | _ => errPure c0 (str% "missing constructor info") (some stxRef)

def applyAppArgsGo (elabRec : ElabTermRec) (fuel : Nat) (c0 : ElabContext) (s0 : ElabState) (isExplicitAt : Bool) :
    List Stx → Ix.Expr → Ix.Expr → List Ix.Expr → ElabRes (Ix.Expr × Ix.Expr × List Ix.Expr)
  | [], curFn, curTy, pending => .ok (curFn, curTy, pending) s0
  | argStx :: rest, curFn, curTy, pending =>
    let ((curFn1, pending1, curTy1), s1) :=
      if !isExplicitAt then insertImplicitArgsPure c0 s0 16 curFn curTy pending
      else ((curFn, pending, curTy), s0)
    let curTyWhnf := whnfForallPure c0 s1 fuel curTy1
    match stripMData curTyWhnf with
    | .forallE _ dom body _ _ =>
      match elabRec c0 s1 argStx (some dom) with
      | .error e => .error e
      | .ok argExpr s2 =>
        applyAppArgsGo elabRec fuel c0 s2 isExplicitAt rest (Expr.mkApp curFn1 argExpr) (instantiate1 body argExpr) pending1
    | _ =>
      let (u1, s2) := mkFreshLevelMVarPure s1
      let (u2, s3) := mkFreshLevelMVarPure s2
      let (domMVar, s4) := mkFreshExprMVarPure c0 s3 (Expr.mkSort u1)
      let (codMVar, s5) := mkFreshExprMVarPure c0 s4 (Expr.mkSort u2)
      let arrowTy := Expr.mkArrow domMVar (liftLooseBVars codMVar 1)
      let (eqOk, s6) := isDefEqPure c0 s5 fuel curTyWhnf arrowTy
      if !eqOk then
        errPure c0 (str% "function expected in application") (some argStx)
      else
      match elabRec c0 s6 argStx (some domMVar) with
      | .error e => .error e
      | .ok argExpr s7 =>
        applyAppArgsGo elabRec fuel c0 s7 isExplicitAt rest (Expr.mkApp curFn1 argExpr) codMVar pending1

def findAssumpPure (gCtx : ElabContext) (fuel : Nat) (gTy : Ix.Expr) (sA : ElabState) :
    List LocalDecl → Option Ix.Expr × ElabState
  | [] => (none, sA)
  | d :: rest =>
    let dTy := instantiateMVarsPure sA.mctx 16 d.type
    let (ok, sB) := isDefEqPure gCtx sA fuel dTy gTy
    if ok then (some (Expr.mkFVar d.fvarId), sB) else findAssumpPure gCtx fuel gTy sB rest

def runCoreTacStepGo (elabRec : ElabTermRec) (fuel : Nat) (c0 : ElabContext) (s0 : ElabState) (tac : Stx) (goalId : Ix.Name) : ElabRes Unit :=
  match s0.mctx.findDecl? goalId with
  | none => errPure c0 (str% "unknown goal metavariable") (some tac)
  | some gDecl =>
    let gTy := instantiateMVarsPure s0.mctx 32 gDecl.type
    let gCtx : ElabContext := { c0 with lctx := gDecl.lctx }
    let k := Syntax.getKind tac
    if k == SyntaxKind.tacticRfl || k == SyntaxKind.tacticTrivial then
      let gTyW := whnfPure gCtx s0 fuel gTy
      let (hFn, hArgs) := getAppFnArgs gTyW
      match hFn with
      | .const cName cUnivs _ =>
        if cName == Name.simple (str% "Eq") && hArgs.size == 3 then
          let tyArg := hArgs.getD 0 gTyW
          let lhs   := hArgs.getD 1 gTyW
          let rhs   := hArgs.getD 2 gTyW
          let (ok, s1) := isDefEqPure gCtx s0 fuel lhs rhs
          if !ok then errPure c0 (str% "'rfl' failed: sides are not definitionally equal") (some tac)
          else
            let reflExpr := Expr.mkAppN
              (Expr.mkConst (Name.mkStr2 (str% "Eq") (str% "refl")) #[cUnivs.getD 0 Level.mkZero])
              #[tyArg, lhs]
            .ok () (setMCtxPure s1 (s1.mctx.assignExpr goalId reflExpr))
        else if cName == Name.simple (str% "True") && hArgs.isEmpty then
          .ok () (setMCtxPure s0 (s0.mctx.assignExpr goalId (Expr.mkConst (Name.mkStr2 (str% "True") (str% "intro")) #[])))
        else errPure c0 (str% "'rfl' failed: goal is not a reflexive equality") (some tac)
      | _ => errPure c0 (str% "'rfl' failed: goal is not an equality") (some tac)
    else if k == SyntaxKind.tacticExact then
      let termStx := Syntax.getArg tac 1
      match elabRec gCtx s0 termStx (some gTy) with
      | .error e => .error e
      | .ok val s1 =>
        let valInst := instantiateMVarsPure s1.mctx 32 val
        .ok () (setMCtxPure s1 (s1.mctx.assignExpr goalId valInst))
    else if k == SyntaxKind.tacticAssumption then
      match findAssumpPure gCtx fuel gTy s0 gDecl.lctx.revDecls with
      | (some fv, s1) => .ok () (setMCtxPure s1 (s1.mctx.assignExpr goalId fv))
      | (none, _) => errPure c0 (str% "'assumption' failed") (some tac)
    else if k == SyntaxKind.tacticDone then
      let solved := instantiateMVarsPure s0.mctx 32 (Expr.mkMVar goalId)
      if !s0.mctx.isExprAssigned goalId || hasExprMVar solved then
        errPure c0 (str% "tactic 'done' failed: unsolved goals remain") (some tac)
      else
        .ok () s0
    else errPure c0 (str% "tactic requires full tactic prover") (some tac)

def runCoreTacListGo (elabRec : ElabTermRec) (fuel : Nat) (c0 : ElabContext) (s0 : ElabState) (goalId : Ix.Name) : List Stx → ElabRes Unit
  | [] => .ok () s0
  | t :: rest =>
    match runCoreTacStepGo elabRec fuel c0 s0 t goalId with
    | .error e => .error e
    | .ok _ s1 => runCoreTacListGo elabRec fuel c0 s1 goalId rest

def elabTermLetGo (elabRec : ElabTermRec) (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (kind : Ix.Name) (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  let isBorrow := kind == SyntaxKind.letBorrowTerm
  let bPrefNode   := if isBorrow then args.getD 2 .missing else args.getD 1 .missing
  let idStx       := if isBorrow then args.getD 3 .missing else args.getD 2 .missing
  let bindersNode := if isBorrow then args.getD 4 .missing else args.getD 3 .missing
  let optTyNode   := if isBorrow then args.getD 5 .missing else args.getD 4 .missing
  let valStx      := if isBorrow then args.getD 7 .missing else args.getD 6 .missing
  let bodyStx     := if isBorrow then args.getD 9 .missing else args.getD 8 .missing
  let letName :=
    let id := Syntax.getId idStx
    if Name.isAnonymous id then Name.simple (str% "x") else id
  let bParsed := decodeContractPrefix bPrefNode
  let (vParsed, optTyStx?) :=
    if Syntax.getNumArgs optTyNode >= 3 then
      (decodeContractPrefix (Syntax.getArg optTyNode 1), some (Syntax.getArg optTyNode 2))
    else ({}, none)
  let merged := mergeParsedContracts bParsed vParsed
  let isBorrowMode := isBorrow || merged.isBorrow
  let binderContract : Ixon.BinderContract :=
    if isBorrowMode then { uses := merged.uses.getD .many, value := .localShared }
    else merged.toBinderContract
  let letKind : Ixon.LetKind := if isBorrowMode then .borrowShared else .value
  let paramGroups := decodeBinderNodesLoop (Syntax.getArgs bindersNode).toList []
  match elabBindersGo elabRec fuel ctx st (flattenBinderGroups paramGroups) [] with
  | .error e => .error e
  | .ok (fvars, ctx1) st1 =>
    let expValTyRes : ElabRes (Option Ix.Expr) := match optTyStx? with
      | some tyStx =>
        match elabRec ctx1 st1 tyStx none with
        | .error e => .error e
        | .ok t st2 =>
          match ensureSortPure ctx1 st2 32 t with
          | .error e => .error e
          | .ok _ st3 => .ok (some t) st3
      | none => .ok none st1
    match expValTyRes with
    | .error e => .error e
    | .ok expValTy? st2 =>
      match elabRec ctx1 st2 valStx expValTy? with
      | .error e => .error e
      | .ok vExpr st3 =>
        let vTyRes : ElabRes Ix.Expr := match expValTy? with
          | some t => .ok t st3
          | none   => inferTypePure ctx1 st3 fuel vExpr
        match vTyRes with
        | .error e => .error e
        | .ok vTy st4 =>
          let letTy := mkForallFVarsPure ctx1 fvars vTy
          let letVal := mkLambdaFVarsPure ctx1 fvars vExpr
          let (fvId, _, ctx2, st5) := pushLocalDeclPure ctx st4 letName letTy .default binderContract (some letVal) (some letKind) false
          match elabRec ctx2 st5 bodyStx expectedType? with
          | .error e => .error e
          | .ok bodyExpr st6 =>
            let nonDep := !containsFVar fvId bodyExpr
            let absBody := abstractFVar fvId bodyExpr
            let lc : Ixon.LetContract := { nonDep, kind := letKind, binder := binderContract }
            let st7 : ElabState := { st6 with localLetContracts := st6.localLetContracts.push lc }
            let letExpr := Expr.mkLetContract letName letTy letVal absBody nonDep binderContract letKind
            ensureHasTypePure ctx2 st7 fuel stx letExpr expectedType?

def findPatternTargetFVar? (lctx : LocalContext) (altsStx : Stx) (fvars : Array Ix.Name) : Option Ix.Name :=
  let rec go : List Ix.Name → Option Ix.Name
    | [] => fvars.back?
    | fvId :: rest =>
      match lctx.findFVar? fvId with
      | some d =>
        if d.binderInfo == .default && !stxMentionsPure d.userName 64 altsStx then some fvId
        else go rest
      | none => go rest
  go fvars.toList

def elabTermLetRecGo (elabRec : ElabTermRec) (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  let bPrefNode   := args.getD 2 .missing
  let idStx       := args.getD 3 .missing
  let bindersNode := args.getD 4 .missing
  let optTyNode   := args.getD 5 .missing
  let valStx      := args.getD 7 .missing
  let bodyStx     := args.getD 9 .missing
  let letName :=
    let id := Syntax.getId idStx
    if Name.isAnonymous id then Name.simple (str% "recFn") else id
  let bParsed := decodeContractPrefix bPrefNode
  let (vParsed, optTyStx?) :=
    if Syntax.getNumArgs optTyNode >= 3 then
      (decodeContractPrefix (Syntax.getArg optTyNode 1), some (Syntax.getArg optTyNode 2))
    else ({}, none)
  let binderContract : Ixon.BinderContract := (mergeParsedContracts bParsed vParsed).toBinderContract
  let paramGroups := decodeBinderNodesLoop (Syntax.getArgs bindersNode).toList []
  let flatParams := flattenBinderGroups paramGroups
  match elabBindersGo elabRec fuel ctx st flatParams [] with
  | .error e => .error e
  | .ok (fvars0, ctx0) st1 =>
    let retTyRes : ElabRes Ix.Expr := match optTyStx? with
      | some tyStx =>
        match elabRec ctx0 st1 tyStx none with
        | .error e => .error e
        | .ok t st2 =>
          match ensureSortIfNotForallPure ctx0 st2 32 t with
          | .error e => .error e
          | .ok _ st3 => .ok t st3
      | none =>
        let (u, s1) := mkFreshLevelMVarPure st1
        let (mv, s2) := mkFreshExprMVarPure ctx0 s1 (Expr.mkSort u)
        .ok mv s2
    match retTyRes with
    | .error e => .error e
    | .ok retTy st2 =>
      let letTy := mkForallFVarsPure ctx0 fvars0 retTy
      let (recFvId, _, ctxRec, st3) := pushLocalDeclPure ctx st2 letName letTy .default binderContract none none false
      match elabBindersGo elabRec fuel ctxRec st3 flatParams [] with
      | .error e => .error e
      | .ok (fvars, ctx1) st4 =>
        let expValTyRes : ElabRes (Option Ix.Expr) := match optTyStx? with
          | some tyStx =>
            match elabRec ctx1 st4 tyStx none with
            | .error e => .error e
            | .ok t st5 =>
              match ensureSortIfNotForallPure ctx1 st5 32 t with
              | .error e => .error e
              | .ok _ st6 => .ok (some t) st6
          | none => .ok none st4
        match expValTyRes with
        | .error e => .error e
        | .ok expValTy? st5 =>
          let vExprRes : ElabRes Ix.Expr :=
            if Syntax.isOfKind valStx SyntaxKind.nullKind then
              match findPatternTargetFVar? ctx1.lctx valStx fvars with
              | some lastFvId =>
                let lastName := match ctx1.lctx.findFVar? lastFvId with
                  | some d => d.userName
                  | none   => Name.simple (str% "x")
                let matchStx := Syntax.mkNode SyntaxKind.matchTerm
                  #[Syntax.mkSimpleAtom (str% "match"), Syntax.mkNullNode #[Syntax.mkSimpleIdent lastName],
                    Syntax.mkSimpleAtom (str% "with"), valStx]
                elabRec ctx1 st5 matchStx expValTy?
              | none => errPure ctx1 (str% "pattern-matching 'let rec' requires at least one parameter") (some stx)
            else elabRec ctx1 st5 valStx expValTy?
          match vExprRes with
          | .error e => .error e
          | .ok vExpr st6 =>
            let vTyRes : ElabRes Ix.Expr := match expValTy? with
              | some t => .ok t st6
              | none   => inferTypePure ctx1 st6 fuel vExpr
            match vTyRes with
            | .error e => .error e
            | .ok vTy st7 =>
              let fullTy := mkForallFVarsPure ctx1 fvars vTy
              let (eqOk, st8) := isDefEqPure ctx1 st7 fuel letTy fullTy
              if !eqOk then
                errPure ctx1 (str% "type mismatch in 'let rec' definition") (some stx)
              else
              let rawVal := mkLambdaFVarsPure ctx1 fvars vExpr
              let rawValInst := instantiateMVarsPure st8.mctx 32 rawVal
              let letTyInst := instantiateMVarsPure st8.mctx 32 letTy
              let letVal := tryLowerStructuralRecToRecOn st8.env recFvId rawValInst
              if containsFVar recFvId letVal then
                errPure ctx (str% "unresolved local recursion in 'let rec'") (some stx)
              else
              let (fvId, _, ctx2, st9) := pushLocalDeclPure ctx st8 letName letTyInst .default binderContract (some letVal) (some .value) false
              match elabRec ctx2 st9 bodyStx expectedType? with
              | .error e => .error e
              | .ok bodyExpr st10 =>
                let nonDep := !containsFVar fvId bodyExpr
                let absBody := abstractFVar fvId bodyExpr
                let lc : Ixon.LetContract := { nonDep, kind := .value, binder := binderContract }
                let st11 : ElabState := { st10 with localLetContracts := st10.localLetContracts.push lc }
                let letExpr := Expr.mkLetContract letName letTyInst letVal absBody nonDep binderContract .value
                ensureHasTypePure ctx2 st11 fuel stx letExpr expectedType?

def elabTermHaveGo (elabRec : ElabTermRec) (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  let idStx     := args.getD 1 .missing
  let optTyNode := args.getD 2 .missing
  let valStx    := args.getD 4 .missing
  let bodyStx   := args.getD 6 .missing
  let hName :=
    let id := Syntax.getId idStx
    if Name.isAnonymous id then Name.simple (str% "h") else id
  let expTyRes : ElabRes (Option Ix.Expr) :=
    if Syntax.getNumArgs optTyNode >= 2 then
      match elabRec ctx st (Syntax.getArg optTyNode 1) none with
      | .error e => .error e
      | .ok t st1 =>
        match ensureSortPure ctx st1 32 t with
        | .error e => .error e
        | .ok _ st2 => .ok (some t) st2
    else .ok none st
  match expTyRes with
  | .error e => .error e
  | .ok expTy? st1 =>
    match elabRec ctx st1 valStx expTy? with
    | .error e => .error e
    | .ok vExpr st2 =>
      let vTyRes : ElabRes Ix.Expr := match expTy? with
        | some t => .ok t st2
        | none   => inferTypePure ctx st2 fuel vExpr
      match vTyRes with
      | .error e => .error e
      | .ok vTy st3 =>
        let (fvId, _, ctx1, st4) := pushLocalDeclPure ctx st3 hName vTy .default default (some vExpr) (some .value) true
        match elabRec ctx1 st4 bodyStx expectedType? with
        | .error e => .error e
        | .ok bodyExpr st5 =>
          let absBody := abstractFVar fvId bodyExpr
          let lc : Ixon.LetContract := { nonDep := true, kind := .value, binder := default }
          let st6 : ElabState := { st5 with localLetContracts := st5.localLetContracts.push lc }
          let res := Expr.mkLetE hName vTy vExpr absBody true
          ensureHasTypePure ctx1 st6 fuel stx res expectedType?

def hasNatFastBinOpPure (env : IxElabEnv) (sym : String) : Bool :=
  (sym == (str% "+") && env.contains (Name.mkStr2 (str% "HAdd") (str% "hAdd")) &&
   env.contains (Name.simple (str% "instHAdd")) && env.contains (Name.simple (str% "instAddNat"))) ||
  (sym == (str% "^") && env.contains (Name.mkStr2 (str% "HPow") (str% "hPow")) &&
   env.contains (Name.simple (str% "instHPow")) && env.contains (Name.simple (str% "instPowNat")) &&
   env.contains (Name.simple (str% "instNatPowNat"))) ||
  ((sym == (str% "≤") || sym == (str% "<=")) && env.contains (Name.mkStr2 (str% "LE") (str% "le")) &&
   env.contains (Name.simple (str% "instLENat"))) ||
  ((sym == (str% "≥") || sym == (str% ">=")) && env.contains (Name.mkStr2 (str% "GE") (str% "ge")) &&
   env.contains (Name.simple (str% "instLENat"))) ||
  (sym == (str% "<") && env.contains (Name.mkStr2 (str% "LT") (str% "lt")) &&
   env.contains (Name.simple (str% "instLTNat"))) ||
  (sym == (str% ">") && env.contains (Name.mkStr2 (str% "GT") (str% "gt")) &&
   env.contains (Name.simple (str% "instLTNat")))

def buildNatFastBinOpPure (sym : String) (lhs rhs : Ix.Expr) : Ix.Expr × Ix.Expr :=
  let natConst := Expr.mkConst (Name.simple (str% "Nat")) #[]
  let zLvl := Level.mkZero
  if sym == (str% "+") then
    let instAdd := Expr.mkConst (Name.simple (str% "instAddNat")) #[]
    let instHAdd := Expr.mkAppN (Expr.mkConst (Name.simple (str% "instHAdd")) #[zLvl]) #[natConst, instAdd]
    let addExpr := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "HAdd") (str% "hAdd")) #[zLvl, zLvl, zLvl])
      #[natConst, natConst, natConst, instHAdd, lhs, rhs]
    (addExpr, natConst)
  else if sym == (str% "^") then
    let instNatPow := Expr.mkConst (Name.simple (str% "instNatPowNat")) #[]
    let instPow := Expr.mkAppN (Expr.mkConst (Name.simple (str% "instPowNat")) #[zLvl]) #[natConst, instNatPow]
    let instHPow := Expr.mkAppN (Expr.mkConst (Name.simple (str% "instHPow")) #[zLvl, zLvl]) #[natConst, natConst, instPow]
    let powExpr := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "HPow") (str% "hPow")) #[zLvl, zLvl, zLvl])
      #[natConst, natConst, natConst, instHPow, lhs, rhs]
    (powExpr, natConst)
  else if sym == (str% "≤") || sym == (str% "<=") then
    let instLE := Expr.mkConst (Name.simple (str% "instLENat")) #[]
    (Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "LE") (str% "le")) #[zLvl]) #[natConst, instLE, lhs, rhs], Expr.mkProp)
  else if sym == (str% "≥") || sym == (str% ">=") then
    let instLE := Expr.mkConst (Name.simple (str% "instLENat")) #[]
    (Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "GE") (str% "ge")) #[zLvl]) #[natConst, instLE, lhs, rhs], Expr.mkProp)
  else if sym == (str% "<") then
    let instLT := Expr.mkConst (Name.simple (str% "instLTNat")) #[]
    (Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "LT") (str% "lt")) #[zLvl]) #[natConst, instLT, lhs, rhs], Expr.mkProp)
  else
    let instLT := Expr.mkConst (Name.simple (str% "instLTNat")) #[]
    (Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "GT") (str% "gt")) #[zLvl]) #[natConst, instLT, lhs, rhs], Expr.mkProp)

def resolveFallbackBinOpNamePure (env : IxElabEnv) (sym : String) (targetName : Ix.Name) : Ix.Name :=
  let actualFnName? : Option Ix.Name :=
    if env.contains targetName then some targetName
    else if sym == (str% "+") then if env.contains (Name.mkStr2 (str% "Nat") (str% "add")) then some (Name.mkStr2 (str% "Nat") (str% "add")) else none
    else if sym == (str% "-") then if env.contains (Name.mkStr2 (str% "Nat") (str% "sub")) then some (Name.mkStr2 (str% "Nat") (str% "sub")) else none
    else if sym == (str% "*") then if env.contains (Name.mkStr2 (str% "Nat") (str% "mul")) then some (Name.mkStr2 (str% "Nat") (str% "mul")) else none
    else if sym == (str% "/") then if env.contains (Name.mkStr2 (str% "Nat") (str% "div")) then some (Name.mkStr2 (str% "Nat") (str% "div")) else none
    else if sym == (str% "%") then if env.contains (Name.mkStr2 (str% "Nat") (str% "mod")) then some (Name.mkStr2 (str% "Nat") (str% "mod")) else none
    else if sym == (str% "^") then if env.contains (Name.mkStr2 (str% "Nat") (str% "pow")) then some (Name.mkStr2 (str% "Nat") (str% "pow")) else none
    else if sym == (str% "==") then if env.contains (Name.mkStr2 (str% "Nat") (str% "beq")) then some (Name.mkStr2 (str% "Nat") (str% "beq")) else none
    else if sym == (str% "≤") || sym == (str% "<=") then if env.contains (Name.mkStr2 (str% "Nat") (str% "ble")) then some (Name.mkStr2 (str% "Nat") (str% "ble")) else none
    else none
  match actualFnName? with
  | some n => n
  | none =>
    match Name.components targetName with
    | _ :: last :: _ => Name.simple last
    | [only]         => Name.simple only
    | []             => targetName

def elabTermBinOpGo (elabRec : ElabTermRec) (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  let lhsStx := args.getD 0 .missing
  let opAtom := args.getD 1 .missing
  let rhsStx := args.getD 2 .missing
  let symS := Syntax.getAtomSym opAtom
  if Sym.beq symS (s% "<|") || Sym.beq symS (s% "|>") then
    elabRec ctx st (Ix.Frontend.Elab.V2.desugarPipelineStx 2 stx) expectedType?
  else
  let sym := Sym.toString symS
  let targetName? := match findBuiltinOpTarget? sym with
    | some n => some n
    | none => findDefaultOpTarget? symS defaultOperators
  match targetName? with
  | none => errPure ctx (str% "unknown binary operator") (some stx)
  | some targetName =>
    let natConst := Expr.mkConst (Name.simple (str% "Nat")) #[]
    let zLvl := Level.mkZero
    if (sym == (str% "=") && st.env.contains (Name.simple (str% "Eq"))) ||
       (sym == (str% "≠") && st.env.contains (Name.simple (str% "Ne"))) then
      let relName := if sym == (str% "=") then Name.simple (str% "Eq") else Name.simple (str% "Ne")
      match elabRec ctx st lhsStx none with
      | .error e => .error e
      | .ok lhs st1 =>
        match inferTypePure ctx st1 fuel lhs with
        | .error e => .error e
        | .ok lhsTyRaw st2 =>
          let lhsTy := instantiateMVarsPure st2.mctx 16 lhsTyRaw
          match elabRec ctx st2 rhsStx (some lhsTy) with
          | .error e => .error e
          | .ok rhs st3 =>
            let lhsTyFinal := instantiateMVarsPure st3.mctx 16 lhsTy
            let uRes : ElabRes Ix.Level :=
              if lhsTyFinal == natConst then .ok (Level.mkSucc zLvl) st3
              else
                match ensureSortPure ctx st3 32 lhsTyFinal with
                | .error e => .error e
                | .ok u st4 => .ok (normalizeLevel u) st4
            match uRes with
            | .error e => .error e
            | .ok uNorm st4 =>
              let relExpr := Expr.mkAppN (Expr.mkConst relName #[uNorm]) #[lhsTyFinal, lhs, rhs]
              ensureHasKnownTypePure ctx st4 fuel stx relExpr Expr.mkProp expectedType?
    else if hasNatFastBinOpPure st.env sym then
      match elabRec ctx st lhsStx (if sym == (str% "+") || sym == (str% "^") then expectedType? else none) with
      | .error e => .error e
      | .ok lhs st1 =>
        match inferTypePure ctx st1 fuel lhs with
        | .error e => .error e
        | .ok lhsTyRaw st2 =>
          let lhsTy := instantiateMVarsPure st2.mctx 16 lhsTyRaw
          match elabRec ctx st2 rhsStx (some lhsTy) with
          | .error e => .error e
          | .ok rhs st3 =>
            let lhsTyFinal := instantiateMVarsPure st3.mctx 16 lhsTy
            if lhsTyFinal == natConst then
              let (opExpr, opTy) := buildNatFastBinOpPure sym lhs rhs
              ensureHasKnownTypePure ctx st3 fuel stx opExpr opTy expectedType?
            else
              let fnIdStx := Syntax.mkSimpleIdent targetName
              let appStx := Syntax.mkNode SyntaxKind.appTerm
                #[Syntax.mkNode SyntaxKind.appTerm #[fnIdStx, lhsStx], rhsStx]
              elabRec ctx st3 appStx expectedType?
    else
      let fnName := resolveFallbackBinOpNamePure st.env sym targetName
      let fnIdStx := Syntax.mkSimpleIdent fnName
      let appStx := Syntax.mkNode SyntaxKind.appTerm
        #[Syntax.mkNode SyntaxKind.appTerm #[fnIdStx, lhsStx], rhsStx]
      elabRec ctx st appStx expectedType?

/-- Pure first-order `List.zip` specialized to `Ix.Expr` (avoids unsaturated `Prod.mk` in `List.zipWith`). -/
def zipExprLists : List Ix.Expr → List Ix.Expr → List (Ix.Expr × Ix.Expr)
  | x :: xs, y :: ys => (x, y) :: zipExprLists xs ys
  | _, _ => []

def elabTermAnonCtorGo (elabRec : ElabTermRec) (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  let elemStxs := Syntax.getArgs (args.getD 1 .missing)
  match expectedType? with
  | none => errPure ctx (str% "anonymous constructor requires a known expected type") (some stx)
  | some expTy =>
    let expTyWhnf := whnfPure ctx st fuel expTy
    let (headFn, expArgs) := getAppFnArgs expTyWhnf
    match headFn with
    | .const indName _ _ =>
      match st.env.find? indName with
      | some (.inductInfo ival) =>
        match ival.ctors[0]? with
        | some ctorName =>
          let numFields? := match st.env.find? ctorName with
            | some (.ctorInfo cval) => some cval.numFields
            | _ => none
          let effectiveElems : Array Stx :=
            match numFields? with
            | some nf =>
              if nf >= 2 && elemStxs.size > nf then
                let pre := Stx.arraySlice elemStxs 0 (nf - 1)
                let rest := Stx.arraySlice elemStxs (nf - 1) elemStxs.size
                let nestedAnon := Syntax.mkNode SyntaxKind.anonCtor
                  #[Syntax.mkSimpleAtom (str% "⟨"), Syntax.mkNullNode rest, Syntax.mkSimpleAtom (str% "⟩")]
                pre.push nestedAnon
              else elemStxs
            | none => elemStxs
          match mkConstWithFreshMVarLevelsPure ctx st ctorName with
          | .error e => .error e
          | .ok (ctorConst, ctorTy) st1 =>
            let ((ctorApplied, instGoals, afterParamsTy), st2) := insertImplicitArgsPure ctx st1 16 ctorConst ctorTy []
            let (_, ctorParamMVars) := getAppFnArgs ctorApplied
            let st3 := unifyExprPairsPure ctx fuel st2 (zipExprLists ctorParamMVars.toList (expArgs.toList.take ival.numParams))
            match elabAnonElemsGo elabRec fuel ctx st3 stx effectiveElems.toList ctorApplied afterParamsTy with
            | .error e => .error e
            | .ok curFn st4 =>
              let st5 := solveInstGoalsPure ctx fuel st4 instGoals
              let res := instantiateMVarsPure st5.mctx 32 curFn
              ensureHasTypePure ctx st5 fuel stx res (some expTyWhnf)
        | none => errPure ctx (str% "inductive has no constructors") (some stx)
      | _ => errPure ctx (str% "expected inductive/structure type") (some stx)
    | _ => errPure ctx (str% "expected known inductive or structure type") (some stx)

def insertStructAssignsLoop (acc : NameMap Stx) : List Stx → NameMap Stx
  | [] => acc
  | assignStx :: rest =>
    insertStructAssignsLoop
      (acc.insert (Syntax.getId (Syntax.getArg assignStx 0)) (Syntax.getArg assignStx 2))
      rest

def elabTermStructInstGo (elabRec : ElabTermRec) (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  let withNode    := args.getD 1 .missing
  let assignsNode := args.getD 2 .missing
  let baseRes : ElabRes (Option Ix.Expr) :=
    if Syntax.isNone withNode || Syntax.isMissing withNode then .ok none st
    else
      let bStx := if Syntax.isOfKind withNode SyntaxKind.nullKind then Syntax.getArg withNode 0 else withNode
      match elabRec ctx st bStx expectedType? with
      | .error e => .error e
      | .ok b st1 => .ok (some b) st1
  match baseRes with
  | .error e => .error e
  | .ok baseExpr? st1 =>
    let expTyRes : ElabRes Ix.Expr := match expectedType?, baseExpr? with
      | _, some b =>
        match inferTypePure ctx st1 fuel b with
        | .error e => .error e
        | .ok bTy st2 => .ok (whnfPure ctx st2 fuel bTy) st2
      | some t, none => .ok (whnfPure ctx st1 fuel t) st1
      | none, none => errPure ctx (str% "structure literal requires an expected structure type") (some stx)
    match expTyRes with
    | .error e => .error e
    | .ok expTy st2 =>
      let (headFn, expArgs) := getAppFnArgs expTy
      match headFn with
      | .const structName _ _ =>
        match st2.env.structTable.get? structName with
        | none => errPure ctx (str% "not a registered structure") (some stx)
        | some sInfo =>
          let assignedMap : NameMap Stx :=
            insertStructAssignsLoop NameMap.empty (Syntax.getArgs assignsNode).toList
          match mkConstWithFreshMVarLevelsPure ctx st2 sInfo.ctorName with
          | .error e => .error e
          | .ok (ctorConst, ctorTy) st3 =>
            let ((ctorApplied, instGoals, afterParamsTy), st4) := insertImplicitArgsPure ctx st3 16 ctorConst ctorTy []
            let (_, ctorParamMVars) := getAppFnArgs ctorApplied
            let st5 := unifyExprPairsPure ctx fuel st4 (zipExprLists ctorParamMVars.toList expArgs.toList)
            match elabStructFieldsGo elabRec fuel ctx st5 stx structName assignedMap baseExpr? sInfo.fields.toList ctorApplied afterParamsTy with
            | .error e => .error e
            | .ok curFn st6 =>
              let st7 := solveInstGoalsPure ctx fuel st6 instGoals.reverse
              ensureHasTypePure ctx st7 fuel stx curFn (some expTy)
      | _ => errPure ctx (str% "structure literal requires a known structure type") (some stx)

def elabTermIfGo (elabRec : ElabTermRec) (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  let isDep := args.size == 8
  let condStx := if isDep then args.getD 3 .missing else args.getD 2 .missing
  let thenStx := if isDep then args.getD 5 .missing else args.getD 4 .missing
  let elseStx := if isDep then args.getD 7 .missing else args.getD 6 .missing
  if isDep && st.env.contains (Name.simple (str% "dite")) && st.env.contains (Name.simple (str% "Decidable")) then
    let hId := Syntax.getId (args.getD 1 .missing)
    match elabRec ctx st condStx (some Expr.mkProp) with
    | .error e => .error e
    | .ok condProp st1 =>
      let notCondProp := Expr.mkApp (Expr.mkConst (Name.simple (str% "Not")) #[]) condProp
      let (branchTy, st2) := match expectedType? with
        | some t => (t, st1)
        | none =>
          let (u, s1) := mkFreshLevelMVarPure st1
          mkFreshExprMVarPure ctx s1 (Expr.mkSort u)
      let (hFv1, _, ctx1, st3) := pushLocalDeclPure ctx st2 hId condProp .default default none none false
      match elabRec ctx1 st3 thenStx (some branchTy) with
      | .error e => .error e
      | .ok tVal st4 =>
        let thenLam := mkLambdaFVarsPure ctx1 #[hFv1] tVal
        let (hFv2, _, ctx2, st5) := pushLocalDeclPure ctx st4 hId notCondProp .default default none none false
        match elabRec ctx2 st5 elseStx (some branchTy) with
        | .error e => .error e
        | .ok eVal st6 =>
          let elseLam := mkLambdaFVarsPure ctx2 #[hFv2] eVal
          match ensureSortPure ctx st6 32 branchTy with
          | .error e => .error e
          | .ok branchSort st7 =>
            let decTy := Expr.mkApp (Expr.mkConst (Name.simple (str% "Decidable")) #[]) condProp
            let (decInst, st8) := match synthInstancePure ctx 8 st7 decTy with
              | (some inst, s1) => (inst, s1)
              | (none, s1) => mkFreshExprMVarPure ctx s1 decTy
            let res := Expr.mkAppN (Expr.mkConst (Name.simple (str% "dite")) #[branchSort])
              #[branchTy, condProp, decInst, thenLam, elseLam]
            ensureHasTypePure ctx st8 fuel stx res expectedType?
  else if st.env.contains (Name.mkStr2 (str% "Bool") (str% "casesOn")) then
    let boolTy := Expr.mkConst (Name.simple (str% "Bool")) #[]
    let boolAttempt : ElabRes Ix.Expr :=
      match elabRec ctx st condStx (some boolTy) with
      | .error e => .error e
      | .ok condExpr st1 =>
        let (branchTy, st2) := match expectedType? with
          | some t => (t, st1)
          | none =>
            let (u, s1) := mkFreshLevelMVarPure st1
            mkFreshExprMVarPure ctx s1 (Expr.mkSort u)
        match elabRec ctx st2 thenStx (some branchTy) with
        | .error e => .error e
        | .ok thenExpr st3 =>
          match elabRec ctx st3 elseStx (some branchTy) with
          | .error e => .error e
          | .ok elseExpr st4 =>
            match ensureSortPure ctx st4 32 branchTy with
            | .error e => .error e
            | .ok branchSort st5 =>
              let motive := Expr.mkLam (Name.simple (str% "b")) boolTy (liftLooseBVars branchTy 1) .default
              let casesOnConst := Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "casesOn")) #[branchSort]
              let res := Expr.mkAppN casesOnConst #[motive, condExpr, elseExpr, thenExpr]
              ensureHasTypePure ctx st5 fuel stx res expectedType?
    match boolAttempt with
    | .ok res stOk => .ok res stOk
    | .error _ =>
      let iteId := Syntax.mkSimpleIdent (Name.simple (str% "ite"))
      let appStx := Syntax.mkNode SyntaxKind.appTerm
        #[Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkNode SyntaxKind.appTerm #[iteId, condStx], thenStx], elseStx]
      elabRec ctx st appStx expectedType?
  else
    let iteId := Syntax.mkSimpleIdent (Name.simple (str% "ite"))
    let appStx := Syntax.mkNode SyntaxKind.appTerm
      #[Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkNode SyntaxKind.appTerm #[iteId, condStx], thenStx], elseStx]
    elabRec ctx st appStx expectedType?

def elabTermMatchGo (elabRec : ElabTermRec) (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  let discrs := Syntax.getArgs (args.getD 1 .missing)
  let alts   := Syntax.getArgs (args.getD 3 .missing)
  if discrs.isEmpty then errPure ctx (str% "match expression requires at least one discriminant") (some stx)
  else
    let discrStx := discrs.getD 0 .missing
    match elabRec ctx st discrStx none with
    | .error e => .error e
    | .ok discrExpr st1 =>
      match inferTypePure ctx st1 fuel discrExpr with
      | .error e => .error e
      | .ok discrTy st2 =>
        let discrTyWhnf := whnfPure ctx st2 fuel discrTy
        let (headFn, headArgs) := getAppFnArgs discrTyWhnf
        let (resTy, st3) := match expectedType? with
          | some t => (t, st2)
          | none =>
            let (u, s1) := mkFreshLevelMVarPure st2
            mkFreshExprMVarPure ctx s1 (Expr.mkSort u)
        match headFn with
        | .const indName indUnivs _ =>
          match st3.env.find? indName with
          | some (.inductInfo ival) =>
            let casesOnName := Name.mkStr indName (str% "casesOn")
            match st3.env.find? casesOnName with
            | some (.defnInfo casesOnDef) =>
              let univsRes : ElabRes (Array Ix.Level) :=
                if casesOnDef.cnst.levelParams.size == indUnivs.size + 1 then
                  match ensureSortPure ctx st3 32 resTy with
                  | .error e => .error e
                  | .ok uMot st4 => .ok (#[uMot] ++ indUnivs) st4
                else .ok indUnivs st3
              match univsRes with
              | .error e => .error e
              | .ok casesOnUnivs st4 =>
                let params := Stx.arraySlice headArgs 0 ival.numParams
                let indices := Stx.arraySlice headArgs ival.numParams headArgs.size
                let afterParamsInst := instForallParamsLoop params.toList
                  (substExprLevelParams ival.cnst.levelParams indUnivs ival.cnst.type)
                let (idxFVars, idxDecls, _) := openForallTelescope ival.numIndices afterParamsInst (str% "midx") 0 #[] #[]
                let majDom := Expr.mkAppN (Expr.mkConst indName indUnivs) (params ++ idxFVars)
                let (majFvId, _) := mkAuxFVar (str% "mmaj") 0
                let majDecl : AuxLocalDecl := { fvarId := majFvId, binderName := Name.simple (str% "x"), domain := majDom }
                let motiveLam := closeLambdas (idxDecls.push majDecl) resTy
                match elabMatchCtorsGo elabRec fuel ctx st4 stx ival alts indUnivs params resTy ival.ctors.toList [] with
                | .error e => .error e
                | .ok minorExprs st5 =>
                  let fullApp := Expr.mkAppN (Expr.mkConst casesOnName casesOnUnivs)
                    (params ++ #[motiveLam] ++ indices ++ #[discrExpr] ++ minorExprs)
                  ensureHasTypePure ctx st5 fuel stx fullApp (some resTy)
            | _ => errPure ctx (str% "casesOn not found for match expression") (some stx)
          | _ => errPure ctx (str% "discriminant type is not an inductive type") (some stx)
        | _ => errPure ctx (str% "match discriminant must have an inductive type") (some discrStx)

def elabTermAppGo (elabRec : ElabTermRec) (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (stx : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  let (fnStx, argStxs) := flattenAppSyntax 256 stx []
  let isExplicitAt :=
    Syntax.isOfKind fnStx SyntaxKind.explicitTerm &&
    Syntax.getAtomVal (Syntax.getArg fnStx 0) == (str% "@")
  let fnRes : ElabRes (Ix.Expr × Ix.Expr) := match fnStx with
    | .ident .. => elabIdentWithLevelsAndTypePure ctx st fuel fnStx none
    | _ =>
      match elabRec ctx st fnStx none with
      | .error e => .error e
      | .ok e st1 =>
        match inferTypePure ctx st1 fuel e with
        | .error err => .error err
        | .ok t st2 => .ok (e, t) st2
  match fnRes with
  | .error e => .error e
  | .ok (fnExpr, fnTy) st1 =>
    match applyAppArgsGo elabRec fuel ctx st1 isExplicitAt argStxs.toList fnExpr fnTy [] with
    | .error e => .error e
    | .ok (curFn, curTy, pendingInstGoals) st2 =>
      let st3 := solveInstGoalsPure ctx fuel st2 pendingInstGoals.reverse
      ensureHasKnownTypePure ctx st3 fuel stx curFn curTy expectedType?

def elabTermSortOrLitPure (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (kind : Ix.Name) (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  if kind == SyntaxKind.holeTerm then
    let (ty, st1) := match expectedType? with
      | some t => (t, st)
      | none   =>
        let (u, s1) := mkFreshLevelMVarPure st
        mkFreshExprMVarPure ctx s1 (Expr.mkSort u)
    let (mv, st2) := mkFreshExprMVarPure ctx st1 ty
    .ok mv st2
  else if kind == SyntaxKind.propTerm then
    ensureHasTypePure ctx st fuel stx Expr.mkProp expectedType?
  else if kind == SyntaxKind.typeTerm then
    let argNode := args.getD 1 .missing
    let lvlRes : ElabRes Ix.Level :=
      if Syntax.isNone argNode || Syntax.isMissing argNode then .ok Level.mkZero st
      else if Syntax.isOfKind argNode SyntaxKind.nullKind then
        match Syntax.getOptional? argNode with
        | some lStx =>
          if Syntax.getId lStx == Name.simple (str% "_") then
            let (u, st1) := mkFreshTypeStarLevelMVarPure st
            .ok u st1
          else elabLevelPure ctx fuel st lStx
        | none      => .ok Level.mkZero st
      else if Syntax.getId argNode == Name.simple (str% "_") then
        let (u, st1) := mkFreshTypeStarLevelMVarPure st
        .ok u st1
      else elabLevelPure ctx fuel st argNode
    match lvlRes with
    | .error e => .error e
    | .ok lvl st1 => ensureHasTypePure ctx st1 fuel stx (Expr.mkSort (Level.mkSucc lvl)) expectedType?
  else if kind == SyntaxKind.sortTerm then
    let optNode := args.getD 1 .missing
    let lvlRes : ElabRes Ix.Level := match Syntax.getOptional? optNode with
      | some lStx =>
        if Syntax.getId lStx == Name.simple (str% "_") then
          let (u, st1) := mkFreshTypeStarLevelMVarPure st
          .ok u st1
        else elabLevelPure ctx fuel st lStx
      | none      => .ok Level.mkZero st
    match lvlRes with
    | .error e => .error e
    | .ok lvl st1 => ensureHasTypePure ctx st1 fuel stx (Expr.mkSort lvl) expectedType?
  else if kind == SyntaxKind.numLit then
    let numStr := Syntax.getAtomVal (args.getD 0 .missing)
    let rawLit := Expr.mkNatLit ((parseNatLiteral numStr).getD 0)
    let ofNatName := Name.mkStr2 (str% "OfNat") (str% "ofNat")
    let instOfNatNatName := Name.simple (str% "instOfNatNat")
    let natConst := Expr.mkConst (Name.simple (str% "Nat")) #[]
    let litExpr :=
      if st.env.contains ofNatName && st.env.contains instOfNatNatName then
        let instExpr := Expr.mkApp (Expr.mkConst instOfNatNatName #[]) rawLit
        Expr.mkAppN (Expr.mkConst ofNatName #[Level.mkZero]) #[natConst, rawLit, instExpr]
      else rawLit
    ensureHasKnownTypePure ctx st fuel stx litExpr natConst expectedType?
  else if kind == SyntaxKind.strLit then
    let strVal := Syntax.getAtomVal (args.getD 0 .missing)
    ensureHasTypePure ctx st fuel stx (Expr.mkStrLit strVal) expectedType?
  else if kind == SyntaxKind.charLit then
    let chStr := Syntax.getAtomVal (args.getD 0 .missing)
    let code := match decodeUtf8Codepoints (Sym.ofString chStr) with
      | c :: _ => c
      | []     => 0
    let charOfNat := Name.mkStr2 (str% "Char") (str% "ofNat")
    let res :=
      if st.env.contains charOfNat then Expr.mkApp (Expr.mkConst charOfNat #[]) (Expr.mkNatLit code)
      else Expr.mkNatLit code
    ensureHasTypePure ctx st fuel stx res expectedType?
  else if kind == SyntaxKind.hashRef then
    let hexStr := Syntax.getAtomVal (args.getD 0 .missing)
    match parseHexAddress hexStr with
    | none => errPure ctx (str% "invalid 64-hex-char content address") (some stx)
    | some addr =>
      match findConstByAddr? st.env addr st.env.constOrder with
      | some nm =>
        match mkConstWithFreshMVarLevelsPure ctx st nm with
        | .error e => .error e
        | .ok (e, _) st1 => ensureHasTypePure ctx st1 fuel stx e expectedType?
      | none => errPure ctx (str% "unresolved content address") (some stx)
  else
    let isAt := Syntax.getAtomVal (args.getD 0 .missing) == (str% "@")
    let idStx := if isAt then args.getD 1 .missing else args.getD 0 .missing
    let univsNode := if isAt then args.getD 2 .missing else args.getD 1 .missing
    let lvlsRes : ElabRes (Option (Array Ix.Level)) :=
      if Syntax.isNone univsNode then .ok none st
      else
        match elabLevelListPure ctx fuel st (Syntax.getArgs univsNode).toList [] with
        | .error e => .error e
        | .ok ls st1 => .ok (some ls) st1
    match lvlsRes with
    | .error e => .error e
    | .ok explicitLvls? st1 =>
      match elabIdentWithLevelsAndTypePure ctx st1 fuel idStx explicitLvls? with
      | .error e => .error e
      | .ok (e, _) st2 =>
        if isAt then
          match expectedType? with
          | none => .ok e st2
          | some expTy =>
            match inferTypePure ctx st2 fuel e with
            | .error err => .error err
            | .ok actTy st3 =>
              let (ok, st4) := isDefEqPure ctx st3 fuel actTy expTy
              if !ok then errPure ctx (str% "type mismatch on @-explicit term") (some stx)
              else .ok (instantiateMVarsPure st4.mctx 16 e) st4
        else ensureHasTypePure ctx st2 fuel stx e expectedType?

def elabTermBinderOrAscGo (elabRec : ElabTermRec) (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (kind : Ix.Name) (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  if kind == SyntaxKind.typeAscription then
    let termStx := args.getD 1 .missing
    let tyStx   := args.getD 4 .missing
    match elabRec ctx st tyStx none with
    | .error e => .error e
    | .ok ascTy st1 =>
      match ensureSortPure ctx st1 32 ascTy with
      | .error e => .error e
      | .ok _ st2 =>
        match elabRec ctx st2 termStx (some ascTy) with
        | .error e => .error e
        | .ok e st3 => ensureHasTypePure ctx st3 fuel stx e expectedType?
  else if kind == SyntaxKind.arrowTerm then
    let domStx    := args.getD 0 .missing
    let vPrefNode := args.getD 2 .missing
    let codStx    := args.getD 3 .missing
    let isExpProp : Bool := match expectedType? with
      | some (.sort (.zero _) _) => true
      | _ => false
    match elabRec ctx st domStx none with
    | .error e => .error e
    | .ok domTy st1 =>
      match ensureSortIfNotForallPure ctx st1 32 domTy with
      | .error e => .error e
      | .ok _ st2 =>
        let retContract := (decodeContractPrefix vPrefNode).toValueContract
        let (fvId, _, ctx1, st3) := pushLocalDeclPure ctx st2 Name.mkAnon domTy .default default none none false
        match elabRec ctx1 st3 codStx (if isExpProp then some Expr.mkProp else none) with
        | .error e => .error e
        | .ok cTy st4 =>
          let sortOk : ElabRes Unit :=
            if !isExpProp then ensureSortIfNotForallPure ctx1 st4 32 cTy else .ok () st4
          match sortOk with
          | .error e => .error e
          | .ok _ st5 =>
            let codTy := abstractFVar fvId cTy
            let arrowExpr := Expr.mkForallContract Name.mkAnon domTy codTy .default default retContract
            if isExpProp then .ok (instantiateMVarsPure st5.mctx 16 arrowExpr) st5
            else ensureHasTypePure ctx st5 fuel stx arrowExpr expectedType?
  else if kind == SyntaxKind.forallTerm then
    let isKw := match args[0]? with
      | some (.atom _ kw) => Sym.beq kw (s% "forall") || Sym.beq kw (s% "∀")
      | _ => false
    let bindersNode := if isKw then args.getD 1 .missing else args.getD 0 .missing
    let vPrefNode   := if isKw then args.getD 3 .missing else args.getD 2 .missing
    let bodyStx     := if isKw then args.getD 4 .missing else args.getD 3 .missing
    let retContract := (decodeContractPrefix vPrefNode).toValueContract
    let isExpProp : Bool := match expectedType? with
      | some (.sort (.zero _) _) => true
      | _ => false
    let groups := decodeBinderNodesLoop (Syntax.getArgs bindersNode).toList []
    match elabBindersGo elabRec fuel ctx st (flattenBinderGroups groups) [] with
    | .error e => .error e
    | .ok (fvars, ctx1) st1 =>
      match elabRec ctx1 st1 bodyStx (if isExpProp then some Expr.mkProp else none) with
      | .error e => .error e
      | .ok bodyTy st2 =>
        let sortOk : ElabRes Unit :=
          if !isExpProp then ensureSortIfNotForallPure ctx1 st2 32 bodyTy else .ok () st2
        match sortOk with
        | .error e => .error e
        | .ok _ st3 =>
          let piExpr := mkForallFVarsPure ctx1 fvars bodyTy retContract
          if isExpProp then .ok (instantiateMVarsPure st3.mctx 16 piExpr) st3
          else ensureHasTypePure ctx st3 fuel stx piExpr expectedType?
  else
    let bindersNode := args.getD 1 .missing
    let bodyStx     := args.getD 3 .missing
    let groups := decodeBinderNodesLoop (Syntax.getArgs bindersNode).toList []
    match elabFunItemsGo elabRec fuel ctx st bodyStx (flattenBinderGroups groups) expectedType? #[] with
    | .error e => .error e
    | .ok lamExpr st1 => ensureHasTypePure ctx st1 fuel stx lamExpr expectedType?

def elabTermSugarOrTacGo (elabRec : ElabTermRec) (fuel : Nat) (ctx : ElabContext) (st : ElabState)
    (kind : Ix.Name) (stx : Stx) (args : Stx) (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  if kind == SyntaxKind.projTerm then
    let baseStx  := args.getD 0 .missing
    let fieldStx := args.getD 2 .missing
    match elabRec ctx st baseStx none with
    | .error e => .error e
    | .ok baseExpr st1 =>
      match elabProjOnExprPure ctx st1 fuel baseExpr fieldStx with
      | .error e => .error e
      | .ok projExpr st2 => ensureHasTypePure ctx st2 fuel stx projExpr expectedType?
  else if kind == SyntaxKind.unaryOpTerm then
    let opSym := Syntax.getAtomVal (args.getD 0 .missing)
    let argStx := args.getD 1 .missing
    let fnName :=
      if opSym == (str% "¬") then Name.simple (str% "Not")
      else if opSym == (str% "!") then Name.mkStr2 (str% "Bool") (str% "not")
      else Name.mkStr2 (str% "Neg") (str% "neg")
    let appStx := Syntax.mkNode SyntaxKind.appTerm #[Syntax.mkSimpleIdent fnName, argStx]
    elabRec ctx st appStx expectedType?
  else if kind == SyntaxKind.tupleTerm then
    if args.size == 2 then
      let unitCtor :=
        if st.env.contains (Name.mkStr2 (str% "Unit") (str% "unit")) then Name.mkStr2 (str% "Unit") (str% "unit")
        else Name.mkStr2 (str% "PUnit") (str% "unit")
      match mkConstWithFreshMVarLevelsPure ctx st unitCtor with
      | .error e => .error e
      | .ok (e, _) st1 => ensureHasTypePure ctx st1 fuel stx e expectedType?
    else
      let first := args.getD 1 .missing
      let rest := (Syntax.getArgs (args.getD 3 .missing)).toList
      elabRec ctx st (buildTuplePairsStx (first :: rest)) expectedType?
  else if kind == SyntaxKind.listLit then
    let elems := (Syntax.getArgs (args.getD 1 .missing)).toList
    elabRec ctx st (buildListLitStx elems) expectedType?
  else
    let tacSeq := args.getD 1 .missing
    let (goalTy, st1) := match expectedType? with
      | some t => (t, st)
      | none   =>
        let (u, s1) := mkFreshLevelMVarPure st
        mkFreshExprMVarPure ctx s1 (Expr.mkSort u)
    let (rootGoal, st2) := mkFreshExprMVarPure ctx st1 goalTy (Name.simple (str% "goal"))
    let rootGoalId := match rootGoal with
      | .mvar id _ => id
      | _          => Name.mkAnon
    let tk := Syntax.getKind tacSeq
    let tacRes : ElabRes Unit :=
      if tk == SyntaxKind.tacticSeq || tk == SyntaxKind.nullKind then
        runCoreTacListGo elabRec fuel ctx st2 rootGoalId (Syntax.getArgs tacSeq).toList
      else
        runCoreTacStepGo elabRec fuel ctx st2 tacSeq rootGoalId
    match tacRes with
    | .error e => .error e
    | .ok _ st3 =>
      let solved := instantiateMVarsPure st3.mctx 32 rootGoal
      if !st3.mctx.isExprAssigned rootGoalId || hasExprMVar solved then
        errPure ctx (str% "unsolved tactic goals") (some stx)
      else
        ensureHasTypePure ctx st3 fuel stx solved expectedType?

-- Structural-`Nat` bidirectional core term elaborator (zero `IxElabM`, split for narrow Aiur chips).
def elabTermCoreGo :
    Nat → ElabTermRec
  | 0 => fun ctx _ stx _ => errPure ctx (str% "elaborator fuel exhausted in term") (some stx)
  | fuel + 1 => fun ctx st stx0 expectedType? =>
    let elabRec : ElabTermRec := elabTermCoreGo fuel
    let stx := expandMacroPureSt st 16 stx0
    withRefPure ctx stx0 <|
      match stx with
      | .missing | .snil | .scons .. =>
        errPure ctx (str% "missing syntax node in term")
      | .ident .. =>
        match elabIdentWithLevelsAndTypePure ctx st fuel stx none with
        | .error e => .error e
        | .ok (e, eTy) st1 => ensureHasKnownTypePure ctx st1 fuel stx e eTy expectedType?
      | .atom _ valSym =>
        let val := Sym.toString valSym
        if val == (str% "true") || val == (str% "false") then
          let boolCtor := Name.mkStr2 (str% "Bool") val
          let targetName := if st.env.contains boolCtor then boolCtor else Name.simple val
          match mkConstWithFreshMVarLevelsPure ctx st targetName with
          | .error e => .error e
          | .ok (e, _) st1 => ensureHasTypePure ctx st1 fuel stx e expectedType?
        else errPure ctx (str% "unexpected atom in term") (some stx)
      | .node _ kindF args =>
        let kind := FName.toIxName kindF
        if kind == SyntaxKind.holeTerm || kind == SyntaxKind.propTerm ||
           kind == SyntaxKind.typeTerm || kind == SyntaxKind.sortTerm ||
           kind == SyntaxKind.numLit || kind == SyntaxKind.strLit ||
           kind == SyntaxKind.charLit || kind == SyntaxKind.hashRef ||
           kind == SyntaxKind.explicitTerm then
          elabTermSortOrLitPure fuel ctx st kind stx args expectedType?
        else if kind == SyntaxKind.typeAscription || kind == SyntaxKind.arrowTerm ||
                kind == SyntaxKind.forallTerm || kind == SyntaxKind.funTerm then
          elabTermBinderOrAscGo elabRec fuel ctx st kind stx args expectedType?
        else if kind == SyntaxKind.letTerm || kind == SyntaxKind.letBorrowTerm then
          elabTermLetGo elabRec fuel ctx st kind stx args expectedType?
        else if kind == SyntaxKind.letRecTerm then
          elabTermLetRecGo elabRec fuel ctx st stx args expectedType?
        else if kind == SyntaxKind.haveTerm then
          elabTermHaveGo elabRec fuel ctx st stx args expectedType?
        else if kind == SyntaxKind.binOpTerm then
          elabTermBinOpGo elabRec fuel ctx st stx args expectedType?
        else if kind == SyntaxKind.anonCtor then
          elabTermAnonCtorGo elabRec fuel ctx st stx args expectedType?
        else if kind == SyntaxKind.structInst then
          elabTermStructInstGo elabRec fuel ctx st stx args expectedType?
        else if kind == SyntaxKind.ifTerm then
          elabTermIfGo elabRec fuel ctx st stx args expectedType?
        else if kind == SyntaxKind.matchTerm then
          elabTermMatchGo elabRec fuel ctx st stx args expectedType?
        else if kind == SyntaxKind.appTerm then
          elabTermAppGo elabRec fuel ctx st stx expectedType?
        else if kind == SyntaxKind.projTerm || kind == SyntaxKind.unaryOpTerm ||
                kind == SyntaxKind.tupleTerm || kind == SyntaxKind.listLit ||
                kind == SyntaxKind.byTactic then
          elabTermSugarOrTacGo elabRec fuel ctx st kind stx args expectedType?
        else
          errPure ctx (str% "unsupported syntax node in term") (some stx)

@[inline] def elabTermCoreDirect (ctx : ElabContext) (st : ElabState) (fuel : Nat) (stx : Stx)
    (expectedType? : Option Ix.Expr) : ElabRes Ix.Expr :=
  elabTermCoreGo fuel ctx st stx expectedType?

/-! ## Section 5: First-Order Module & SCC Elaborator (`elabModuleSyntaxCorePure`) -/

def elabBinderGroupsCorePure (ctx : ElabContext) (st : ElabState) (fuel : Nat)
    (groups : List ParsedBinderGroup) : ElabRes (Array Ix.Name × ElabContext) :=
  let rec go (c0 : ElabContext) (s0 : ElabState) :
      List FlatBinderItem → List Ix.Name → ElabRes (Array Ix.Name × ElabContext)
    | [], revFVs => .ok (Array.mk revFVs.reverse, c0) s0
    | item :: rest, revFVs =>
      let domRes : ElabRes Ix.Expr := match item.typeStx? with
        | some tyStx =>
          match elabTermCoreDirect c0 s0 fuel tyStx none with
          | .error e => .error e
          | .ok ty s1 =>
            match ensureSortPure c0 s1 32 ty with
            | .error e => .error e
            | .ok _ s2 => .ok ty s2
        | none =>
          let (u, s1) := mkFreshTypeStarLevelMVarPure s0
          let (mv, s2) := mkFreshUntypedBinderMVarPure c0 s1 (Expr.mkSort u) item.name
          .ok mv s2
      match domRes with
      | .error e => .error e
      | .ok domTy s' =>
        let (fvId, _, c', s'') := pushLocalDeclPure c0 s' item.name domTy item.binderInfo item.contract none none false
        go c' s'' rest (fvId :: revFVs)
  go ctx st (flattenBinderGroups groups) []

def elabInductiveHeaderCorePure (ctx : ElabContext) (st : ElabState) (decl : ModuleDecl) (fuel : Nat) :
    ElabRes (Nat × Nat × Array Ix.Name × Ix.Expr) :=
  let st0 : ElabState := match st with
    | ⟨env, _, nextIdx, _, _⟩ => ⟨env, {}, nextIdx, [], #[]⟩
  let cmd := decl.stx
  let k := Syntax.getKind cmd
  let bindersNode := Syntax.getArg cmd 4
  let optTypeNode :=
    if k == SyntaxKind.inductiveDecl then Syntax.getArg cmd 6
    else Syntax.getArg cmd 7
  let rawVarGroups := decodeBinderNodesLoop decl.scope.varBinders.toList []
  let paramGroups := decodeBinderNodesLoop (Syntax.getArgs bindersNode).toList []
  let bodyStxs : List Stx :=
    if k == SyntaxKind.inductiveDecl then [optTypeNode, Syntax.getArg cmd 7]
    else [Syntax.getArg cmd 5, optTypeNode, Syntax.getArg cmd 9]
  let varGroups := filterUsedVarGroups rawVarGroups paramGroups bodyStxs
  let autoGroups := collectAutoImplicitGroups decl.scope ctx.modIdx st0.env varGroups paramGroups optTypeNode
  let allGroups := varGroups ++ autoGroups ++ paramGroups
  let ctx1 : ElabContext := { ctx with
    lctx := LocalContext.empty
    scope := decl.scope
    currDecl? := some decl.fullName
    univParams := decl.univParams }
  match elabBinderGroupsCorePure ctx1 st0 fuel allGroups with
  | .error e => .error e
  | .ok (paramFVars, ctx2) st1 =>
    let resTyRes : ElabRes Ix.Expr :=
      if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then
        .ok (Expr.mkSort (Level.mkSucc Level.mkZero)) st1
      else
        match elabTermCoreDirect ctx2 st1 fuel optTypeNode none with
        | .error e => .error e
        | .ok t st2 =>
          match ensureSortPure ctx2 st2 32 t with
          | .error e => .error e
          | .ok _ st3 => .ok (instantiateMVarsPure st3.mctx 32 t) st3
    match resTyRes with
    | .error e => .error e
    | .ok resultTy st2 =>
      let nIndices := countForalls 64 resultTy
      let fullType0 := instantiateMVarsPure st2.mctx 256 (mkForallFVarsPure ctx2 paramFVars resultTy)
      let (fullType, st2') := promoteTypeStarLevelMVarsPure (decl.univParams ++ decl.scope.levelNames) st2 fullType0 (!decl.scope.levelNames.isEmpty || !decl.scope.varBinders.isEmpty)
      if hasExprLevelMVar fullType then
        errPure ctx2 (leftoverLevelMVarMsg (str% "type of the inductive declaration")) (some decl.stx)
      else
      let usedLvls := collectStxListAllowedIdents decl.scope.levelNames bodyStxs
        (collectUsedLevelParamsExpr fullType NameSet.empty)
      let usedScopeLvls := filterUsedScopeLevelNames usedLvls decl.scope.levelNames
      let lvlParams := Array.mk (dedupNamesAcc [] (decl.univParams ++ usedScopeLvls ++ st2'.autoBoundUnivs))
      .ok (paramFVars.size, nIndices, lvlParams, fullType) st2'

def elabOneConstructorCorePure (ctx : ElabContext) (st : ElabState) (decl : ModuleDecl)
    (lvlParams : Array Ix.Name) (indType : Ix.Expr) (paramGroups : List ParsedBinderGroup)
    (ctorStx : Stx) (cidx : Nat) (fuel : Nat) :
    ElabRes (Ix.ConstructorVal × Array Ixon.BinderContract × Ixon.ValueContract) :=
  let shortId := Syntax.getId (Syntax.getArg ctorStx 1)
  let fullCtorName := Name.append decl.fullName shortId
  let cBindersNode := Syntax.getArg ctorStx 2
  let cVPrefNode   := Syntax.getArg ctorStx 3
  let cOptTypeNode := Syntax.getArg ctorStx 4
  let retContract  := (decodeContractPrefix cVPrefNode).toValueContract
  let cGroups      := decodeBinderNodesLoop (Syntax.getArgs cBindersNode).toList []
  let implicitParamGroups := mkImplicitBinderGroups paramGroups
  let ctx1 : ElabContext := { ctx with
    lctx := LocalContext.empty
    scope := decl.scope
    currDecl? := some fullCtorName
    univParams := lvlParams.toList }
  match elabBinderGroupsCorePure ctx1 st fuel implicitParamGroups with
  | .error e => .error e
  | .ok (paramFVars, ctx2) st1a =>
    let st1 := unifyParamFVarsWithIndTypePure ctx2 st1a fuel indType paramFVars.toList
    match elabBinderGroupsCorePure ctx2 st1 fuel cGroups with
    | .error e => .error e
    | .ok (fieldFVars, ctx3) st2 =>
      let indUnivs := mkParamLevelsLoop lvlParams.toList []
      let paramExprs := mkFVarExprsLoop paramFVars.toList []
      let defaultRet := Expr.mkAppN (Expr.mkConst decl.fullName indUnivs) paramExprs
      let retRes : ElabRes (Ix.Expr × Nat) :=
        if Syntax.isNone cOptTypeNode || Syntax.isMissing cOptTypeNode then
          .ok (defaultRet, 0) st2
        else
          match elabTermCoreDirect ctx3 st2 fuel cOptTypeNode none with
          | .error e => .error e
          | .ok t st3 =>
            match ensureSortPure ctx3 st3 32 t with
            | .error e => .error e
            | .ok _ st4 =>
              let tInst := instantiateMVarsPure st4.mctx 32 t
              .ok (tInst, countForalls 64 tInst) st4
      match retRes with
      | .error e => .error e
      | .ok (targetRet, extraFields) st3 =>
        let allFVars := paramFVars ++ fieldFVars
        let fullCtorTy := instantiateMVarsPure st3.mctx 32 (mkForallFVarsPure ctx3 allFVars targetRet retContract)
        if hasExprLevelMVar fullCtorTy then
          errPure ctx3 (leftoverLevelMVarMsg (str% "constructor type")) (some ctorStx)
        else if hasExprMVar fullCtorTy then
          errPure ctx3 (str% "unsolved metavariables in constructor type") (some ctorStx)
        else
          let numFields := fieldFVars.size + extraFields
          if !checkCtorReturnType decl.fullName paramFVars.size numFields fullCtorTy then
            errPure ctx3 (str% "constructor return type must target the inductive type being declared") (some ctorStx)
          else
          let (isUnsafe, _) := extractSafetyModifiers (Syntax.getArg decl.stx 0)
          if exprViolatesSafety st3.env isUnsafe false fullCtorTy then
            errPure ctx3 (str% "safe constructor cannot reference unsafe or partial declaration") (some ctorStx)
          else
          let bcs : Array Ixon.BinderContract := collectBinderContractsLoop ctx3.lctx allFVars.toList []
          let cval : Ix.ConstructorVal := {
            cnst := { name := fullCtorName, levelParams := lvlParams, type := fullCtorTy }
            induct := decl.fullName, cidx := cidx
            numParams := paramFVars.size, numFields := numFields
            isUnsafe := isUnsafe
          }
          .ok (cval, bcs, retContract) st3

def flattenStructFieldIds (bi : Lean.BinderInfo) (contract : Ixon.BinderContract)
    (tyNode : Stx) (defStx? : Option Stx) :
    List Stx → List (Ix.Name × Lean.BinderInfo × Ixon.BinderContract × Stx × Option Stx) →
    List (Ix.Name × Lean.BinderInfo × Ixon.BinderContract × Stx × Option Stx)
  | [], rev => rev
  | idStx :: rest, rev =>
    flattenStructFieldIds bi contract tyNode defStx? rest
      ((Syntax.getId idStx, bi, contract, tyNode, defStx?) :: rev)

def flattenStructFieldsLoop :
    List Stx → List (Ix.Name × Lean.BinderInfo × Ixon.BinderContract × Stx × Option Stx) →
    List (Ix.Name × Lean.BinderInfo × Ixon.BinderContract × Stx × Option Stx)
  | [], rev => rev.reverse
  | item :: rest, rev =>
    let firstAtom := Syntax.getAtomVal (Syntax.getArg item 0)
    let (isBrack, bi) : Bool × Lean.BinderInfo :=
      if firstAtom == (str% "(") then (true, .default)
      else if firstAtom == (str% "{") then (true, .implicit)
      else (false, .default)
    let bPrefNode := if isBrack then Syntax.getArg item 1 else Syntax.getArg item 0
    let idsNode   := if isBrack then Syntax.getArg item 2 else Syntax.getArg item 1
    let vPrefNode := if isBrack then Syntax.getArg item 4 else Syntax.getArg item 3
    let tyNode    := if isBrack then Syntax.getArg item 5 else Syntax.getArg item 4
    let optDef    := if isBrack then Syntax.getArg item 6 else Syntax.getArg item 5
    let defStx?   := match Syntax.getOptional? optDef with
      | some seq => some (Syntax.getArg seq 1)
      | none => none
    let contract  := (mergeParsedContracts (decodeContractPrefix bPrefNode) (decodeContractPrefix vPrefNode)).toBinderContract
    flattenStructFieldsLoop rest
      (flattenStructFieldIds bi contract tyNode defStx? (Syntax.getArgs idsNode).toList rev)

def collectParentNamesLoop :
    List (Ix.Name × Array Ix.Level × Array Ix.Expr × StructInfo) → List Ix.Name → Array Ix.Name
  | [], rev => Array.mk rev.reverse
  | (pn, _, _, _) :: rest, rev => collectParentNamesLoop rest (pn :: rev)

def buildParentCtorCallLoop (structName : Ix.Name) (fieldInfos : List StructFieldInfo)
    (selfExpr : Ix.Expr) : List StructFieldInfo → Ix.Expr → Ix.Expr
  | [], acc => acc
  | pf :: rest, acc =>
    let cIdx := match findStructFieldByName? pf.fieldName fieldInfos with
      | some cf => cf.fieldIdx
      | none => 0
    buildParentCtorCallLoop structName fieldInfos selfExpr rest
      (Expr.mkApp acc (Expr.mkProj structName cIdx selfExpr))

def elabStructureFieldsCorePure (ctx : ElabContext) (st : ElabState) (decl : ModuleDecl)
    (lvlParams : Array Ix.Name) (indType : Ix.Expr) (paramGroups : List ParsedBinderGroup)
    (ctorFullName : Ix.Name) (fieldsNode : Stx) (fuel : Nat) :
    ElabRes (Ix.ConstructorVal × StructInfo × Array Ixon.BinderContract × Array Ix.DefinitionVal) :=
  let implicitParamGroups := mkImplicitBinderGroups paramGroups
  let extendsNode := Syntax.getArg decl.stx 5
  let parentStxs := (Syntax.getArgs extendsNode).toList
  let fieldItems := (Syntax.getArgs fieldsNode).toList
  let ctx1 : ElabContext := { ctx with
    lctx := LocalContext.empty
    scope := decl.scope
    currDecl? := some ctorFullName
    univParams := lvlParams.toList }
  match elabBinderGroupsCorePure ctx1 st fuel implicitParamGroups with
  | .error e => .error e
  | .ok (paramFVars, ctx2) st1a =>
    let st1 := unifyParamFVarsWithIndTypePure ctx2 st1a fuel indType paramFVars.toList
    let flatFields := flattenStructFieldsLoop fieldItems []

    let rec elabParentFields (parentSubsts : List (Ix.Name × Ix.Expr)) (c0 : ElabContext) (s0 : ElabState) :
        List StructFieldInfo → Ix.Expr → Nat → Array Ix.Name → Array StructFieldInfo →
        ElabRes (Nat × Array Ix.Name × Array StructFieldInfo × ElabContext)
      | [], _, fIdx, fvars, fInfos => .ok (fIdx, fvars, fInfos, c0) s0
      | pf :: restPF, curPCtorTy, fIdx, fvars, fInfos =>
        let curW := whnfPure c0 s0 fuel curPCtorTy
        match stripMData curW with
        | .forallE _ fDom fBody _ _ =>
          match findStructFieldIdx? pf.fieldName 0 fInfos.toList with
          | some existingIdx =>
            let existingFvExpr := Expr.mkFVar (fvars.getD existingIdx Name.mkAnon)
            elabParentFields parentSubsts c0 s0 restPF (instantiate1 fBody existingFvExpr) fIdx fvars fInfos
          | none =>
            let fDomInst := replaceFVarsExpr parentSubsts (instantiateMVarsPure s0.mctx 32 fDom)
            let fInfo : StructFieldInfo := {
              fieldName := pf.fieldName, projFnName := Name.append decl.fullName pf.fieldName
              fieldIdx := fIdx, binderInfo := pf.binderInfo, contract := pf.contract, defaultVal := pf.defaultVal
              isSubobject := pf.isSubobject
            }
            let (fvId, fvExpr, c', s1) := pushLocalDeclPure c0 s0 pf.fieldName fDomInst pf.binderInfo pf.contract none none false
            elabParentFields parentSubsts c' s1 restPF (instantiate1 fBody fvExpr) (fIdx + 1) (fvars.push fvId) (fInfos.push fInfo)
        | _ => .ok (fIdx, fvars, fInfos, c0) s0

    let rec collectPFieldExprs (fInfos' : Array StructFieldInfo) (fvars' : Array Ix.Name) :
        List StructFieldInfo → List Ix.Expr → Array Ix.Expr
      | [], rev => Array.mk rev.reverse
      | pf :: rest, rev =>
        let e := match findStructFieldIdx? pf.fieldName 0 fInfos'.toList with
          | some idx => Expr.mkFVar (fvars'.getD idx Name.mkAnon)
          | none => Expr.mkProp
        collectPFieldExprs fInfos' fvars' rest (e :: rev)

    let rec mapReplaceArgs (ps : List (Ix.Name × Ix.Expr)) : List Ix.Expr → List Ix.Expr → Array Ix.Expr
      | [], rev => Array.mk rev.reverse
      | a :: rest, rev => mapReplaceArgs ps rest (replaceFVarsExpr ps a :: rev)

    let rec elabParentsLoop (c0 : ElabContext) (s0 : ElabState) :
        List Stx → Nat → Array Ix.Name → Array StructFieldInfo →
        Array (Ix.Name × Array Ix.Level × Array Ix.Expr × StructInfo) →
        List (Ix.Name × Ix.Expr) →
        ElabRes (Nat × Array Ix.Name × Array StructFieldInfo × Array (Ix.Name × Array Ix.Level × Array Ix.Expr × StructInfo) × List (Ix.Name × Ix.Expr) × ElabContext)
      | [], fIdx, fvars, fInfos, parentSpecs, parentSubsts => .ok (fIdx, fvars, fInfos, parentSpecs, parentSubsts, c0) s0
      | pStx :: restP, fIdx, fvars, fInfos, parentSpecs, parentSubsts =>
        match elabTermCoreDirect c0 s0 fuel pStx none with
        | .error e => .error e
        | .ok pTy s1 =>
          match ensureSortPure c0 s1 32 pTy with
          | .error e => .error e
          | .ok _ s2 =>
            let pTyW := whnfPure c0 s2 fuel (instantiateMVarsPure s2.mctx 32 pTy)
            let (pHead, pArgs) := getAppFnArgs pTyW
            match pHead with
            | .const pStructName pUnivs _ =>
              match s2.env.structTable.get? pStructName with
              | some pInfo =>
                match s2.env.find? pInfo.ctorName with
                | some (.ctorInfo pCval) =>
                  let pArgsClean := mapReplaceArgs parentSubsts pArgs.toList []
                  let pCtorInstTy := instForallParamsLoop pArgsClean.toList
                    (substExprLevelParams pCval.cnst.levelParams pUnivs pCval.cnst.type)
                  match elabParentFields parentSubsts c0 s2 pInfo.fields.toList pCtorInstTy fIdx fvars fInfos with
                  | .error e => .error e
                  | .ok (fIdx', fvars', fInfos', c') s3 =>
                    let pFieldExprs := collectPFieldExprs fInfos' fvars' pInfo.fields.toList []
                    let pVal := Expr.mkAppN (Expr.mkConst pInfo.ctorName pUnivs) (pArgsClean ++ pFieldExprs)
                    let pRetTy := Expr.mkAppN (Expr.mkConst pStructName pUnivs) pArgsClean
                    let basePName := (Name.conflictOrigName? pStructName).getD pStructName
                    let pShort := (Name.components basePName).getLastD (str% "Parent")
                    let toPName := Name.simple (Sym.toString (Sym.append (s% "to") (Sym.ofString pShort)))
                    let pBi : Lean.BinderInfo := if pInfo.isClass || s3.env.classSet.contains pStructName then .instImplicit else .default
                    let (toPFvId, _, c'', s4) := pushLocalDeclPure c' s3 toPName pRetTy pBi default (some pVal) (some .value) false
                    elabParentsLoop c'' s4 restP fIdx' fvars' fInfos'
                      (parentSpecs.push (pStructName, pUnivs, pArgsClean, pInfo))
                      ((toPFvId, pVal) :: parentSubsts)
                | _ => errPure c0 (str% "missing constructor for parent structure") (some pStx)
              | none => errPure c0 (str% "parent in 'extends' is not a structure or class") (some pStx)
            | _ => errPure c0 (str% "parent in 'extends' must be a structure or class application") (some pStx)

    let rec elabFieldLoop (parentSubsts : List (Ix.Name × Ix.Expr)) (c0 : ElabContext) (s0 : ElabState) :
        List (Ix.Name × Lean.BinderInfo × Ixon.BinderContract × Stx × Option Stx) →
        Nat → Array Ix.Name → Array StructFieldInfo →
        ElabRes (Array Ix.Name × Array StructFieldInfo × ElabContext)
      | [], _, fvars, fInfos => .ok (fvars, fInfos, c0) s0
      | (fShort, bi, contract, tyStx, defStx?) :: rest, fIdx, fvars, fInfos =>
        match findStructFieldIdx? fShort 0 fInfos.toList with
        | some existingIdx =>
          let fInfos' := match defStx? with
            | some dStx =>
              if h : existingIdx < fInfos.size then
                fInfos.set existingIdx { fInfos[existingIdx] with defaultVal := some dStx }
              else fInfos
            | none => fInfos
          elabFieldLoop parentSubsts c0 s0 rest fIdx fvars fInfos'
        | none =>
          match elabTermCoreDirect c0 s0 fuel tyStx none with
          | .error e => .error e
          | .ok fTy s1 =>
            match ensureSortPure c0 s1 32 fTy with
            | .error e => .error e
            | .ok _ s2 =>
              let fTyInst := replaceFVarsExpr parentSubsts (instantiateMVarsPure s2.mctx 32 fTy)
              let fInfo : StructFieldInfo := {
                fieldName := fShort, projFnName := Name.append decl.fullName fShort
                fieldIdx := fIdx, binderInfo := bi, contract := contract, defaultVal := defStx?
              }
              let (fvId, _, c', s3) := pushLocalDeclPure c0 s2 fShort fTyInst bi contract none none false
              elabFieldLoop parentSubsts c' s3 rest (fIdx + 1) (fvars.push fvId) (fInfos.push fInfo)

    match elabParentsLoop ctx2 st1 parentStxs 0 #[] #[] #[] [] with
    | .error e => .error e
    | .ok (fIdx0, fvars0, fInfos0, parentSpecs, parentSubsts, ctxAfterParents) st2 =>
      match elabFieldLoop parentSubsts ctxAfterParents st2 flatFields fIdx0 fvars0 fInfos0 with
      | .error e => .error e
      | .ok (fieldFVars, fieldInfos, ctxAfterFields) st3 =>
        let indUnivs := mkParamLevelsLoop lvlParams.toList []
        let paramExprs := mkFVarExprsLoop paramFVars.toList []
        let retTy := Expr.mkAppN (Expr.mkConst decl.fullName indUnivs) paramExprs
        let allFVars := paramFVars ++ fieldFVars
        let ctorTy0 := instantiateMVarsPure st3.mctx 256 (mkForallFVarsPure ctxAfterFields allFVars retTy)
        let (ctorTy, st3) := promoteTypeStarLevelMVarsPure lvlParams.toList st3 ctorTy0
        if hasExprLevelMVar ctorTy then
          errPure ctxAfterFields (leftoverLevelMVarMsg (str% "structure constructor type")) (some decl.stx)
        else if hasExprMVar ctorTy then
          errPure ctxAfterFields (str% "unsolved metavariables in structure constructor type") (some decl.stx)
        else
        let (isUnsafe, _) := extractSafetyModifiers (Syntax.getArg decl.stx 0)
        if exprViolatesSafety st3.env isUnsafe false ctorTy then
          errPure ctxAfterFields (str% "safe structure cannot reference unsafe or partial declaration") (some decl.stx)
        else
        let tpSafety : Lean.DefinitionSafety := if isUnsafe then .unsafe else .safe
        let bcs : Array Ixon.BinderContract := collectBinderContractsLoop ctxAfterFields.lctx allFVars.toList []
        let cval : Ix.ConstructorVal := {
          cnst := { name := ctorFullName, levelParams := lvlParams, type := ctorTy }
          induct := decl.fullName, cidx := 0
          numParams := paramFVars.size, numFields := fieldFVars.size
          isUnsafe := isUnsafe
        }
        let sInfo : StructInfo := {
          structName := decl.fullName, ctorName := ctorFullName
          numParams := paramFVars.size, fields := fieldInfos
          parents := collectParentNamesLoop parentSpecs.toList []
          isClass := decl.kind == .cls
        }
        let selfBi : Lean.BinderInfo := if decl.kind == .cls then .instImplicit else .default
        let fieldInfoList := fieldInfos.toList
        let rec buildToParentDefs (s0 : ElabState) :
            List (Ix.Name × Array Ix.Level × Array Ix.Expr × StructInfo) →
            List Ix.DefinitionVal → Array Ix.DefinitionVal × ElabState
          | [], revOut => (Array.mk revOut.reverse, s0)
          | (pName, pUnivs, pArgs, pInfo) :: restPS, revOut =>
            let basePName := (Name.conflictOrigName? pName).getD pName
            let pShort := (Name.components basePName).getLastD (str% "")
            let toParentName := Name.mkStr decl.fullName (Sym.toString (Sym.append (s% "to") (Sym.ofString pShort)))
            let pRetTy := Expr.mkAppN (Expr.mkConst pName pUnivs) pArgs
            let (selfFvId, selfExpr, ctxSelf, s1) := pushLocalDeclPure ctxAfterFields s0 (Name.simple (str% "self")) retTy selfBi default none none false
            let ctorCall := buildParentCtorCallLoop decl.fullName fieldInfoList selfExpr pInfo.fields.toList
              (Expr.mkAppN (Expr.mkConst pInfo.ctorName pUnivs) pArgs)
            -- Level metavariables left here are rejected below (`defsHaveLevelMVarLoop`).
            let tpTy := instantiateMVarsPure s1.mctx 32 (mkForallFVarsPure ctxSelf (paramFVars.push selfFvId) pRetTy)
            let tpVal := instantiateMVarsPure s1.mctx 32 (mkLambdaFVarsPure ctxSelf (paramFVars.push selfFvId) ctorCall)
            let tpDef : Ix.DefinitionVal := {
              cnst := { name := toParentName, levelParams := lvlParams, type := tpTy }
              value := tpVal, hints := .abbrev, safety := tpSafety, all := #[toParentName]
            }
            buildToParentDefs s1 restPS (tpDef :: revOut)
        let (toParentDefs, st4) := buildToParentDefs st3 parentSpecs.toList []
        if defsHaveLevelMVarLoop toParentDefs.toList then
          errPure ctxAfterFields (leftoverLevelMVarMsg (str% "parent projection")) (some decl.stx)
        else
        .ok (cval, sInfo, bcs, toParentDefs) st4

def extractIdsLoop : List Stx → List Ix.Name → List Ix.Name
  | [], rev => rev.reverse
  | a :: rest, rev => extractIdsLoop rest (Syntax.getId a :: rev)

def mkImplicitAuxDeclsLoop : List AuxLocalDecl → List AuxLocalDecl → Array AuxLocalDecl
  | [], rev => Array.mk rev.reverse
  | d :: rest, rev => mkImplicitAuxDeclsLoop rest ({ d with binderInfo := .implicit } :: rev)

def elabDerivingHandlersCorePure (ctx : ElabContext) (st : ElabState)
    (decl : ModuleDecl) (ival : Ix.InductiveVal) (fuel : Nat) : ElabRes Unit :=
  let cmd := decl.stx
  let k := Syntax.getKind cmd
  let derivNode :=
    if k == SyntaxKind.inductiveDecl then Syntax.getArg cmd 8
    else Syntax.getArg cmd 10
  let derivIds := extractIdsLoop (Syntax.getArgs derivNode).toList []
  if derivIds.isEmpty then .ok () st
  else
    let shortDecl := (Name.components decl.fullName).getLastD (str% "")
    let indUnivs := mkParamLevelsLoop ival.cnst.levelParams.toList []
    let (paramFVars, paramDecls, _) := openForallTelescope ival.numParams ival.cnst.type (str% "dp") 0 #[] #[]
    let indApplied := Expr.mkAppN (Expr.mkConst decl.fullName indUnivs) paramFVars
    let paramImpDecls := mkImplicitAuxDeclsLoop paramDecls.toList []

    let rec collectParamInstDecls (clsStr pfxStr bdrPfx : String) :
        List AuxLocalDecl → Nat → List AuxLocalDecl → Array AuxLocalDecl
      | [], _, revAcc => Array.mk revAcc.reverse
      | pDecl :: rest, pIdx, revAcc =>
        let (pSortHead, _) := getAppFnArgs pDecl.domain
        match pSortHead with
        | .sort u _ =>
          let uPred := match u with | .succ p _ => p | _ => Level.mkZero
          let (iFvId, _) := mkAuxFVar pfxStr pIdx
          let iDom := Expr.mkApp (Expr.mkConst (Name.simple clsStr) #[uPred]) (paramFVars.getD pIdx indApplied)
          let d : AuxLocalDecl := { fvarId := iFvId, binderName := Name.mkNat (Name.simple bdrPfx) pIdx, domain := iDom, binderInfo := .instImplicit }
          collectParamInstDecls clsStr pfxStr bdrPfx rest (pIdx + 1) (d :: revAcc)
        | _ => collectParamInstDecls clsStr pfxStr bdrPfx rest (pIdx + 1) revAcc

    let rec fillInhFields (c0 : ElabContext) (s0 : ElabState) : Nat → Ix.Expr → Ix.Expr → ElabRes Ix.Expr
      | 0, curFn, _ => .ok curFn s0
      | rem + 1, curFn, curTy =>
        let curW := whnfPure c0 s0 fuel curTy
        match stripMData curW with
        | .forallE _ fDom fBody _ _ =>
          match elabTermCoreDirect c0 s0 fuel (Syntax.mkSimpleIdent (Name.simple (str% "default"))) (some fDom) with
          | .error e => .error e
          | .ok defTerm s1 => fillInhFields c0 s1 rem (Expr.mkApp curFn defTerm) (instantiate1 fBody defTerm)
        | _ => fillInhFields c0 s0 rem curFn curTy

    let rec buildBeqFieldConj (c0 : ElabContext) (s0 : ElabState)
        (aFieldFVars bFieldFVars : Array Ix.Expr)
        (aFieldDecls : Array AuxLocalDecl) (aDecl : AuxLocalDecl) (trueConst : Ix.Expr) :
        Nat → Nat → Option Ix.Expr → Ix.Expr × ElabState
      | 0, _, eqConj => (instantiateMVarsPure s0.mctx 32 (eqConj.getD trueConst), s0)
      | rem + 1, fIdx, eqConj =>
        let lhsF := aFieldFVars.getD fIdx trueConst
        let rhsF := bFieldFVars.getD fIdx trueConst
        let fDom := (aFieldDecls.getD fIdx aDecl).domain
        let beqGoal := Expr.mkApp (Expr.mkConst (Name.simple (str% "BEq")) #[Level.mkZero]) fDom
        let (instExpr, s1) := match synthInstancePure c0 8 s0 beqGoal with
          | (some ie, s') => (ie, s')
          | (none, s')    => (Expr.mkConst (Name.simple (str% "instBEqNat")) #[], s')
        let fEq := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "BEq") (str% "beq")) #[Level.mkZero]) #[fDom, instExpr, lhsF, rhsF]
        let eqConj' := match eqConj with
          | none      => some fEq
          | some prev => some (Expr.mkAppN (Expr.mkConst (Name.simple (str% "and")) #[]) #[prev, fEq])
        buildBeqFieldConj c0 s1 aFieldFVars bFieldFVars aFieldDecls aDecl trueConst rem (fIdx + 1) eqConj'

    let rec runDerivIds (s0 : ElabState) : List Ix.Name → ElabRes Unit
      | [] => .ok () s0
      | clsId :: restCls =>
        if clsId == Name.simple (str% "Inhabited") then
          match ival.ctors[0]? with
          | some ctorName =>
            match s0.env.find? ctorName with
            | some (.ctorInfo cval) =>
              let instDecls := collectParamInstDecls (str% "Inhabited") (str% "dinh") (str% "inst_") paramDecls.toList 0 []
              let allHdrDecls := paramImpDecls ++ instDecls
              let lctxHdr := addAuxDeclsToLctxLoop LocalContext.empty allHdrDecls.toList
              let ctorInstTy := instForallParamsLoop paramFVars.toList
                (substExprLevelParams cval.cnst.levelParams indUnivs cval.cnst.type)
              let ctxHdr : ElabContext := { ctx with lctx := lctxHdr, scope := decl.scope, univParams := ival.cnst.levelParams.toList }
              match fillInhFields ctxHdr s0 cval.numFields (Expr.mkAppN (Expr.mkConst ctorName indUnivs) paramFVars) ctorInstTy with
              | .error e => .error e
              | .ok curFn s1 =>
                let defaultVal := instantiateMVarsPure s1.mctx 32 curFn
                let inhZero := Level.mkZero
                let instRetTy := Expr.mkApp (Expr.mkConst (Name.simple (str% "Inhabited")) #[inhZero]) indApplied
                let instBody := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "Inhabited") (str% "mk")) #[inhZero]) #[indApplied, defaultVal]
                let instFullTy := closeForalls allHdrDecls instRetTy
                let instFullVal := closeLambdas allHdrDecls instBody
                if hasExprLevelMVar instFullTy || hasExprLevelMVar instFullVal then
                  errPure ctx (leftoverLevelMVarMsg (str% "derived Inhabited instance")) (some decl.stx)
                else
                let instName := Name.fromComponents ((Name.components decl.fullName).dropLast ++ [strAppendPure (str% "instInhabited") shortDecl])
                let env1 := (s1.env.addConst (.defnInfo {
                  cnst := { name := instName, levelParams := ival.cnst.levelParams, type := instFullTy }
                  value := instFullVal, hints := .abbrev, safety := .safe, all := #[instName]
                })).addInstance { instName := instName, className := Name.simple (str% "Inhabited") }
                runDerivIds (setEnvPure s1 env1) restCls
            | _ => runDerivIds s0 restCls
          | none => runDerivIds s0 restCls
        else if clsId == Name.simple (str% "BEq") || clsId == Name.simple (str% "DecidableEq") then
          let casesOnName := Name.mkStr decl.fullName (str% "casesOn")
          match s0.env.find? casesOnName with
          | some (.defnInfo casesOnDef) =>
            let instDecls := collectParamInstDecls (str% "BEq") (str% "dbeq") (str% "instBEq_") paramDecls.toList 0 []
            let (aFvId, aFvExpr) := mkAuxFVar (str% "dbeq_a") 0
            let (bFvId, bFvExpr) := mkAuxFVar (str% "dbeq_b") 1
            let aDecl : AuxLocalDecl := { fvarId := aFvId, binderName := Name.simple (str% "a"), domain := indApplied }
            let bDecl : AuxLocalDecl := { fvarId := bFvId, binderName := Name.simple (str% "b"), domain := indApplied }
            let allHdrDecls := paramImpDecls ++ instDecls
            let boolConst := Expr.mkConst (Name.simple (str% "Bool")) #[]
            let trueConst := Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "true")) #[]
            let falseConst := Expr.mkConst (Name.mkStr2 (str% "Bool") (str% "false")) #[]
            let casesOnUnivs :=
              if casesOnDef.cnst.levelParams.size == indUnivs.size + 1 then
                #[Level.mkSucc Level.mkZero] ++ indUnivs
              else indUnivs
            let motive := Expr.mkLam (Name.simple (str% "_")) indApplied boolConst .default
            let rec buildInner (sI : ElabState) (idxA : Nat) (cvalA : Ix.ConstructorVal)
                (aFieldFVars : Array Ix.Expr) (aFieldDecls : Array AuxLocalDecl) :
                List Ix.Name → Nat → List Ix.Expr → Array Ix.Expr × ElabState
              | [], _, revAcc => (Array.mk revAcc.reverse, sI)
              | ctorB :: restB, idxB, revAcc =>
                match sI.env.find? ctorB with
                | some (.ctorInfo cvalB) =>
                  let ctorBTy := instForallParamsLoop paramFVars.toList
                    (substExprLevelParams cvalB.cnst.levelParams indUnivs cvalB.cnst.type)
                  let (bFieldFVars, bFieldDecls, _) := openForallTelescope cvalB.numFields ctorBTy (str% "dfb") (idxB * 64) #[] #[]
                  let (innerM, sI') :=
                    if idxA != idxB then (closeLambdas bFieldDecls falseConst, sI)
                    else if cvalA.numFields == 0 then (closeLambdas bFieldDecls trueConst, sI)
                    else
                      let branchDecls := allHdrDecls ++ #[aDecl, bDecl] ++ aFieldDecls ++ bFieldDecls
                      let lctxBranch := addAuxDeclsToLctxLoop LocalContext.empty branchDecls.toList
                      let ctxBranch : ElabContext := { ctx with lctx := lctxBranch, scope := decl.scope, univParams := ival.cnst.levelParams.toList }
                      let (cmpExpr, sNext) := buildBeqFieldConj ctxBranch sI aFieldFVars bFieldFVars aFieldDecls aDecl trueConst cvalA.numFields 0 none
                      (closeLambdas bFieldDecls cmpExpr, sNext)
                  buildInner sI' idxA cvalA aFieldFVars aFieldDecls restB (idxB + 1) (innerM :: revAcc)
                | _ => buildInner sI idxA cvalA aFieldFVars aFieldDecls restB (idxB + 1) revAcc
            let rec buildOuter (sO : ElabState) : List Ix.Name → Nat → List Ix.Expr → Array Ix.Expr × ElabState
              | [], _, revAcc => (Array.mk revAcc.reverse, sO)
              | ctorA :: restA, idxA, revAcc =>
                match sO.env.find? ctorA with
                | some (.ctorInfo cvalA) =>
                  let ctorATy := instForallParamsLoop paramFVars.toList
                    (substExprLevelParams cvalA.cnst.levelParams indUnivs cvalA.cnst.type)
                  let (aFieldFVars, aFieldDecls, _) := openForallTelescope cvalA.numFields ctorATy (str% "dfa") (idxA * 64) #[] #[]
                  let (innerMinors, sO1) := buildInner sO idxA cvalA aFieldFVars aFieldDecls ival.ctors.toList 0 []
                  let innerCases := Expr.mkAppN (Expr.mkConst casesOnName casesOnUnivs)
                    (paramFVars ++ #[motive, bFvExpr] ++ innerMinors)
                  buildOuter sO1 restA (idxA + 1) (closeLambdas aFieldDecls innerCases :: revAcc)
                | _ => buildOuter sO restA (idxA + 1) revAcc
            let (outerMinors, s1) := buildOuter s0 ival.ctors.toList 0 []
            let outerCases := Expr.mkAppN (Expr.mkConst casesOnName casesOnUnivs)
              (paramFVars ++ #[motive, aFvExpr] ++ outerMinors)
            let beqLam := closeLambdas #[aDecl, bDecl] outerCases
            let beqZero := Level.mkZero
            let instRetTy := Expr.mkApp (Expr.mkConst (Name.simple (str% "BEq")) #[beqZero]) indApplied
            let instBody := Expr.mkAppN (Expr.mkConst (Name.mkStr2 (str% "BEq") (str% "mk")) #[beqZero]) #[indApplied, beqLam]
            let instFullTy := closeForalls allHdrDecls instRetTy
            let instFullVal := closeLambdas allHdrDecls instBody
            if hasExprLevelMVar instFullTy || hasExprLevelMVar instFullVal then
              errPure ctx (leftoverLevelMVarMsg (str% "derived BEq instance")) (some decl.stx)
            else
            let instName := Name.fromComponents ((Name.components decl.fullName).dropLast ++ [strAppendPure (str% "instBEq") shortDecl])
            let env1 := (s1.env.addConst (.defnInfo {
              cnst := { name := instName, levelParams := ival.cnst.levelParams, type := instFullTy }
              value := instFullVal, hints := .abbrev, safety := .safe, all := #[instName]
            })).addInstance { instName := instName, className := Name.simple (str% "BEq") }
            runDerivIds (setEnvPure s1 env1) restCls
          | _ => runDerivIds s0 restCls
        else runDerivIds s0 restCls
    runDerivIds st derivIds

def collectModuleDeclNamesArr : List ModuleDecl → List Ix.Name → Array Ix.Name
  | [], rev => Array.mk rev.reverse
  | d :: rest, rev => collectModuleDeclNamesArr rest (d.fullName :: rev)

def auxDeclsHaveRef (indNameSet : NameSet) : List AuxLocalDecl → Bool
  | [] => false
  | fd :: rest =>
    if !(collectRefsInSet indNameSet fd.domain).isEmpty then true
    else auxDeclsHaveRef indNameSet rest

def ctorsHaveRecRef (indNameSet : NameSet) : List Ix.ConstructorVal → Bool
  | [] => false
  | cv :: rest =>
    let (_, fieldDecls, _) := openForallTelescope (cv.numParams + cv.numFields) cv.cnst.type (str% "rc") 0 #[] #[]
    if auxDeclsHaveRef indNameSet (Stx.arraySlice fieldDecls cv.numParams fieldDecls.size).toList then true
    else ctorsHaveRecRef indNameSet rest

def collectCtorNamesLoop : List Ix.ConstructorVal → List Ix.Name → Array Ix.Name
  | [], rev => Array.mk rev.reverse
  | cv :: rest, rev => collectCtorNamesLoop rest (cv.cnst.name :: rev)

def collectProjFieldNamesLoop : List StructFieldInfo → List Ix.Name → Array Ix.Name
  | [], rev => Array.mk rev.reverse
  | fi :: rest, rev => collectProjFieldNamesLoop rest (fi.projFnName :: rev)

def addParentClassInstsLoop (env0 : IxElabEnv) : List Ix.Name → List Ix.DefinitionVal → IxElabEnv
  | pName :: restP, tpDef :: restD =>
    let env1 :=
      if env0.classSet.contains pName then
        env0.addInstance { instName := tpDef.cnst.name, className := pName }
      else env0
    addParentClassInstsLoop env1 restP restD
  | _, _ => env0

def elabInductiveSCCCorePure (ctx : ElabContext) (st : ElabState)
    (decls : Array ModuleDecl) (fuel : Nat := 128) : ElabRes Unit :=
  let allNames := collectModuleDeclNamesArr decls.toList []
  let rec elabHeadersLoop (s0 : ElabState) : List ModuleDecl →
      List (ModuleDecl × Nat × Nat × Array Ix.Name × Ix.Expr) →
      ElabRes (Array (ModuleDecl × Nat × Nat × Array Ix.Name × Ix.Expr))
    | [], revH => .ok (Array.mk revH.reverse) s0
    | decl :: rest, revH =>
      let (isUnsafe, isPartial) := extractSafetyModifiers (Syntax.getArg decl.stx 0)
      if isPartial then
        errPure ctx (str% "inductive/structure/class declaration cannot be 'partial'") (some decl.stx)
      else
      match elabInductiveHeaderCorePure ctx s0 decl fuel with
      | .error e => .error e
      | .ok (nParams, nIndices, lvlParams, indType) s1 =>
        if hasExprMVar indType then
          errPure ctx (str% "unsolved metavariables in inductive header type") (some decl.stx)
        else if exprViolatesSafety s1.env isUnsafe false indType then
          errPure ctx (str% "safe inductive cannot reference unsafe or partial declaration") (some decl.stx)
        else
        let tempIndVal : Ix.InductiveVal := {
          cnst := { name := decl.fullName, levelParams := lvlParams, type := indType }
          numParams := nParams, numIndices := nIndices, all := allNames
          ctors := Array.mk decl.ctorNames, numNested := 0
          isRec := false, isUnsafe := isUnsafe, isReflexive := false
        }
        elabHeadersLoop (setEnvPure s1 (s1.env.addConst (.inductInfo tempIndVal))) rest
          ((decl, nParams, nIndices, lvlParams, indType) :: revH)

  let indNameSet : NameSet := insertNameListSet NameSet.empty allNames.toList

  let rec elabCtorsList (s0 : ElabState) (decl : ModuleDecl) (lvlParams : Array Ix.Name) (indType : Ix.Expr)
      (paramGroups : List ParsedBinderGroup) :
      List Stx → Nat → List Ix.ConstructorVal → ElabRes (Array Ix.ConstructorVal)
    | [], _, revCs => .ok (Array.mk revCs.reverse) s0
    | ctorStx :: rest, cidx, revCs =>
      match elabOneConstructorCorePure ctx s0 decl lvlParams indType paramGroups ctorStx cidx fuel with
      | .error e => .error e
      | .ok (cval, bcs, retC) s1 =>
        elabCtorsList (setEnvPure s1 (s1.env.addContracts cval.cnst.name bcs retC))
          decl lvlParams indType paramGroups rest (cidx + 1) (cval :: revCs)

  let rec elabBodiesLoop (s0 : ElabState) :
      List (ModuleDecl × Nat × Nat × Array Ix.Name × Ix.Expr) →
      List (Ix.InductiveVal × Array Ix.ConstructorVal) →
      List (Ix.InductiveVal × Ix.ConstructorVal × StructInfo × Array Ix.DefinitionVal) →
      ElabRes (Array (Ix.InductiveVal × Array Ix.ConstructorVal) ×
               Array (Ix.InductiveVal × Ix.ConstructorVal × StructInfo × Array Ix.DefinitionVal))
    | [], revRaw, revStructs => .ok (Array.mk revRaw.reverse, Array.mk revStructs.reverse) s0
    | (decl, nParams, nIndices, lvlParams, indType) :: rest, revRaw, revStructs =>
      let cmd := decl.stx
      let k := Syntax.getKind cmd
      let (isUnsafe, _) := extractSafetyModifiers (Syntax.getArg cmd 0)
      let optTypeNode :=
        if k == SyntaxKind.inductiveDecl then Syntax.getArg cmd 6
        else Syntax.getArg cmd 7
      let rawVarGroups := decodeBinderNodesLoop decl.scope.varBinders.toList []
      let rawParamGroups := decodeBinderNodesLoop (Syntax.getArgs (Syntax.getArg cmd 4)).toList []
      let bodyStxs : List Stx :=
        if k == SyntaxKind.inductiveDecl then [optTypeNode, Syntax.getArg cmd 7]
        else [Syntax.getArg cmd 5, optTypeNode, Syntax.getArg cmd 9]
      let varGroups := filterUsedVarGroups rawVarGroups rawParamGroups bodyStxs
      let autoGroups := collectAutoImplicitGroups decl.scope ctx.modIdx s0.env varGroups rawParamGroups optTypeNode
      let paramGroups := varGroups ++ autoGroups ++ rawParamGroups
      if k == SyntaxKind.inductiveDecl then
        let ctorStxs := Syntax.getArgs (Syntax.getArg cmd 7)
        match elabCtorsList s0 decl lvlParams indType paramGroups ctorStxs.toList 0 [] with
        | .error e => .error e
        | .ok ctors s1 =>
          let isRec := ctorsHaveRecRef indNameSet ctors.toList
          let indVal : Ix.InductiveVal := {
            cnst := { name := decl.fullName, levelParams := lvlParams, type := indType }
            numParams := nParams, numIndices := nIndices, all := allNames
            ctors := collectCtorNamesLoop ctors.toList [], numNested := 0
            isRec := isRec, isUnsafe := isUnsafe, isReflexive := false
          }
          elabBodiesLoop s1 rest ((indVal, ctors) :: revRaw) revStructs
      else
        let fieldsOrCtorsNode := Syntax.getArg cmd 9
        let children := Syntax.getArgs fieldsOrCtorsNode
        let isCtorStyleClass : Bool := match children[0]? with
          | some c0 => Syntax.isOfKind c0 SyntaxKind.ctorDecl
          | none    => false
        if isCtorStyleClass == true then
          match elabCtorsList s0 decl lvlParams indType paramGroups children.toList 0 [] with
          | .error e => .error e
          | .ok ctors s1 =>
            let isRec := ctorsHaveRecRef indNameSet ctors.toList
            let indVal : Ix.InductiveVal := {
              cnst := { name := decl.fullName, levelParams := lvlParams, type := indType }
              numParams := nParams, numIndices := nIndices, all := allNames
              ctors := collectCtorNamesLoop ctors.toList [], numNested := 0
              isRec := isRec, isUnsafe := isUnsafe, isReflexive := false
            }
            let s2 :=
              if decl.kind == .cls then
                setEnvPure s1 { s1.env with classSet := s1.env.classSet.insert decl.fullName }
              else s1
            elabBodiesLoop s2 rest ((indVal, ctors) :: revRaw) revStructs
        else
          let ctorFullName := decl.ctorNames.headD (Name.mkStr decl.fullName (str% "mk"))
          match elabStructureFieldsCorePure ctx s0 decl lvlParams indType paramGroups ctorFullName fieldsOrCtorsNode fuel with
          | .error e => .error e
          | .ok (cval, sInfo, bcs, toParentDefs) s1 =>
            let env1 := (s1.env.addContracts cval.cnst.name bcs .shared).addStructInfo sInfo
            let indVal : Ix.InductiveVal := {
              cnst := { name := decl.fullName, levelParams := lvlParams, type := indType }
              numParams := nParams, numIndices := nIndices, all := allNames
              ctors := #[cval.cnst.name], numNested := 0
              isRec := false, isUnsafe := isUnsafe, isReflexive := false
            }
            elabBodiesLoop (setEnvPure s1 env1) rest ((indVal, #[cval]) :: revRaw) ((indVal, cval, sInfo, toParentDefs) :: revStructs)

  let rec registerStructsLoop (env0 : IxElabEnv) :
      List (Ix.InductiveVal × Ix.ConstructorVal × StructInfo × Array Ix.DefinitionVal) → IxElabEnv
    | [] => env0
    | (iv, cv, sInfo, toParentDefs) :: rest =>
      let projFieldNames := collectProjFieldNamesLoop sInfo.fields.toList []
      let projs := generateStructProjections iv cv projFieldNames sInfo.isClass
      let env1 := addDefnsToEnv env0 projs.toList
      let env2 := addDefnsToEnv env1 toParentDefs.toList
      let env3 :=
        if sInfo.isClass then
          addParentClassInstsLoop env2 sInfo.parents.toList toParentDefs.toList
        else env2
      registerStructsLoop env3 rest

  let rec runDerivingLoop (s0 : ElabState) :
      List (ModuleDecl × Nat × Nat × Array Ix.Name × Ix.Expr) → ElabRes Unit
    | [] => .ok () s0
    | (decl, _, _, _, _) :: rest =>
      match s0.env.find? decl.fullName with
      | some (.inductInfo ival) =>
        match elabDerivingHandlersCorePure ctx s0 decl ival fuel with
        | .error e => .error e
        | .ok _ s1 => runDerivingLoop s1 rest
      | _ => runDerivingLoop s0 rest

  match elabHeadersLoop st decls.toList [] with
  | .error e => .error e
  | .ok headers st1 =>
    match elabBodiesLoop st1 headers.toList [] [] with
    | .error e => .error e
    | .ok (rawItems, structToGenerate) st2 =>
      let canonItems := canonicalizeInductiveBlock st2.env.importMap rawItems
      let env3 := registerCanonicalInductiveBlock st2.env canonItems
      let env4 := registerStructsLoop env3 structToGenerate.toList
      runDerivingLoop (setEnvPure st2 env4) headers.toList

def normInstanceAssignsLoop : List Stx → List Stx → Array Stx
  | [], rev => Array.mk rev.reverse
  | fa :: rest, rev =>
    let fId := Syntax.getArg fa 0
    let fBinders := Syntax.getArg fa 1
    let fRhs := Syntax.getArg fa 3
    let rhsTerm :=
      if (Syntax.getArgs fBinders).isEmpty then fRhs
      else Syntax.mkNode SyntaxKind.funTerm #[Syntax.mkSimpleAtom (str% "fun"), fBinders, Syntax.mkSimpleAtom (str% "=>"), fRhs]
    let node := Syntax.mkNode SyntaxKind.structFieldAssign #[fId, Syntax.mkSimpleAtom (str% ":="), rhsTerm]
    normInstanceAssignsLoop rest (node :: rev)

def collectSccDeclsLoop (declList : List ModuleDecl) : List Nat → List ModuleDecl → Array ModuleDecl
  | [], rev => Array.mk rev.reverse
  | idx :: rest, rev =>
    match Syntax.listGet? declList idx with
    | some d => collectSccDeclsLoop declList rest (d :: rev)
    | none => collectSccDeclsLoop declList rest rev

def allDeclsAreIndLoop : List ModuleDecl → Bool
  | [] => true
  | d :: rest =>
    if d.kind == .ind || d.kind == .struct || d.kind == .cls then allDeclsAreIndLoop rest
    else false

def elabValueBodyDispatchPure (ctx2 : ElabContext) (s3 : ElabState) (fuel : Nat)
    (k : Ix.Name) (cmd : Stx) (paramFVars : Array Ix.Name) (expRetTy? : Option Ix.Expr) :
    ElabRes (Ix.Expr × Ix.Expr × Array Ix.Name) :=
  if (k == SyntaxKind.instanceDecl || k == SyntaxKind.defDecl || k == SyntaxKind.abbrevDecl) &&
     Syntax.getAtomVal (Syntax.getArg cmd 7) == (str% "where") then
    let fieldAssigns := Syntax.getArgs (Syntax.getArg cmd 8)
    let normAssigns := normInstanceAssignsLoop fieldAssigns.toList []
    let structLit := Syntax.mkNode SyntaxKind.structInst
      #[Syntax.mkSimpleAtom (str% "{"), Syntax.mkNullNode #[], Syntax.mkNullNode normAssigns, Syntax.mkSimpleAtom (str% "}")]
    match elabTermCoreDirect ctx2 s3 fuel structLit expRetTy? with
    | .error e => .error e
    | .ok val sa =>
      match expRetTy? with
      | some t => .ok (val, t, #[]) sa
      | none =>
        match inferTypePure ctx2 sa fuel val with
        | .error e => .error e
        | .ok rTy sb => .ok (val, rTy, #[]) sb
  else if Syntax.getNumArgs cmd == 8 && k != SyntaxKind.axiomDecl then
    let altsNode := Syntax.getArg cmd 7
    match findPatternTargetFVar? ctx2.lctx altsNode paramFVars with
    | some lastFvId =>
      let lastName := match ctx2.lctx.findFVar? lastFvId with
        | some d => d.userName
        | none   => Name.simple (str% "x")
      let matchStx := Syntax.mkNode SyntaxKind.matchTerm
        #[Syntax.mkSimpleAtom (str% "match"), Syntax.mkNullNode #[Syntax.mkSimpleIdent lastName],
          Syntax.mkSimpleAtom (str% "with"), altsNode]
      match elabTermCoreDirect ctx2 s3 fuel matchStx expRetTy? with
      | .error e => .error e
      | .ok val sa =>
        match expRetTy? with
        | some t => .ok (val, t, #[]) sa
        | none =>
          match inferTypePure ctx2 sa fuel val with
          | .error e => .error e
          | .ok rTy sb => .ok (val, rTy, #[]) sb
    | none =>
      match expRetTy? with
      | some rTy =>
        let rTyW := whnfPure ctx2 s3 fuel rTy
        match stripMData rTyW with
        | .forallE _ dom cod bi _ =>
          let discrName := Name.simple (str% "_x")
          let (fvId, fvExpr, ctx3, sa) := pushLocalDeclPure ctx2 s3 discrName dom bi default none none false
          let codInst := instantiate1 cod fvExpr
          let matchStx := Syntax.mkNode SyntaxKind.matchTerm
            #[Syntax.mkSimpleAtom (str% "match"), Syntax.mkNullNode #[Syntax.mkSimpleIdent discrName],
              Syntax.mkSimpleAtom (str% "with"), altsNode]
          match elabTermCoreDirect ctx3 sa fuel matchStx (some codInst) with
          | .error e => .error e
          | .ok val sb =>
            .ok (mkLambdaFVarsPure ctx3 #[fvId] val, mkForallFVarsPure ctx3 #[fvId] codInst, #[]) sb
        | _ => errPure ctx2 (str% "pattern-matching definition requires a parameter or function return type") (some cmd)
      | none => errPure ctx2 (str% "pattern-matching definition requires a parameter or type signature") (some cmd)
  else
    let bodyStx := Syntax.getArg cmd 8
    match elabTermCoreDirect ctx2 s3 fuel bodyStx expRetTy? with
    | .error e => .error e
    | .ok val sa =>
      match expRetTy? with
      | some t => .ok (val, t, #[]) sa
      | none =>
        match inferTypePure ctx2 sa fuel val with
        | .error e => .error e
        | .ok rTy sb => .ok (val, rTy, #[]) sb

def finalizeValueDefPure (ctx2 : ElabContext) (s4 : ElabState) (decl : ModuleDecl)
    (cmd : Stx) (attrs : Array Ix.Name) (sccNames : List Ix.Name)
    (isRecursive : Bool) (isSingleDecl : Bool) (retContract : Ixon.ValueContract)
    (allParamFVars : Array Ix.Name) (bodyExpr bodyRetTy : Ix.Expr) : ElabRes Ix.Def :=
  let finalType0 := instantiateMVarsPure s4.mctx 256 (mkForallFVarsPure ctx2 allParamFVars bodyRetTy retContract)
  let finalVal00 := instantiateMVarsPure s4.mctx 256 (mkLambdaFVarsPure ctx2 allParamFVars bodyExpr)
  let promoteSig := !decl.scope.levelNames.isEmpty || !decl.scope.varBinders.isEmpty
  let (finalType, s4a) := promoteTypeStarLevelMVarsPure (decl.univParams ++ decl.scope.levelNames) s4 finalType0 promoteSig
  let (finalVal0, s4) := promoteTypeStarLevelMVarsPure (decl.univParams ++ decl.scope.levelNames) s4a finalVal00 promoteSig
  if hasExprLevelMVar finalType then
    errPure ctx2 (leftoverLevelMVarMsg (str% "type of the declaration")) (some cmd)
  else if hasExprLevelMVar finalVal0 then
    errPure ctx2 (leftoverLevelMVarMsg (str% "value of the declaration")) (some cmd)
  else if hasExprMVar finalType || hasExprMVar finalVal0 then
    errPure ctx2 (str% "unsolved metavariables in declaration") (some cmd)
  else
  let finalBcs : Array Ixon.BinderContract := collectBinderContractsLoop ctx2.lctx allParamFVars.toList []
  let usedLvls := collectUsedLevelParamsExpr finalVal0 (collectUsedLevelParamsExpr finalType NameSet.empty)
  let usedScopeLvls := filterUsedScopeLevelNames usedLvls decl.scope.levelNames
  let finalLvls := Array.mk (dedupNamesAcc [] (decl.univParams ++ usedScopeLvls ++ s4.autoBoundUnivs))
  let (isUnsafe, isPartial) := extractSafetyModifiers (Syntax.getArg cmd 0)
  let finalVal :=
    if isRecursive && isSingleDecl then tryLowerStructuralRecToRecOn s4.env decl.fullName finalVal0
    else finalVal0
  if !isUnsafe && !isPartial && exprMentionsNameInList sccNames finalVal then
    errPure ctx2 (str% "unresolved recursion in non-partial/non-unsafe declaration") (some cmd)
  else if exprViolatesSafety s4.env isUnsafe isPartial finalType ||
          exprViolatesSafety s4.env isUnsafe isPartial finalVal then
    errPure ctx2 (str% "declaration references unsafe or partial constant") (some cmd)
  else
  let env1 := s4.env.addContracts decl.fullName finalBcs retContract s4.localLetContracts
  let env2 :=
    if decl.kind == .inst || attrs.contains (Name.simple (str% "instance")) then
      let (_, _, retBody) := openForallTelescope (countForalls 64 finalType) finalType (str% "inst") 0 #[] #[]
      let (headClass, _) := getAppFnArgs retBody
      match headClass with
      | .const className _ _ => env1.addInstance { instName := decl.fullName, className }
      | _ => env1
    else env1
  let defKind : Ix.DefKind :=
    if decl.kind == .thm then .thm
    else if decl.kind == .opaqueDecl then .opaq
    else .defn
  let hints : Lean.ReducibilityHints :=
    if decl.kind == .abbrev || attrs.contains (Name.simple (str% "reducible")) || attrs.contains (Name.simple (str% "inline")) then .abbrev
    else if decl.kind == .thm || decl.kind == .opaqueDecl || attrs.contains (Name.simple (str% "irreducible")) then .opaque
    else .regular 1
  let safety : Ix.DefinitionSafety :=
    if isUnsafe then .unsaf
    else if isPartial then .part
    else .safe
  let dItem : Ix.Def := {
    name := decl.fullName, levelParams := finalLvls, type := finalType
    kind := defKind, value := finalVal, hints := hints, safety := safety, all := #[decl.fullName]
  }
  .ok dItem (setEnvPure s4 env2)

def elabValueSCCCorePure (ctx : ElabContext) (st : ElabState)
    (decls : Array ModuleDecl) (isRecursive : Bool := true) (fuel : Nat := 128) : ElabRes Unit :=
  let decls := decls.map (disambiguateAnonInstDecl st.env)
  let rec elabSigsLoop (s0 : ElabState) : List ModuleDecl →
      List (ModuleDecl × Array Ix.Name × Ix.Expr × Array Ixon.BinderContract × Ixon.ValueContract) →
      ElabRes (Array (ModuleDecl × Array Ix.Name × Ix.Expr × Array Ixon.BinderContract × Ixon.ValueContract))
    | [], revSigs => .ok (Array.mk revSigs.reverse) s0
    | decl :: rest, revSigs =>
      let s1 : ElabState := match s0 with | ⟨env, _, nextIdx, _, _⟩ => ⟨env, {}, nextIdx, [], #[]⟩
      let cmd := decl.stx
      let k := Syntax.getKind cmd
      let (isUnsafe, isPartial) := extractSafetyModifiers (Syntax.getArg cmd 0)
      if k == SyntaxKind.theoremDecl && (isUnsafe || isPartial) then
        errPure ctx (str% "theorem cannot be 'unsafe' or 'partial'") (some cmd)
      else if (k == SyntaxKind.axiomDecl || k == SyntaxKind.opaqueDecl) && isPartial then
        errPure ctx (str% "declaration cannot be 'partial'") (some cmd)
      else
      let rawVarGroups := decodeBinderNodesLoop decl.scope.varBinders.toList []
      let rawParamGroups := decodeBinderNodesLoop (Syntax.getArgs (Syntax.getArg cmd 4)).toList []
      let vPrefNode := Syntax.getArg cmd 5
      let optTypeNode := Syntax.getArg cmd 6
      let retContract := (decodeContractPrefix vPrefNode).toValueContract
      let optTypeExpanded := expandMacroPureSt s1 8 optTypeNode
      let sigBodyStxs : List Stx :=
        if k == SyntaxKind.axiomDecl then [optTypeExpanded]
        else if Syntax.getNumArgs cmd >= 9 then [optTypeExpanded, Syntax.getArg cmd 8]
        else if Syntax.getNumArgs cmd == 8 then [optTypeExpanded, Syntax.getArg cmd 7]
        else [optTypeExpanded]
      let varGroups := filterUsedVarGroups rawVarGroups rawParamGroups sigBodyStxs
      let autoGroups := collectAutoImplicitGroups decl.scope ctx.modIdx s1.env varGroups rawParamGroups optTypeExpanded
      let paramGroups := varGroups ++ autoGroups ++ rawParamGroups
      let ctx1 : ElabContext := { ctx with
        lctx := LocalContext.empty, scope := decl.scope
        currDecl? := some decl.fullName, univParams := decl.univParams }
      match elabBinderGroupsCorePure ctx1 s1 fuel paramGroups with
      | .error e => .error e
      | .ok (paramFVars, ctx2) s2 =>
        let retTyRes : ElabRes Ix.Expr :=
          if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then
            let (u, sa) := mkFreshLevelMVarPure s2
            let (mv, sb) := mkFreshExprMVarPure ctx2 sa (Expr.mkSort u)
            .ok mv sb
          else
            match elabTermCoreDirect ctx2 s2 fuel optTypeNode none with
            | .error e => .error e
            | .ok t sa =>
              match ensureSortIfNotForallPure ctx2 sa 32 t with
              | .error e => .error e
              | .ok _ sb => .ok (instantiateMVarsPure sb.mctx 32 t) sb
        match retTyRes with
        | .error e => .error e
        | .ok retTy s3 =>
          let fullType0 := instantiateMVarsPure s3.mctx 256 (mkForallFVarsPure ctx2 paramFVars retTy retContract)
          let (fullType, s3) :=
            if k == SyntaxKind.axiomDecl then
              promoteTypeStarLevelMVarsPure (decl.univParams ++ decl.scope.levelNames) s3 fullType0 (!decl.scope.levelNames.isEmpty || !decl.scope.varBinders.isEmpty)
            else (fullType0, s3)
          -- For an `axiom` this header is the finished declaration: a leftover universe level
          -- metavariable is an error. For the other kinds it is temporary (the finished declaration
          -- replaces it and is checked in `finalizeValueDefPure`); a level that the body has yet to
          -- fix stands at 0 in the temporary header only.
          if k == SyntaxKind.axiomDecl && hasExprLevelMVar fullType then
            errPure ctx2 (leftoverLevelMVarMsg (str% "type of the axiom")) (some decl.stx)
          else
          let bcs : Array Ixon.BinderContract := collectBinderContractsLoop ctx2.lctx paramFVars.toList []
          let usedLvls := collectUsedLevelParamsExpr fullType NameSet.empty
          let usedScopeLvls :=
            if k == SyntaxKind.axiomDecl then filterUsedScopeLevelNames usedLvls decl.scope.levelNames
            else
              let bodyUsed := collectStxListAllowedIdents decl.scope.levelNames sigBodyStxs usedLvls
              filterUsedScopeLevelNames bodyUsed decl.scope.levelNames
          let lvlParams := Array.mk (dedupNamesAcc [] (decl.univParams ++ usedScopeLvls ++ s3.autoBoundUnivs))
          let tempAx : Ix.AxiomVal := {
            cnst := { name := decl.fullName, levelParams := lvlParams, type := defaultUnassignedExprLevelMVars fullType }
            isUnsafe := isUnsafe
          }
          elabSigsLoop (setEnvPure s3 (s3.env.addConst (.axiomInfo tempAx))) rest
            ((decl, lvlParams, fullType, bcs, retContract) :: revSigs)

  let sccNames := collectModuleDeclNames decls.toList

  let rec elabValueBodiesLoop (s0 : ElabState) :
      List (ModuleDecl × Array Ix.Name × Ix.Expr × Array Ixon.BinderContract × Ixon.ValueContract) →
      List Ix.Def → ElabRes (Array Ix.Def)
    | [], revDefs => .ok (Array.mk revDefs.reverse) s0
    | (decl, initLvlParams, sigFullType, _, retContract) :: rest, revDefs =>
      let cmd := decl.stx
      let k := Syntax.getKind cmd
      let attrs := extractDeclAttributes (Syntax.getArg cmd 0)
      let s0' :=
        if attrs.contains (Name.simple (str% "simp")) then
          setEnvPure s0 (s0.env.addInstance { instName := decl.fullName, className := Name.mkStr2 (str% "_Ix") (str% "simpLemma") })
        else s0
      if k == SyntaxKind.axiomDecl then
        let (isUnsafe, _) := extractSafetyModifiers (Syntax.getArg cmd 0)
        if hasExprMVar sigFullType then
          errPure ctx (str% "unsolved metavariables in axiom type") (some cmd)
        else if exprViolatesSafety s0'.env isUnsafe false sigFullType then
          errPure ctx (str% "safe axiom cannot reference unsafe or partial declaration") (some cmd)
        else
          elabValueBodiesLoop s0' rest revDefs
      else
        let _ := initLvlParams
        let s1 : ElabState := match s0' with | ⟨env, _, nextIdx, _, _⟩ => ⟨env, {}, nextIdx, [], #[]⟩
        let rawVarGroups := decodeBinderNodesLoop decl.scope.varBinders.toList []
        let rawParamBinders := decodeBinderNodesLoop (Syntax.getArgs (Syntax.getArg cmd 4)).toList []
        let optTypeNode := Syntax.getArg cmd 6
        let optTypeExpanded := expandMacroPureSt s1 8 optTypeNode
        let bodyStxs : List Stx :=
          if Syntax.getNumArgs cmd >= 9 then [optTypeExpanded, Syntax.getArg cmd 8]
          else if Syntax.getNumArgs cmd == 8 then [optTypeExpanded, Syntax.getArg cmd 7]
          else [optTypeExpanded]
        let varGroups := filterUsedVarGroups rawVarGroups rawParamBinders bodyStxs
        let autoGroups := collectAutoImplicitGroups decl.scope ctx.modIdx s1.env varGroups rawParamBinders optTypeExpanded
        let paramGroups := varGroups ++ autoGroups ++ rawParamBinders
        let ctx1 : ElabContext := { ctx with
          lctx := LocalContext.empty, scope := decl.scope
          currDecl? := some decl.fullName, univParams := decl.univParams }
        match elabBinderGroupsCorePure ctx1 s1 fuel paramGroups with
        | .error e => .error e
        | .ok (paramFVars, ctx2) s2 =>
          let expRetRes : ElabRes (Option Ix.Expr) :=
            if Syntax.isNone optTypeNode || Syntax.isMissing optTypeNode then .ok none s2
            else
              match elabTermCoreDirect ctx2 s2 fuel optTypeNode none with
              | .error e => .error e
              | .ok t sa =>
                match ensureSortIfNotForallPure ctx2 sa 32 t with
                | .error e => .error e
                | .ok _ sb => .ok (some (instantiateMVarsPure sb.mctx 32 t)) sb
          match expRetRes with
          | .error e => .error e
          | .ok expRetTy? s3 =>
            match elabValueBodyDispatchPure ctx2 s3 fuel k cmd paramFVars expRetTy? with
            | .error e => .error e
            | .ok (bodyExpr, bodyRetTy, extraFVars) s4 =>
              match finalizeValueDefPure ctx2 s4 decl cmd attrs sccNames isRecursive (decls.size == 1)
                      retContract (paramFVars ++ extraFVars) bodyExpr bodyRetTy with
              | .error e => .error e
              | .ok dItem s5 => elabValueBodiesLoop s5 rest (dItem :: revDefs)

  let rec addCanonDefs (env0 : IxElabEnv) : List Ix.Def → IxElabEnv
    | [] => env0
    | d :: rest =>
      let ci : Ix.ConstantInfo := match d.kind with
        | .thm => .thmInfo {
            cnst := { name := d.name, levelParams := d.levelParams, type := d.type }
            value := d.value, all := d.all
          }
        | .opaq => .opaqueInfo {
            cnst := { name := d.name, levelParams := d.levelParams, type := d.type }
            value := d.value, isUnsafe := d.safety == .unsaf, all := d.all
          }
        | .defn => .defnInfo {
            cnst := { name := d.name, levelParams := d.levelParams, type := d.type }
            value := d.value, hints := d.hints,
            safety := match d.safety with | .unsaf => .unsafe | .part => .partial | .safe => .safe,
            all := d.all
          }
      addCanonDefs (env0.addConst ci) rest

  let rec addCanonSccs (env0 : IxElabEnv) : List (Array Ix.Def) → IxElabEnv
    | [] => env0
    | sccDefs :: rest => addCanonSccs (addCanonDefs env0 sccDefs.toList) rest

  match elabSigsLoop st decls.toList [] with
  | .error e => .error e
  | .ok sigInfos st1 =>
    match elabValueBodiesLoop st1 sigInfos.toList [] with
    | .error e => .error e
    | .ok elabbedDefs st2 =>
      if elabbedDefs.isEmpty then .ok () st2
      else
        let canonSccs := canonicalizeElaboratedDefs st2.env.importMap elabbedDefs
        .ok () (setEnvPure st2 (addCanonSccs st2.env canonSccs.toList))

def elabModuleScheduleCorePure (sched : ModuleSchedule)
    (initEnv : IxElabEnv := IxElabEnv.empty) (seedPrelude : Bool := true) :
    Except ElabError IxElabEnv :=
  let baseEnv := initEnv.withImportMap (initEnv.importMap.merge sched.modIdx.importMap)
  let baseEnv := baseEnv.addMacroRules sched.modIdx.macroRules.toList
  let baseEnv := if seedPrelude then seedCorePreludeIfMissing baseEnv sched.modIdx else baseEnv
  baseEnv.bindEnv fun baseEnv' =>
    let initCtx : ElabContext := { modIdx := sched.modIdx }
    let initSt : ElabState := { env := baseEnv' }
    let declList := sched.modIdx.decls.toList
    let rec runSccs (s0 : ElabState) : List ScheduledSCC → ElabRes Unit
      | [] => .ok () s0
      | scc :: rest =>
        let sccDecls := collectSccDeclsLoop declList scc.declIdxs.toList []
        if sccDecls.isEmpty then runSccs s0 rest
        else
          let allInd := allDeclsAreIndLoop sccDecls.toList
          let stepRes : ElabRes Unit :=
            if allInd then
              elabInductiveSCCCorePure initCtx s0 sccDecls 128
            else
              elabValueSCCCorePure initCtx s0 sccDecls (scc.kind != .singleNonRec) 128
          match stepRes with
          | .error e => .error e
          | .ok _ s1 => runSccs s1 rest
    match runSccs initSt sched.sccs.toList with
    | .ok _ finalSt => .ok finalSt.env
    | .error e => .error e

/-- 100% first-order whole-module elaborator for `IxCCAiur` ZK circuits. -/
def elabModuleSyntaxCorePure (moduleStx : Stx)
    (initEnv : IxElabEnv := IxElabEnv.empty)
    (seedPrelude : Bool := true) : Except String IxElabEnv :=
  match buildModuleIndex moduleStx with
  | .error e => .error e
  | .ok modIdx =>
    let baseEnv := if seedPrelude then seedCorePreludeIfMissing initEnv modIdx else initEnv
    baseEnv.bindEnv fun baseEnv' =>
      match scheduleModuleDeclsMap modIdx baseEnv'.consts with
      | .error e => .error e
      | .ok sched =>
        match elabModuleScheduleCorePure sched baseEnv' false with
        | .ok env  => .ok env
        | .error e => .error e.msg

end Ix.Frontend.Elab

end
