/-
  Ix.Frontend.AuxDecls: Surgery-Free Auxiliary Definition Generator for the Ix Frontend.

  Because the Ix Frontend canonicalizes mutual inductive blocks and constructor
  orders BEFORE generating recursors and auxiliary definitions (`Ix.Frontend.CanonBlock`),
  all generated auxiliaries (`.rec`, `.recOn`, `.casesOn`, `._ctorIdx`, and structure
  field projections) are constructed directly in canonical constructor order with
  zero post-hoc environment surgery!

  Written with pure structural recursion (zero `Id.run do`, `for ... in`, `let mut`,
  or `Array.forIn'`) so `IxCC` compiles `AuxDecls` cleanly with zero higher-order
  `ForIn`/`StateT` monomorphization overhead.
-/
module

public import Ix.Frontend.CanonBlock
public import Ix.Frontend.Elab.Meta

@[expose] public section

namespace Ix.Frontend.AuxDecls

open Ix.Frontend
open Ix.Frontend.Elab

/-! ## Pure Helpers (Zero `ForIn` / `Nat.repr` Overhead) -/

def natDigitStr (d : Nat) : String :=
  if d == 0 then str% "0"
  else if d == 1 then str% "1"
  else if d == 2 then str% "2"
  else if d == 3 then str% "3"
  else if d == 4 then str% "4"
  else if d == 5 then str% "5"
  else if d == 6 then str% "6"
  else if d == 7 then str% "7"
  else if d == 8 then str% "8"
  else str% "9"

def natToStrAux : Nat → Nat → String → String
  | 0, _, acc => acc
  | f + 1, n, acc =>
    let acc' := strAppendPure (natDigitStr (n % 10)) acc
    let q := n / 10
    if q == 0 then acc'
    else natToStrAux f q acc'

def natToStrPure (n : Nat) : String :=
  if n == 0 then str% "0" else natToStrAux 16 n (str% "")

/-- A local binder declaration in pure FVar space for `AuxDecls`. -/
structure AuxLocalDecl where
  fvarId     : Ix.Name
  binderName : Ix.Name
  domain     : Ix.Expr
  binderInfo : Lean.BinderInfo := .default
  deriving Repr

instance : Inhabited AuxLocalDecl where
  default := {
    fvarId     := Name.mkAnon
    binderName := Name.mkAnon
    domain     := Expr.mkBVar 0
    binderInfo := .default
  }

@[inline] def arrAppend {α : Type} (a b : Array α) : Array α :=
  Array.mk (a.toList ++ b.toList)

def mapDeclsToFVars : List AuxLocalDecl → List Ix.Expr
  | [] => []
  | d :: rest => Expr.mkFVar d.fvarId :: mapDeclsToFVars rest

def mapDeclsSetBinderInfo (bi : Lean.BinderInfo) : List AuxLocalDecl → List AuxLocalDecl
  | [] => []
  | d :: rest => { d with binderInfo := bi } :: mapDeclsSetBinderInfo bi rest

def mapNamesToLevels : List Ix.Name → List Ix.Level
  | [] => []
  | n :: rest => Level.mkParam n :: mapNamesToLevels rest

def mapIndItemsNames : List (Ix.InductiveVal × Array Ix.ConstructorVal) → List Ix.Name
  | [] => []
  | (iv, _) :: rest => iv.cnst.name :: mapIndItemsNames rest

def listHasName (target : Ix.Name) : List Ix.Name → Bool
  | [] => false
  | n :: rest => if n == target then true else listHasName target rest

/-- Create a deterministic fresh FVar `(fvarId, Expr.mkFVar fvarId)` (abstracted before return). -/
def mkAuxFVar (pfx : String) (idx : Nat) : Ix.Name × Ix.Expr :=
  let id := Name.mkNat (Name.simple pfx) idx
  (id, Expr.mkFVar id)

/-- Peel up to `maxBinders` leading `.forallE` binders of `e`, substituting fresh FVars
    with prefix `pfx` starting at `startIdx`. Returns `(fvars, decls, remainingBody)`. -/
def openForallTelescope : Nat → Ix.Expr → String → Nat → Array Ix.Expr → Array AuxLocalDecl →
    Array Ix.Expr × Array AuxLocalDecl × Ix.Expr
  | 0, e, _, _, fvars, decls => (fvars, decls, e)
  | n + 1, e, pfx, idx, fvars, decls =>
    match stripMData e with
    | .forallE nm dom body bi _ =>
      let (fvId, fvExpr) := mkAuxFVar pfx idx
      let bodyInst := instantiate1 body fvExpr
      let decl : AuxLocalDecl := { fvarId := fvId, binderName := nm, domain := dom, binderInfo := bi }
      openForallTelescope n bodyInst pfx (idx + 1) (fvars.push fvExpr) (decls.push decl)
    | _ => (fvars, decls, e)

/-- Count total leading `.forallE` binders of `e` (bounded by `fuel`). -/
def countForalls : Nat → Ix.Expr → Nat
  | 0, _ => 0
  | fuel + 1, e =>
    match stripMData e with
    | .forallE _ _ body _ _ => 1 + countForalls fuel body
    | _ => 0

/-- `e` under at most `fuel` leading `.forallE` binders, whose variables are left loose. -/
def dropForalls : Nat → Ix.Expr → Ix.Expr
  | 0, e => e
  | fuel + 1, e =>
    match stripMData e with
    | .forallE _ _ body _ _ => dropForalls fuel body
    | e' => e'

def closeForallsRev : List AuxLocalDecl → Ix.Expr → Ix.Expr
  | [], body => body
  | d :: rest, body =>
    let bName := if Name.isAnonymous d.binderName then Name.simple (str% "x") else d.binderName
    closeForallsRev rest (Expr.mkForallE bName d.domain (abstractFVar d.fvarId body) d.binderInfo)

/-- Close an expression `body` over `decls` into nested `.forallE` binders. -/
def closeForalls (decls : Array AuxLocalDecl) (body : Ix.Expr) : Ix.Expr :=
  closeForallsRev decls.toList.reverse body

def closeLambdasRev : List AuxLocalDecl → Ix.Expr → Ix.Expr
  | [], body => body
  | d :: rest, body =>
    let bName := if Name.isAnonymous d.binderName then Name.simple (str% "x") else d.binderName
    closeLambdasRev rest (Expr.mkLam bName d.domain (abstractFVar d.fvarId body) d.binderInfo)

/-- Close an expression `body` over `decls` into nested `.lam` binders. -/
def closeLambdas (decls : Array AuxLocalDecl) (body : Ix.Expr) : Ix.Expr :=
  closeLambdasRev decls.toList.reverse body

def applyParamsToType : List Ix.Expr → Ix.Expr → Ix.Expr
  | [], cur => cur
  | p :: rest, cur =>
    let next := match stripMData cur with
      | .forallE _ _ b _ _ => instantiate1 b p
      | other => other
    applyParamsToType rest next

def listFindNameIdx : List Ix.Name → Ix.Name → Nat → Option Nat
  | [], _, _ => none
  | x :: xs, nm, idx => if x == nm then some idx else listFindNameIdx xs nm (idx + 1)

def listSlice (xs : List α) (start stop : Nat) : List α :=
  (xs.drop start).take (stop - start)

def arraySlice (a : Array α) (start stop : Nat) : Array α :=
  Array.mk (listSlice a.toList start stop)

def listGetD : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, n + 1, d => listGetD xs n d

def listGet? : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-! ## Recursor (`.rec`) Generation Over Canonical Inductive Blocks -/

/-- Check if `fieldDom` is a recursive occurrence of one of the inductive types in `indNames`:
    either direct `I params idxArgs...` or functional `(a₁ : A₁) → ... → I params idxArgs...`.
    Returns `some (indIdx, argDecls, idxArgs)` when recursive. -/
def analyzeRecursiveField (indNames : Array Ix.Name) (numParams : Nat)
    (fieldDom : Ix.Expr) (pfx : String) : Option (Nat × Array AuxLocalDecl × Array Ix.Expr) :=
  let nBinders := countForalls 64 fieldDom
  let (_, argDecls, retTy) := openForallTelescope nBinders fieldDom pfx 0 #[] #[]
  let (headFn, headArgs) := getAppFnArgs retTy
  match headFn with
  | .const nm _ _ =>
    match listFindNameIdx indNames.toList nm 0 with
    | some indIdx =>
      if headArgs.size ≥ numParams then
        let idxArgs := arraySlice headArgs numParams headArgs.size
        some (indIdx, argDecls, idxArgs)
      else none
    | none => none
  | _ => none

def countTotalCtors : List (Ix.InductiveVal × Array Ix.ConstructorVal) → Nat → Nat
  | [], acc => acc
  | (_, cs) :: rest, acc => countTotalCtors rest (acc + cs.size)

def buildMotivesLoop
    (paramFVars : Array Ix.Expr) (paramFVarsList : List Ix.Expr)
    (indUnivs : Array Ix.Level) (motiveSort : Ix.Expr) (nMotives : Nat) :
    List (Ix.InductiveVal × Array Ix.ConstructorVal) → Nat →
    List Ix.Expr → List AuxLocalDecl →
    Array Ix.Expr × Array AuxLocalDecl
  | [], _, revFVs, revDecls => (Array.mk revFVs.reverse, Array.mk revDecls.reverse)
  | (iv, _) :: rest, mIdx, revFVs, revDecls =>
    let ivAfterParams := applyParamsToType paramFVarsList iv.cnst.type
    let (idxFVars, idxDecls, _) :=
      openForallTelescope iv.numIndices ivAfterParams (str% "midx") (mIdx * 64) #[] #[]
    let indApp := Expr.mkAppN (Expr.mkConst iv.cnst.name indUnivs) (arrAppend paramFVars idxFVars)
    let (majId, _) := mkAuxFVar (str% "mmaj") mIdx
    let majDecl : AuxLocalDecl :=
      { fvarId := majId, binderName := Name.simple (str% "t"), domain := indApp, binderInfo := .default }
    let motiveDom := closeForalls (idxDecls.push majDecl) motiveSort
    let motiveName :=
      if nMotives == 1 then Name.simple (str% "motive")
      else Name.simple (strAppendPure (str% "motive_") (natToStrPure (mIdx + 1)))
    let (mFvId, mFvExpr) := mkAuxFVar (str% "motive") mIdx
    let mDecl : AuxLocalDecl :=
      { fvarId := mFvId, binderName := motiveName, domain := motiveDom, binderInfo := .implicit }
    buildMotivesLoop paramFVars paramFVarsList indUnivs motiveSort nMotives
      rest (mIdx + 1) (mFvExpr :: revFVs) (mDecl :: revDecls)

def buildFieldRecSpecsLoop
    (indNames : Array Ix.Name) (nParams : Nat) (motiveFVars : Array Ix.Expr)
    (motiveFVar : Ix.Expr) (minorCounter : Nat) :
    List AuxLocalDecl → List Ix.Expr → Nat →
    List AuxLocalDecl → List (Option (Nat × Array AuxLocalDecl × Array Ix.Expr)) →
    Array AuxLocalDecl × Array (Option (Nat × Array AuxLocalDecl × Array Ix.Expr))
  | [], _, _, revIhs, revSpecs => (Array.mk revIhs.reverse, Array.mk revSpecs.reverse)
  | fDecl :: restDs, fVars, fIdx, revIhs, revSpecs =>
    let (fVar, restFVs) := match fVars with
      | v :: vs => (v, vs)
      | [] => (Expr.mkBVar 0, [])
    let ihArgBase := minorCounter * 256 + fIdx * 16
    match analyzeRecursiveField indNames nParams fDecl.domain (strAppendPure (str% "iharg") (natToStrPure ihArgBase)) with
    | some (recIndIdx, argDecls, idxArgs) =>
      let recMotive := listGetD motiveFVars.toList recIndIdx motiveFVar
      let argFVars := Array.mk (mapDeclsToFVars argDecls.toList)
      let appliedField := Expr.mkAppN fVar argFVars
      let ihTarget := Expr.mkAppN recMotive (idxArgs.push appliedField)
      let ihDom := closeForalls argDecls ihTarget
      let ihName := match fDecl.binderName with
        | .str _ s _ => Name.simple (strAppendPure s (str% "_ih"))
        | _          => Name.simple (strAppendPure (str% "ih_") (natToStrPure fIdx))
      let (ihFvId, _) := mkAuxFVar (str% "ih") (minorCounter * 64 + fIdx)
      let ihDecl : AuxLocalDecl :=
        { fvarId := ihFvId, binderName := ihName, domain := ihDom, binderInfo := .default }
      buildFieldRecSpecsLoop indNames nParams motiveFVars motiveFVar minorCounter
        restDs restFVs (fIdx + 1) (ihDecl :: revIhs) (some (recIndIdx, argDecls, idxArgs) :: revSpecs)
    | none =>
      buildFieldRecSpecsLoop indNames nParams motiveFVars motiveFVar minorCounter
        restDs restFVs (fIdx + 1) revIhs (none :: revSpecs)

def buildCtorMinorsLoop
    (indNames : Array Ix.Name) (nParams : Nat) (paramFVars : Array Ix.Expr)
    (paramFVarsList : List Ix.Expr) (indUnivs : Array Ix.Level)
    (motiveFVars : Array Ix.Expr) (motiveFVar : Ix.Expr) :
    List Ix.ConstructorVal → Nat →
    List Ix.Expr → List AuxLocalDecl →
    NameMap (Ix.Expr × Array (Option (Nat × Array AuxLocalDecl × Array Ix.Expr))) →
    Nat × List Ix.Expr × List AuxLocalDecl ×
      NameMap (Ix.Expr × Array (Option (Nat × Array AuxLocalDecl × Array Ix.Expr)))
  | [], mc, revFVs, revDecls, byCtor => (mc, revFVs, revDecls, byCtor)
  | ctor :: rest, mc, revFVs, revDecls, byCtor =>
    let ctorAfterParams := applyParamsToType paramFVarsList ctor.cnst.type
    let (fieldFVars, fieldDecls, ctorRetTy) :=
      openForallTelescope ctor.numFields ctorAfterParams (str% "cf") (mc * 64) #[] #[]
    let (ihDecls, fieldRecSpecs) :=
      buildFieldRecSpecsLoop indNames nParams motiveFVars motiveFVar mc
        fieldDecls.toList fieldFVars.toList 0 [] []
    let (_, ctorRetArgs) := getAppFnArgs ctorRetTy
    let ctorIdxArgs := arraySlice ctorRetArgs nParams ctorRetArgs.size
    let ctorValApp := Expr.mkAppN (Expr.mkConst ctor.cnst.name indUnivs) (arrAppend paramFVars fieldFVars)
    let minorRet := Expr.mkAppN motiveFVar (ctorIdxArgs.push ctorValApp)
    let minorDom := closeForalls (arrAppend fieldDecls ihDecls) minorRet
    let minorBinderName := match ctor.cnst.name with
      | .str _ s _ => Name.simple s
      | other      => other
    let (minFvId, minFvExpr) := mkAuxFVar (str% "minor") mc
    let minDecl : AuxLocalDecl :=
      { fvarId := minFvId, binderName := minorBinderName, domain := minorDom, binderInfo := .default }
    let byCtor' := byCtor.insert ctor.cnst.name (minFvExpr, fieldRecSpecs)
    buildCtorMinorsLoop indNames nParams paramFVars paramFVarsList indUnivs motiveFVars motiveFVar
      rest (mc + 1) (minFvExpr :: revFVs) (minDecl :: revDecls) byCtor'

def buildAllMinorsLoop
    (indNames : Array Ix.Name) (nParams : Nat) (paramFVars : Array Ix.Expr)
    (paramFVarsList : List Ix.Expr) (indUnivs : Array Ix.Level)
    (motiveFVars : Array Ix.Expr) :
    List (Ix.InductiveVal × Array Ix.ConstructorVal) → Nat → Nat →
    List Ix.Expr → List AuxLocalDecl →
    NameMap (Ix.Expr × Array (Option (Nat × Array AuxLocalDecl × Array Ix.Expr))) →
    Array Ix.Expr × Array AuxLocalDecl ×
      NameMap (Ix.Expr × Array (Option (Nat × Array AuxLocalDecl × Array Ix.Expr)))
  | [], _, _, revFVs, revDecls, byCtor =>
    (Array.mk revFVs.reverse, Array.mk revDecls.reverse, byCtor)
  | (_, ctors) :: rest, mIdx, mc, revFVs, revDecls, byCtor =>
    let motiveFVar := listGetD motiveFVars.toList mIdx (Expr.mkBVar 0)
    let (mc', revFVs', revDecls', byCtor') :=
      buildCtorMinorsLoop indNames nParams paramFVars paramFVarsList indUnivs motiveFVars motiveFVar
        ctors.toList mc revFVs revDecls byCtor
    buildAllMinorsLoop indNames nParams paramFVars paramFVarsList indUnivs motiveFVars
      rest (mIdx + 1) mc' revFVs' revDecls' byCtor'

def buildRuleIhExprsLoop
    (itemsList : List (Ix.InductiveVal × Array Ix.ConstructorVal))
    (targetInd : Ix.InductiveVal) (recUnivArgs : Array Ix.Level)
    (paramFVars motiveFVars minorFVars : Array Ix.Expr) :
    List (Option (Nat × Array AuxLocalDecl × Array Ix.Expr)) → List Ix.Expr →
    List Ix.Expr → Array Ix.Expr
  | [], _, revAcc => Array.mk revAcc.reverse
  | spec? :: restSpecs, fVars, revAcc =>
    let (fVar, restFVs) := match fVars with
      | v :: vs => (v, vs)
      | [] => (Expr.mkBVar 0, [])
    match spec? with
    | none =>
      buildRuleIhExprsLoop itemsList targetInd recUnivArgs paramFVars motiveFVars minorFVars
        restSpecs restFVs revAcc
    | some (recIndIdx, argDecls, idxArgs) =>
      let (recIndVal, _) := listGetD itemsList recIndIdx (targetInd, #[])
      let recName := Name.mkStr recIndVal.cnst.name (str% "rec")
      let recConst := Expr.mkConst recName recUnivArgs
      let argFVars := Array.mk (mapDeclsToFVars argDecls.toList)
      let appliedField := Expr.mkAppN fVar argFVars
      let recCall := Expr.mkAppN recConst
        (arrAppend (arrAppend (arrAppend (arrAppend paramFVars motiveFVars) minorFVars) idxArgs) #[appliedField])
      let ihLam := closeLambdas argDecls recCall
      buildRuleIhExprsLoop itemsList targetInd recUnivArgs paramFVars motiveFVars minorFVars
        restSpecs restFVs (ihLam :: revAcc)

def buildRecursorRulesLoop
    (itemsList : List (Ix.InductiveVal × Array Ix.ConstructorVal))
    (targetInd : Ix.InductiveVal) (recUnivArgs : Array Ix.Level)
    (paramFVars motiveFVars minorFVars : Array Ix.Expr)
    (paramFVarsList : List Ix.Expr)
    (prefixDecls : Array AuxLocalDecl)
    (minorByCtor : NameMap (Ix.Expr × Array (Option (Nat × Array AuxLocalDecl × Array Ix.Expr)))) :
    List Ix.ConstructorVal → List Ix.RecursorRule → Option (Array Ix.RecursorRule)
  | [], revRules => some (Array.mk revRules.reverse)
  | ctor :: rest, revRules =>
    match minorByCtor.get? ctor.cnst.name with
    | none => none
    | some (minorFv, fieldRecSpecs) =>
      let ctorAfterParams := applyParamsToType paramFVarsList ctor.cnst.type
      let (fieldFVars, fieldDecls, _) :=
        openForallTelescope ctor.numFields ctorAfterParams (str% "rf") (ctor.cidx * 64) #[] #[]
      let ihExprs :=
        buildRuleIhExprsLoop itemsList targetInd recUnivArgs paramFVars motiveFVars minorFVars
          fieldRecSpecs.toList fieldFVars.toList []
      let ruleBody := Expr.mkAppN minorFv (arrAppend fieldFVars ihExprs)
      let ruleLamDecls :=
        Array.mk (mapDeclsSetBinderInfo .default (prefixDecls.toList ++ fieldDecls.toList))
      let rhs := closeLambdas ruleLamDecls ruleBody
      buildRecursorRulesLoop itemsList targetInd recUnivArgs paramFVars motiveFVars minorFVars
        paramFVarsList prefixDecls minorByCtor rest
        ({ ctor := ctor.cnst.name, nfields := ctor.numFields, rhs } :: revRules)

/-- Check whether `e` contains `.fvar fvId` anywhere. -/
def exprMentionsFVar (fvId : Ix.Name) : Ix.Expr → Bool
  | .fvar n _ => n == fvId
  | .app f a _ => exprMentionsFVar fvId f || exprMentionsFVar fvId a
  | .lam _ d b _ _ => exprMentionsFVar fvId d || exprMentionsFVar fvId b
  | .forallE _ d b _ _ => exprMentionsFVar fvId d || exprMentionsFVar fvId b
  | .letE _ t v b _ _ => exprMentionsFVar fvId t || exprMentionsFVar fvId v || exprMentionsFVar fvId b
  | .mdata _ e _ => exprMentionsFVar fvId e
  | .proj _ _ e _ => exprMentionsFVar fvId e
  | _ => false

/-- Check whether `idxArgs` contains `.fvar fvId _` as a direct (bare) index argument
    (matching Lean 4's subsingleton large-elimination check: a non-`Prop` field must be
    directly exposed as an index argument, not buried inside a potentially non-injective
    compound expression). -/
def idxArgListHasBareFVar (fvId : Ix.Name) : List Ix.Expr → Bool
  | [] => false
  | e :: rest =>
    match stripMData e with
    | .fvar n _ => n == fvId || idxArgListHasBareFVar fvId rest
    | _ => idxArgListHasBareFVar fvId rest

/-- Conservative soundness predicate: returns `true` only when `u` is guaranteed strictly
    nonzero under every universe-parameter assignment (so `Sort u` can never instantiate
    to `Prop = Sort 0`). Universe parameters (`Sort u`) and `imax a u` may instantiate to
    `0` and therefore return `false` (`mayBeZero = true`). -/
def levelIsAlwaysNonZero : Ix.Level → Bool
  | .zero _ => false
  | .succ _ _ => true
  | .max a b _ => levelIsAlwaysNonZero a || levelIsAlwaysNonZero b
  | .imax _ b _ => levelIsAlwaysNonZero b
  | .param _ _ => false
  | .mvar _ _ => false

/-- Lean's `normalizes_to_zero` (`src/kernel/level.cpp`): `true` when `u` is
    `0` under every universe-parameter assignment, read syntactically (`imax a b`
    by `b`, `max a b` by both sides). -/
def levelNormalizesToZero : Ix.Level → Bool
  | .zero _ => true
  | .succ _ _ => false
  | .max a b _ => levelNormalizesToZero a && levelNormalizesToZero b
  | .imax _ b _ => levelNormalizesToZero b
  | .param _ _ => false
  | .mvar _ _ => false

/-- Lean's K-target rule (`init_K_target`, `src/kernel/inductive.cpp`): the block
    has exactly one type, its result level normalizes to zero, the type has exactly
    one constructor, and that constructor's type has no binder beyond the block's
    `nParams` parameters. The frontend emits no nested auxiliaries, so the block's
    types are Lean's whole type list. -/
def isKTarget (items : List (Ix.InductiveVal × Array Ix.ConstructorVal)) (nParams : Nat)
    (resultLevel : Ix.Level) : Bool :=
  match items with
  | [(_, ctors)] =>
    levelNormalizesToZero resultLevel &&
      match ctors.toList with
      | [c] => countForalls (nParams + 1) c.cnst.type ≤ nParams
      | _ => false
  | _ => false

/-- The local context of an opened telescope, for the elaborator's type inference. -/
def auxLocalContext (decls : List AuxLocalDecl) : LocalContext :=
  decls.foldl (fun lctx d => lctx.addDecl
    { fvarId := d.fvarId, userName := d.binderName, type := d.domain, binderInfo := d.binderInfo })
    LocalContext.empty

/-- Whether the field type `ty` lives in `Prop`, as Lean decides it for large elimination
    (`elim_only_at_universe_zero`, `src/kernel/inductive.cpp`): the sort of `ty`, inferred and
    put in weak head normal form (`ensure_type`), has a level that normalizes to zero. `lctx`
    holds the parameters and the earlier fields. A type whose sort cannot be inferred counts
    as not in `Prop`, which only narrows elimination. -/
def fieldTypeIsProp (env : IxElabEnv) (lctx : LocalContext) (ty : Ix.Expr) : Bool :=
  match ensureSortPure { lctx } { env } 32 ty with
  | .ok u _ => levelNormalizesToZero u
  | .error _ => false

/-- Lean's field condition for a one-constructor inductive that may live in `Prop` to
    eliminate into any sort: every field after the parameters lives in `Prop`
    (`fieldTypeIsProp`) or occurs as an argument of the constructor's result type. Parameter
    arguments are the parameters themselves, so only the index arguments `idxArgs` can hold a
    field. -/
def fieldsAllowLargeElim (env : IxElabEnv) (lctx : LocalContext)
    (idxArgs : List Ix.Expr) : List AuxLocalDecl → Bool
  | [] => true
  | d :: rest =>
    (idxArgListHasBareFVar d.fvarId idxArgs || fieldTypeIsProp env lctx d.domain) &&
    fieldsAllowLargeElim env lctx idxArgs rest

/-- Generate the canonical recursor (`Ix.RecursorVal`) for target inductive `targetIdx`
    in a canonicalized mutual inductive block `items : Array (Ix.InductiveVal × Array Ix.ConstructorVal)`. -/
def generateBlockRecursor (items : Array (Ix.InductiveVal × Array Ix.ConstructorVal))
    (targetIdx : Nat) (env : IxElabEnv := IxElabEnv.empty) : Option Ix.RecursorVal :=
  let itemsList := items.toList
  match listGet? itemsList targetIdx with
  | none => none
  | some (targetInd, targetCtors) =>
    let firstInd := (listGetD itemsList 0 (targetInd, #[])).1
    let indNames : Array Ix.Name := Array.mk (mapIndItemsNames itemsList)
    let nMotives := items.size
    let nParams := targetInd.numParams
    let baseLevelParams := firstInd.cnst.levelParams
    let indUnivs : Array Ix.Level := Array.mk (mapNamesToLevels baseLevelParams.toList)

    let (paramFVars, paramDecls, _) :=
      openForallTelescope nParams targetInd.cnst.type (str% "p") 0 #[] #[]
    let paramDeclsImplicit : Array AuxLocalDecl :=
      Array.mk (mapDeclsSetBinderInfo .implicit paramDecls.toList)
    let paramFVarsList := paramFVars.toList

    -- Lean takes the block's result level from its first type; a type that does not end in
    -- a sort after its parameters and indices gets no recursor
    let indSortLvl? : Option Ix.Level :=
      match stripMData (dropForalls (firstInd.numParams + firstInd.numIndices) firstInd.cnst.type) with
      | .sort u _ => some u
      | _ => none
    match indSortLvl? with
    | none => none
    | some indSortLvl =>
    let mayBeZero : Bool := !levelIsAlwaysNonZero indSortLvl

    let totalCtors := countTotalCtors itemsList 0
    -- Lean's `elim_only_at_universe_zero`: a block of two or more types that may
    -- live in `Prop` eliminates only into `Prop`, whatever its constructors
    let elimIntoAnySort : Bool :=
      if !mayBeZero then true
      else if items.size > 1 then false
      else if totalCtors == 0 then true
      else if totalCtors == 1 then
        match targetCtors.toList with
        | [c0] =>
          let c0AfterParams := applyParamsToType paramFVarsList c0.cnst.type
          let (_, c0FieldDecls, c0RetTy) :=
            openForallTelescope c0.numFields c0AfterParams (str% "le") 0 #[] #[]
          let (_, c0RetArgs) := getAppFnArgs c0RetTy
          let c0IdxArgs := (arraySlice c0RetArgs nParams c0RetArgs.size).toList
          fieldsAllowLargeElim env (auxLocalContext (paramDecls.toList ++ c0FieldDecls.toList))
            c0IdxArgs c0FieldDecls.toList
        | _ => false
      else false
    let uMotiveBase := Name.simple (str% "u_motive")
    let uMotiveName : Ix.Name :=
      if listHasName uMotiveBase baseLevelParams.toList then Name.simple (str% "u_motive_1")
      else uMotiveBase
    let recLevelParams : Array Ix.Name :=
      if elimIntoAnySort then Array.mk (uMotiveName :: baseLevelParams.toList) else baseLevelParams
    let motiveSort : Ix.Expr :=
      if elimIntoAnySort then Expr.mkSort (Level.mkParam uMotiveName) else Expr.mkProp

    let (motiveFVars, motiveDecls) :=
      buildMotivesLoop paramFVars paramFVarsList indUnivs motiveSort nMotives itemsList 0 [] []
    let (minorFVars, minorDecls, minorByCtor) :=
      buildAllMinorsLoop indNames nParams paramFVars paramFVarsList indUnivs motiveFVars
        itemsList 0 0 [] [] NameMap.empty

    let targetAfterParams := applyParamsToType paramFVarsList targetInd.cnst.type
    let (targetIdxFVars, targetIdxDecls, _) :=
      openForallTelescope targetInd.numIndices targetAfterParams (str% "tidx") 0 #[] #[]
    let targetIdxDeclsImplicit : Array AuxLocalDecl :=
      Array.mk (mapDeclsSetBinderInfo .implicit targetIdxDecls.toList)
    let majorDom := Expr.mkAppN (Expr.mkConst targetInd.cnst.name indUnivs) (arrAppend paramFVars targetIdxFVars)
    let (majFvId, majFvExpr) := mkAuxFVar (str% "major") 0
    let majorDecl : AuxLocalDecl :=
      { fvarId := majFvId, binderName := Name.simple (str% "t"), domain := majorDom, binderInfo := .default }

    let targetMotive := listGetD motiveFVars.toList targetIdx (Expr.mkBVar 0)
    let recReturn := Expr.mkAppN targetMotive (targetIdxFVars.push majFvExpr)
    let prefixDecls := arrAppend (arrAppend paramDeclsImplicit motiveDecls) minorDecls
    let allRecDecls := arrAppend (arrAppend prefixDecls targetIdxDeclsImplicit) #[majorDecl]
    let recType := closeForalls allRecDecls recReturn

    let recUnivArgs : Array Ix.Level := Array.mk (mapNamesToLevels recLevelParams.toList)
    match buildRecursorRulesLoop itemsList targetInd recUnivArgs paramFVars motiveFVars minorFVars
            paramFVarsList prefixDecls minorByCtor targetCtors.toList [] with
    | none => none
    | some rules =>
      let isK : Bool := isKTarget itemsList nParams indSortLvl
      let recName := Name.mkStr targetInd.cnst.name (str% "rec")
      some {
        cnst := {
          name        := recName
          levelParams := recLevelParams
          type        := recType
        }
        all        := indNames
        numParams  := nParams
        numIndices := targetInd.numIndices
        numMotives := nMotives
        numMinors  := minorDecls.size
        rules      := rules
        k          := isK
        isUnsafe   := targetInd.isUnsafe
      }

/-! ## `.recOn` Generation -/

/-- Generate `<Ind>.recOn` by reordering `.rec` binders from
    `[params, motives, minors, indices, major]` to `[params, motives, indices, major, minors]`. -/
def generateRecOn (indName : Ix.Name) (recVal : Ix.RecursorVal) : Option Ix.DefinitionVal :=
  let nParams := recVal.numParams
  let nMotives := recVal.numMotives
  let nMinors := recVal.numMinors
  let nIndices := recVal.numIndices
  let acSize := nParams + nMotives
  let total := acSize + nMinors + nIndices + 1

  let (fvars, decls, body) := openForallTelescope total recVal.cnst.type (str% "ro") 0 #[] #[]
  if fvars.size < total then none
  else
    let recUnivs := Array.mk (mapNamesToLevels recVal.cnst.levelParams.toList)
    let recApp := Expr.mkAppN (Expr.mkConst recVal.cnst.name recUnivs) fvars
    let declsL := decls.toList
    let reordered : Array AuxLocalDecl :=
      Array.mk (listSlice declsL 0 acSize ++
                listSlice declsL (acSize + nMinors) total ++
                listSlice declsL acSize (acSize + nMinors))
    let recOnType := closeForalls reordered body
    let recOnValue := closeLambdas reordered recApp
    let recOnName := Name.mkStr indName (str% "recOn")
    some {
      cnst := {
        name        := recOnName
        levelParams := recVal.cnst.levelParams
        type        := recOnType
      }
      value  := recOnValue
      hints  := .abbrev
      safety := if recVal.isUnsafe then .unsafe else .safe
      all    := #[recOnName]
    }

/-! ## `.casesOn` Generation (Single & Mutual Inductives) -/

def buildCasesOnMinorsLoop (recMinorDeclsL : List AuxLocalDecl) :
    List Ix.ConstructorVal → Nat → List AuxLocalDecl → List Ix.Expr →
    Array AuxLocalDecl × Array Ix.Expr
  | [], _, revDecls, revArgs => (Array.mk revDecls.reverse, Array.mk revArgs.reverse)
  | ctor :: rest, i, revDecls, revArgs =>
    let rMinorDecl := listGetD recMinorDeclsL i default
    let nAllMinorBinders := countForalls 64 rMinorDecl.domain
    let (allFieldFVars, allFieldDecls, minorRet) :=
      openForallTelescope nAllMinorBinders rMinorDecl.domain (str% "cof") (i * 64) #[] #[]
    let nonIhDecls := arraySlice allFieldDecls 0 ctor.numFields
    let nonIhFVars := arraySlice allFieldFVars 0 ctor.numFields
    let coMinorDom := closeForalls nonIhDecls minorRet
    let (coMinFvId, coMinFvExpr) := mkAuxFVar (str% "comin") i
    let coDecl : AuxLocalDecl := {
      fvarId := coMinFvId
      binderName := rMinorDecl.binderName
      domain := coMinorDom
      binderInfo := .default
    }
    let wrapperBody := Expr.mkAppN coMinFvExpr nonIhFVars
    let wrapperLam := closeLambdas allFieldDecls wrapperBody
    buildCasesOnMinorsLoop recMinorDeclsL rest (i + 1) (coDecl :: revDecls) (wrapperLam :: revArgs)

/-- Generate `<Ind>.casesOn` (eliminator without inductive hypotheses, with
    indices and major premise placed before the minor premises). -/
def generateCasesOn (indVal : Ix.InductiveVal) (ctors : Array Ix.ConstructorVal)
    (recVal : Ix.RecursorVal) : Option Ix.DefinitionVal :=
  if recVal.numMotives != 1 then none
  else
    let nParams := recVal.numParams
    let nMinors := ctors.size
    let nIndices := recVal.numIndices
    let acSize := nParams + 1
    let total := acSize + nMinors + nIndices + 1
    let (recFVars, recDecls, recBody) := openForallTelescope total recVal.cnst.type (str% "co") 0 #[] #[]
    if recFVars.size < total then none
    else
      let recDeclsL := recDecls.toList
      let recFVarsL := recFVars.toList
      let paramDecls := Array.mk (listSlice recDeclsL 0 nParams)
      let motiveDecl := listGetD recDeclsL nParams default
      let recMinorDeclsL := listSlice recDeclsL acSize (acSize + nMinors)
      let indexAndMajorDecls := Array.mk (listSlice recDeclsL (acSize + nMinors) total)

      let paramFVars := Array.mk (listSlice recFVarsL 0 nParams)
      let motiveFVar := listGetD recFVarsL nParams (Expr.mkBVar 0)
      let indexAndMajorFVars := Array.mk (listSlice recFVarsL (acSize + nMinors) total)

      let (coMinorDecls, recMinorArgs) :=
        buildCasesOnMinorsLoop recMinorDeclsL ctors.toList 0 [] []

      let finalDecls := arrAppend (arrAppend (arrAppend paramDecls #[motiveDecl]) indexAndMajorDecls) coMinorDecls
      let coType := closeForalls finalDecls recBody
      let recUnivs := Array.mk (mapNamesToLevels recVal.cnst.levelParams.toList)
      let recCall := Expr.mkAppN
        (Expr.mkConst recVal.cnst.name recUnivs)
        (arrAppend (arrAppend (arrAppend paramFVars #[motiveFVar]) recMinorArgs) indexAndMajorFVars)
      let coValue := closeLambdas finalDecls recCall
      let coName := Name.mkStr indVal.cnst.name (str% "casesOn")
      some {
        cnst := {
          name        := coName
          levelParams := recVal.cnst.levelParams
          type        := coType
        }
        value  := coValue
        hints  := .abbrev
        safety := if recVal.isUnsafe then .unsafe else .safe
        all    := #[coName]
      }

/-! ## `._ctorIdx` Generation -/

def buildCtorIdxMinorsLoop (paramFVarsList : List Ix.Expr) :
    List Ix.ConstructorVal → Nat → List Ix.Expr → Array Ix.Expr
  | [], _, revAcc => Array.mk revAcc.reverse
  | ctor :: rest, cidx, revAcc =>
    let ctorAfterParams := applyParamsToType paramFVarsList ctor.cnst.type
    let (_, fieldDecls, _) :=
      openForallTelescope ctor.numFields ctorAfterParams (str% "cif") (cidx * 64) #[] #[]
    let minorLam := closeLambdas fieldDecls (Expr.mkNatLit cidx)
    buildCtorIdxMinorsLoop paramFVarsList rest (cidx + 1) (minorLam :: revAcc)

/-- Generate `<Ind>._ctorIdx` mapping each constructor `c_i` to `i : Nat` via `<Ind>.casesOn`. -/
def generateCtorIdx (indVal : Ix.InductiveVal) (ctors : Array Ix.ConstructorVal)
    (recVal : Ix.RecursorVal) : Option Ix.DefinitionVal :=
  if recVal.cnst.levelParams.size != indVal.cnst.levelParams.size + 1 then none
  else
    let nParams := indVal.numParams
    let nIndices := indVal.numIndices
    let baseUnivs := Array.mk (mapNamesToLevels indVal.cnst.levelParams.toList)
    let (paramFVars, paramDecls, afterParams) :=
      openForallTelescope nParams indVal.cnst.type (str% "cip") 0 #[] #[]
    let paramDeclsImplicit := Array.mk (mapDeclsSetBinderInfo .implicit paramDecls.toList)
    let (idxFVars, idxDecls, _) :=
      openForallTelescope nIndices afterParams (str% "cii") 0 #[] #[]
    let idxDeclsImplicit := Array.mk (mapDeclsSetBinderInfo .implicit idxDecls.toList)
    let indApp := Expr.mkAppN (Expr.mkConst indVal.cnst.name baseUnivs) (arrAppend paramFVars idxFVars)
    let (xFvId, xFvExpr) := mkAuxFVar (str% "cix") 0
    let xDecl : AuxLocalDecl :=
      { fvarId := xFvId, binderName := Name.simple (str% "x"), domain := indApp, binderInfo := .default }

    let natConst := Expr.mkConst (Name.simple (str% "Nat")) #[]
    let allDecls := arrAppend (arrAppend paramDeclsImplicit idxDeclsImplicit) #[xDecl]
    let ctorIdxType := closeForalls allDecls natConst

    let ctorIdxName := Name.mkStr indVal.cnst.name (str% "_ctorIdx")
    if ctors.size ≤ 1 then
      let val := closeLambdas allDecls (Expr.mkNatLit 0)
      some {
        cnst := { name := ctorIdxName, levelParams := indVal.cnst.levelParams, type := ctorIdxType }
        value  := val
        hints  := .abbrev
        safety := if indVal.isUnsafe then .unsafe else .safe
        all    := #[ctorIdxName]
      }
    else
      let casesOnName := Name.mkStr indVal.cnst.name (str% "casesOn")
      let casesOnUnivs := Array.mk (Level.mkSucc Level.mkZero :: baseUnivs.toList)
      let motiveLam := closeLambdas (idxDecls.push xDecl) natConst
      let minorLams := buildCtorIdxMinorsLoop paramFVars.toList ctors.toList 0 []
      let casesOnApp := Expr.mkAppN
        (Expr.mkConst casesOnName casesOnUnivs)
        (arrAppend (arrAppend (arrAppend (arrAppend paramFVars #[motiveLam]) idxFVars) #[xFvExpr]) minorLams)
      let ctorIdxValue := closeLambdas allDecls casesOnApp
      some {
        cnst := { name := ctorIdxName, levelParams := indVal.cnst.levelParams, type := ctorIdxType }
        value  := ctorIdxValue
        hints  := .abbrev
        safety := if indVal.isUnsafe then .unsafe else .safe
        all    := #[ctorIdxName]
      }

/-! ## Structure Field Projection Generation -/

def buildStructProjsLoop
    (indVal : Ix.InductiveVal) (allDecls : Array AuxLocalDecl) (selfFvExpr : Ix.Expr) :
    Nat → Nat → Ix.Expr → List Ix.Name → List Ix.DefinitionVal → Array Ix.DefinitionVal
  | 0, _, _, _, revOut => Array.mk revOut.reverse
  | rem + 1, i, curCtorTy, fNames, revOut =>
    match stripMData curCtorTy with
    | .forallE _ fieldDom restBody _ _ =>
      let projExpr := Expr.mkProj indVal.cnst.name i selfFvExpr
      let nextTy := instantiate1 restBody projExpr
      match fNames with
      | projName :: restNames =>
        let projType := closeForalls allDecls fieldDom
        let projVal := closeLambdas allDecls projExpr
        let defVal : Ix.DefinitionVal := {
          cnst := {
            name        := projName
            levelParams := indVal.cnst.levelParams
            type        := projType
          }
          value  := projVal
          hints  := .abbrev
          safety := if indVal.isUnsafe then .unsafe else .safe
          all    := #[projName]
        }
        buildStructProjsLoop indVal allDecls selfFvExpr rem (i + 1) nextTy restNames (defVal :: revOut)
      | [] =>
        buildStructProjsLoop indVal allDecls selfFvExpr rem (i + 1) nextTy [] revOut
    | _ => Array.mk revOut.reverse

/-- Generate projection definitions `<Struct>.<field_i>` for a single-constructor
    `structure` or `class` using kernel `.proj <Struct> i self` nodes. -/
def generateStructProjections (indVal : Ix.InductiveVal) (ctorVal : Ix.ConstructorVal)
    (fieldNames : Array Ix.Name) (isClass : Bool := false) : Array Ix.DefinitionVal :=
  let nParams := indVal.numParams
  let baseUnivs := Array.mk (mapNamesToLevels indVal.cnst.levelParams.toList)
  let (paramFVars, paramDecls, _) :=
    openForallTelescope nParams indVal.cnst.type (str% "sp") 0 #[] #[]
  let paramDeclsImplicit := Array.mk (mapDeclsSetBinderInfo .implicit paramDecls.toList)
  let structApp := Expr.mkAppN (Expr.mkConst indVal.cnst.name baseUnivs) paramFVars
  let (selfFvId, selfFvExpr) := mkAuxFVar (str% "self") 0
  let selfBi : Lean.BinderInfo := if isClass then .instImplicit else .default
  let selfDecl : AuxLocalDecl :=
    { fvarId := selfFvId, binderName := Name.simple (str% "self"), domain := structApp, binderInfo := selfBi }
  let allDecls := paramDeclsImplicit.push selfDecl
  let curCtorTy := applyParamsToType paramFVars.toList ctorVal.cnst.type
  buildStructProjsLoop indVal allDecls selfFvExpr ctorVal.numFields 0 curCtorTy fieldNames.toList []

/-! ## Complete Auxiliary Suite Registration for an Inductive Block -/

def addCtorsToEnv : List Ix.ConstructorVal → IxElabEnv → IxElabEnv
  | [], env => env
  | ctor :: rest, env => addCtorsToEnv rest (env.addConst (.ctorInfo ctor))

def addIndsAndCtorsLoop : List (Ix.InductiveVal × Array Ix.ConstructorVal) → IxElabEnv → IxElabEnv
  | [], env => env
  | (iv, ctors) :: rest, env =>
    let env := env.addConst (.inductInfo iv)
    let env := addCtorsToEnv ctors.toList env
    addIndsAndCtorsLoop rest env

def addAuxsLoop (canonItems : Array (Ix.InductiveVal × Array Ix.ConstructorVal)) :
    List (Ix.InductiveVal × Array Ix.ConstructorVal) → Nat → IxElabEnv → IxElabEnv
  | [], _, env => env
  | (iv, ctors) :: rest, idx, env =>
    let env' :=
      match generateBlockRecursor canonItems idx env with
      | none => env
      | some recVal =>
        let env := env.addConst (.recInfo recVal)
        let env := match generateRecOn iv.cnst.name recVal with
          | some recOnDef => env.addConst (.defnInfo recOnDef)
          | none => env
        match generateCasesOn iv ctors recVal with
        | none => env
        | some casesOnDef =>
          let env := env.addConst (.defnInfo casesOnDef)
          if env.contains (Name.simple (str% "Nat")) then
            match generateCtorIdx iv ctors recVal with
            | some ctorIdxDef => env.addConst (.defnInfo ctorIdxDef)
            | none => env
          else env
    addAuxsLoop canonItems rest (idx + 1) env'

/-- Register a canonicalized inductive block `(indVal, ctors)` and all of its
    surgery-free auxiliaries (`.rec`, `.recOn`, `.casesOn`, `._ctorIdx`) into `env : IxElabEnv`. -/
def registerCanonicalInductiveBlock (env : IxElabEnv)
    (canonItems : Array (Ix.InductiveVal × Array Ix.ConstructorVal)) : IxElabEnv :=
  let itemsList := canonItems.toList
  let env1 := addIndsAndCtorsLoop itemsList env
  addAuxsLoop canonItems itemsList 0 env1

end Ix.Frontend.AuxDecls
