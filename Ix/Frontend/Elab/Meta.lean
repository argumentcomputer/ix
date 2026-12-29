/-
  Ix.Frontend.Elab.Meta: Pure, deterministic, fuel-bounded kernel and meta-level
  operations for the Ix Frontend:
  - De Bruijn & FVar abstraction/instantiation (`instantiate1`, `abstractFVar`, `mkLambdaFVars`, `mkForallFVars`)
  - Universe level normalization, substitution, and unification (`isLevelDefEq`)
  - Metavariable creation, instantiation, and Miller-pattern occurs-checked assignment
  - Weak-head normal form (`whnf`) supporting β, ζ, δ, ι (recursor), structure projection, and `Nat` reduction
  - Type inference (`inferType`, `ensureSort`, `ensureForall`)
  - Higher-order unification (`isDefEq`)
  - Bounded backtracking typeclass synthesis (`synthInstance?`)
-/
module

public import Ix.Frontend.Elab.Monad

@[expose] public section

namespace Ix.Frontend.Elab

open Ix.Frontend

/-! ## Pure Expression & De Bruijn Utilities -/

/-- Strip outer `.mdata` wrappers from an `Ix.Expr`. -/
def stripMData : Ix.Expr → Ix.Expr
  | .mdata _ e _ => stripMData e
  | e            => e

/-- Decompose `f a₁ ... aₙ` into `(f, #[a₁, ..., aₙ])`, stripping `.mdata` on spine nodes. -/
def getAppFnArgsAux : Ix.Expr → List Ix.Expr → Ix.Expr × Array Ix.Expr
  | .mdata _ e _, acc => getAppFnArgsAux e acc
  | .app f a _, acc   => getAppFnArgsAux f (a :: acc)
  | e, acc            => (e, Array.mk acc)

def getAppFnArgs (e : Ix.Expr) : Ix.Expr × Array Ix.Expr :=
  getAppFnArgsAux e []

def getAppFn : Ix.Expr → Ix.Expr
  | .mdata _ e _ => getAppFn e
  | .app f _ _   => getAppFn f
  | e            => e

def getAppArgs (e : Ix.Expr) : Array Ix.Expr :=
  (getAppFnArgs e).2

/-- True if `e` contains any loose `.bvar i` with `i ≥ cutoff`. -/
def hasLooseBVarsAt : Ix.Expr → Nat → Bool
  | .bvar i _, c        => Nat.ble c i
  | .app f a _, c       => hasLooseBVarsAt f c || hasLooseBVarsAt a c
  | .lam _ t b _ _, c   => hasLooseBVarsAt t c || hasLooseBVarsAt b (c + 1)
  | .forallE _ t b _ _, c => hasLooseBVarsAt t c || hasLooseBVarsAt b (c + 1)
  | .letE _ t v b _ _, c => hasLooseBVarsAt t c || hasLooseBVarsAt v c || hasLooseBVarsAt b (c + 1)
  | .proj _ _ s _, c    => hasLooseBVarsAt s c
  | .mdata _ x _, c     => hasLooseBVarsAt x c
  | _, _                => false

def hasLooseBVars (e : Ix.Expr) : Bool :=
  hasLooseBVarsAt e 0

/-- True if `e` mentions free variable `fvarId`. -/
def containsFVar (fvarId : Ix.Name) : Ix.Expr → Bool
  | .fvar n _           => n == fvarId
  | .app f a _          => containsFVar fvarId f || containsFVar fvarId a
  | .lam _ t b _ _      => containsFVar fvarId t || containsFVar fvarId b
  | .forallE _ t b _ _  => containsFVar fvarId t || containsFVar fvarId b
  | .letE _ t v b _ _   => containsFVar fvarId t || containsFVar fvarId v || containsFVar fvarId b
  | .proj _ _ s _       => containsFVar fvarId s
  | .mdata _ x _        => containsFVar fvarId x
  | _                   => false

/-- Shift loose `.bvar i` (`i ≥ cutoff`) up by `delta`. -/
def liftLooseBVars (e : Ix.Expr) (delta : Nat) (cutoff : Nat := 0) : Ix.Expr :=
  if Nat.beq delta 0 || !hasLooseBVarsAt e cutoff then e else go e cutoff
where
  go : Ix.Expr → Nat → Ix.Expr
    | .bvar i _, c        => if Nat.ble c i then Expr.mkBVar (i + delta) else Expr.mkBVar i
    | .app f a _, c       => Expr.mkApp (go f c) (go a c)
    | .lam nm t b bi _, c => Expr.mkLam nm (go t c) (go b (c + 1)) bi
    | .forallE nm t b bi _, c => Expr.mkForallE nm (go t c) (go b (c + 1)) bi
    | .letE nm t v b nd _, c => Expr.mkLetE nm (go t c) (go v c) (go b (c + 1)) nd
    | .proj nm i s _, c   => Expr.mkProj nm i (go s c)
    | .mdata md x _, c    => Expr.mkMData md (go x c)
    | other, _            => other

/-- Substitute `args` for loose `.bvar (depth + i)` (`i < args.size`, where `bvar depth`
    is replaced by `args[0]`), and lower loose `.bvar`s above `depth + args.size`. -/
def instantiateRevAt (args : Array Ix.Expr) (e : Ix.Expr) (depth : Nat) : Ix.Expr :=
  match e with
  | .bvar i _ =>
    if Nat.ble depth i then
      let idx := i - depth
      match Syntax.listGet? args.toList idx with
      | some arg => liftLooseBVars arg depth
      | none     => Expr.mkBVar (i - args.size)
    else
      e
  | .app f a _       => Expr.mkApp (instantiateRevAt args f depth) (instantiateRevAt args a depth)
  | .lam nm t b bi _ => Expr.mkLam nm (instantiateRevAt args t depth) (instantiateRevAt args b (depth + 1)) bi
  | .forallE nm t b bi _ => Expr.mkForallE nm (instantiateRevAt args t depth) (instantiateRevAt args b (depth + 1)) bi
  | .letE nm t v b nd _ =>
    Expr.mkLetE nm (instantiateRevAt args t depth) (instantiateRevAt args v depth) (instantiateRevAt args b (depth + 1)) nd
  | .proj nm i s _   => Expr.mkProj nm i (instantiateRevAt args s depth)
  | .mdata md x _    => Expr.mkMData md (instantiateRevAt args x depth)
  | other            => other

/-- Substitute `args[0]` for `bvar 0`, `args[1]` for `bvar 1`, etc. -/
def instantiateRev (body : Ix.Expr) (args : Array Ix.Expr) : Ix.Expr :=
  if args.isEmpty then body else instantiateRevAt args body 0

/-- Substitute a single `arg` for loose `.bvar depth` in `e` in a single O(N) pass. -/
def instantiate1At (arg : Ix.Expr) (e : Ix.Expr) (depth : Nat) : Ix.Expr :=
  match e with
  | .bvar i _ =>
    if Nat.beq i depth then
      liftLooseBVars arg depth
    else if Nat.ble (depth + 1) i then
      Expr.mkBVar (i - 1)
    else
      e
  | .app f a _       => Expr.mkApp (instantiate1At arg f depth) (instantiate1At arg a depth)
  | .lam nm t b bi _ => Expr.mkLam nm (instantiate1At arg t depth) (instantiate1At arg b (depth + 1)) bi
  | .forallE nm t b bi _ => Expr.mkForallE nm (instantiate1At arg t depth) (instantiate1At arg b (depth + 1)) bi
  | .letE nm t v b nd _ =>
    Expr.mkLetE nm (instantiate1At arg t depth) (instantiate1At arg v depth) (instantiate1At arg b (depth + 1)) nd
  | .proj nm i s _   => Expr.mkProj nm i (instantiate1At arg s depth)
  | .mdata md x _    => Expr.mkMData md (instantiate1At arg x depth)
  | other            => other

/-- Substitute `arg` for `bvar 0` in `body`. -/
def instantiate1 (body : Ix.Expr) (arg : Ix.Expr) : Ix.Expr :=
  instantiate1At arg body 0

/-- Replace free variable `fvarId` in `e` with `bvar depth` (lifting existing loose `bvar ≥ depth` by 1)
    in a single O(N) pass. -/
def abstractFVarAt (fvarId : Ix.Name) (e : Ix.Expr) (d : Nat) : Ix.Expr :=
  match e with
  | .bvar i _ =>
    if Nat.ble d i then Expr.mkBVar (i + 1) else e
  | .fvar n _ =>
    if n == fvarId then Expr.mkBVar d else e
  | .app f a _       => Expr.mkApp (abstractFVarAt fvarId f d) (abstractFVarAt fvarId a d)
  | .lam nm t b bi _ => Expr.mkLam nm (abstractFVarAt fvarId t d) (abstractFVarAt fvarId b (d + 1)) bi
  | .forallE nm t b bi _ => Expr.mkForallE nm (abstractFVarAt fvarId t d) (abstractFVarAt fvarId b (d + 1)) bi
  | .letE nm t v b nd _ =>
    Expr.mkLetE nm (abstractFVarAt fvarId t d) (abstractFVarAt fvarId v d) (abstractFVarAt fvarId b (d + 1)) nd
  | .proj nm i s _   => Expr.mkProj nm i (abstractFVarAt fvarId s d)
  | .mdata md x _    => Expr.mkMData md (abstractFVarAt fvarId x d)
  | other            => other

def abstractFVar (fvarId : Ix.Name) (body : Ix.Expr) : Ix.Expr :=
  abstractFVarAt fvarId body 0

/-- Find the 0-based index of `target` in `xs`. -/
def findNameIdx? : List Ix.Name → Ix.Name → Nat → Option Nat
  | [], _, _ => none
  | x :: xs, target, idx =>
    if x == target then some idx else findNameIdx? xs target (idx + 1)

/-- Simultaneously abstract a reversed list of binder FVars `revFVars = [f_{k-1}, ..., f_0]`
    (where `f_{k-1}` is innermost -> `bvar d`, and `f_0` is outermost -> `bvar (d + k - 1)`)
    in a single O(N) pass. -/
def abstractFVarsRevAt (revFVars : List Ix.Name) (numFVars : Nat) (e : Ix.Expr) (d : Nat) : Ix.Expr :=
  if Nat.beq numFVars 0 then e else go e d
where
  go : Ix.Expr → Nat → Ix.Expr
    | ex@(.bvar i _), c =>
      if Nat.ble c i then Expr.mkBVar (i + numFVars) else ex
    | ex@(.fvar n _), c =>
      match findNameIdx? revFVars n 0 with
      | some idx => Expr.mkBVar (c + idx)
      | none     => ex
    | .app f a _, c          => Expr.mkApp (go f c) (go a c)
    | .lam nm t b bi _, c    => Expr.mkLam nm (go t c) (go b (c + 1)) bi
    | .forallE nm t b bi _, c => Expr.mkForallE nm (go t c) (go b (c + 1)) bi
    | .letE nm t v b nd _, c => Expr.mkLetE nm (go t c) (go v c) (go b (c + 1)) nd
    | .proj nm i s _, c      => Expr.mkProj nm i (go s c)
    | .mdata md x _, c       => Expr.mkMData md (go x c)
    | other, _               => other

/-- Replace simultaneous FVars `fvars[i]` with `vals[i]` in `e`. -/
def replaceFVars (e : Ix.Expr) (fvars : Array Ix.Name) (vals : Array Ix.Expr) : Ix.Expr :=
  if fvars.isEmpty then e else go e
where
  go : Ix.Expr → Ix.Expr
    | ex@(.fvar n _) =>
      match fvars.idxOf? n with
      | some idx => vals.getD idx ex
      | none     => ex
    | .app f a _          => Expr.mkApp (go f) (go a)
    | .lam nm t b bi _    => Expr.mkLam nm (go t) (go b) bi
    | .forallE nm t b bi _ => Expr.mkForallE nm (go t) (go b) bi
    | .letE nm t v b nd _ => Expr.mkLetE nm (go t) (go v) (go b) nd
    | .proj nm i s _      => Expr.mkProj nm i (go s)
    | .mdata md x _       => Expr.mkMData md (go x)
    | other               => other

/-- Replace constant names (and `.proj` structure type names) in `e` according to `map`. -/
def replaceConstNames (map : NameMap Ix.Name) (e : Ix.Expr) : Ix.Expr :=
  if map.isEmpty then e else go e
where
  go : Ix.Expr → Ix.Expr
    | .const nm us _      => Expr.mkConst ((map.get? nm).getD nm) us
    | .app f a _          => Expr.mkApp (go f) (go a)
    | .lam nm t b bi _    => Expr.mkLam nm (go t) (go b) bi
    | .forallE nm t b bi _ => Expr.mkForallE nm (go t) (go b) bi
    | .letE nm t v b nd _ => Expr.mkLetE nm (go t) (go v) (go b) nd
    | .proj nm i s _      => Expr.mkProj ((map.get? nm).getD nm) i (go s)
    | .mdata md x _       => Expr.mkMData md (go x)
    | other               => other

/-- Close a reversed list of non-let `LocalDecl`s around `absBody` in O(K) binder allocations,
    abstracting each binder's domain type once against its outer prefix. -/
def closeLambdaDeclsRev : List LocalDecl → List Ix.Name → Nat → Ix.Expr → Ix.Expr
  | [], _, _, acc => acc
  | decl :: restDecls, _ :: outerRevFVars, outerCount, acc =>
    let bName := if Name.isAnonymous decl.userName then Name.simple (str% "x") else decl.userName
    let absDom := abstractFVarsRevAt outerRevFVars outerCount decl.type 0
    let acc' := Expr.mkLamContract bName absDom acc decl.binderInfo decl.contract
    closeLambdaDeclsRev restDecls outerRevFVars (outerCount - 1) acc'
  | _, _, _, acc => acc

/-- Close a reversed list of non-let `LocalDecl`s into a `.forallE` telescope in O(K) steps,
    abstracting each binder's domain type once against its outer prefix. -/
def closeForallDeclsRev (retContract : Ixon.ValueContract) :
    List LocalDecl → List Ix.Name → Nat → Bool → Ix.Expr → Ix.Expr
  | [], _, _, _, acc => acc
  | decl :: restDecls, _ :: outerRevFVars, outerCount, isInnermost, acc =>
    let bName := if Name.isAnonymous decl.userName then Name.simple (str% "x") else decl.userName
    let absDom := abstractFVarsRevAt outerRevFVars outerCount decl.type 0
    let resContract : Ixon.ValueContract := if isInnermost then retContract else .shared
    let acc' := Expr.mkForallContract bName absDom acc decl.binderInfo decl.contract resContract
    closeForallDeclsRev retContract restDecls outerRevFVars (outerCount - 1) false acc'
  | _, _, _, _, acc => acc

/-- First-order lookup of `fvars` into `(revDecls, revIds, allNoVal)`. -/
def collectLocalDeclsRev (lctx : LocalContext) :
    List Ix.Name → List LocalDecl → List Ix.Name → Bool →
    List LocalDecl × List Ix.Name × Bool
  | [], revDs, revIds, allNone => (revDs, revIds, allNone)
  | fv :: rest, revDs, revIds, allNone =>
    match lctx.findFVar? fv with
    | none => collectLocalDeclsRev lctx rest revDs revIds allNone
    | some d =>
      let isNone := match d.value? with | none => true | some _ => false
      collectLocalDeclsRev lctx rest (d :: revDs) (d.fvarId :: revIds) (allNone && isNone)

/-- Close a list of FVar IDs into a telescope of `.lam` / `.letE` binders using `lctx`. -/
def mkLambdaFVarsList (lctx : LocalContext) (fvars : List Ix.Name) (body : Ix.Expr) : Ix.Expr :=
  let (revDecls, revIds, allNone) := collectLocalDeclsRev lctx fvars [] [] true
  if allNone then
    let k := revIds.length
    let absBody := abstractFVarsRevAt revIds k body 0
    closeLambdaDeclsRev revDecls revIds (k - 1) absBody
  else
    let rec go : List Ix.Name → Ix.Expr → Ix.Expr
      | [], b => b
      | fvarId :: rest, b =>
        let acc := go rest b
        match lctx.findFVar? fvarId with
        | none => acc
        | some decl =>
          let bName := if Name.isAnonymous decl.userName then Name.simple (str% "x") else decl.userName
          let absBody := abstractFVar fvarId acc
          match decl.value? with
          | some val =>
            let letKind := decl.letKind?.getD .value
            let nonDep := decl.nonDep || !containsFVar fvarId acc
            Expr.mkLetContract bName decl.type val absBody nonDep decl.contract letKind
          | none =>
            Expr.mkLamContract bName decl.type absBody decl.binderInfo decl.contract
    go fvars body

/-- Close an array of FVar IDs into a telescope of `.lam` / `.letE` binders using `lctx`,
    attaching `ix.contract` metadata frames whenever a binder has non-default substructural contract. -/
def mkLambdaFVars (fvars : Array Ix.Name) (body : Ix.Expr) : IxElabM Ix.Expr := do
  if fvars.isEmpty then return body
  let ctx ← read
  return mkLambdaFVarsList ctx.lctx fvars.toList body

/-- Close a list of FVar IDs into a telescope of `.forallE` / `.letE` binders using `lctx`. -/
def mkForallFVarsList (lctx : LocalContext) (retContract : Ixon.ValueContract)
    (fvars : List Ix.Name) (body : Ix.Expr) : Ix.Expr :=
  let (revDecls, revIds, allNone) := collectLocalDeclsRev lctx fvars [] [] true
  if allNone then
    let k := revIds.length
    let absBody := abstractFVarsRevAt revIds k body 0
    closeForallDeclsRev retContract revDecls revIds (k - 1) true absBody
  else
    let rec go : List Ix.Name → Ix.Expr → Ix.Expr
      | [], b => b
      | fvarId :: rest, b =>
        let acc := go rest b
        let resContract : Ixon.ValueContract := match rest with
          | [] => retContract
          | _  => .shared
        match lctx.findFVar? fvarId with
        | none => acc
        | some decl =>
          let bName := if Name.isAnonymous decl.userName then Name.simple (str% "x") else decl.userName
          let absBody := abstractFVar fvarId acc
          match decl.value? with
          | some val =>
            let letKind := decl.letKind?.getD .value
            let nonDep := decl.nonDep || !containsFVar fvarId acc
            Expr.mkLetContract bName decl.type val absBody nonDep decl.contract letKind
          | none =>
            Expr.mkForallContract bName decl.type absBody decl.binderInfo decl.contract resContract
    go fvars body

/-- Close an array of FVar IDs into a telescope of `.forallE` / `.letE` binders using `lctx`,
    attaching `ix.contract` metadata frames for binder contracts and `retContract` on the innermost arrow. -/
def mkForallFVars (fvars : Array Ix.Name) (body : Ix.Expr)
    (retContract : Ixon.ValueContract := .shared) : IxElabM Ix.Expr := do
  if fvars.isEmpty then return body
  let ctx ← read
  return mkForallFVarsList ctx.lctx retContract fvars.toList body

/-! ## Universe Level Operations & Unification -/

/-- Proof-free lookup of universe parameter `n` in parallel lists `(params, lvls)`. -/
def lookupLevelParam : List Ix.Name → List Ix.Level → Ix.Name → Option Ix.Level
  | p :: ps, v :: vs, n => if p == n then some v else lookupLevelParam ps vs n
  | _, _, _             => none

/-- Substitute universe parameter names `params` with `lvls` in `u`. -/
def substLevelParamsList (params : List Ix.Name) (lvls : List Ix.Level) : Ix.Level → Ix.Level
  | .zero h     => .zero h
  | .succ x _   => Level.mkSucc (substLevelParamsList params lvls x)
  | .max x y _  => Level.mkMax (substLevelParamsList params lvls x) (substLevelParamsList params lvls y)
  | .imax x y _ => Level.mkIMax (substLevelParamsList params lvls x) (substLevelParamsList params lvls y)
  | l@(.param n _) =>
    match lookupLevelParam params lvls n with
    | some v => v
    | none   => l
  | l@(.mvar _ _) => l

def substLevelParams (params : Array Ix.Name) (lvls : Array Ix.Level) (u : Ix.Level) : Ix.Level :=
  substLevelParamsList params.toList lvls.toList u

/-- Substitute universe parameter names `params` with `lvls` throughout an `Ix.Expr`. -/
def substLevelParamsListMap (pList : List Ix.Name) (lList : List Ix.Level) : List Ix.Level → List Ix.Level
  | [] => []
  | u :: us => substLevelParamsList pList lList u :: substLevelParamsListMap pList lList us

def substExprLevelParams (params : Array Ix.Name) (lvls : Array Ix.Level) (e : Ix.Expr) : Ix.Expr :=
  match params.toList, lvls.toList with
  | [], _ | _, [] => e
  | pList, lList =>
    let rec go : Ix.Expr → Ix.Expr
      | .sort u _           => Expr.mkSort (substLevelParamsList pList lList u)
      | c@(.const nm us _)  =>
        match us.toList with
        | []  => c
        | uls => Expr.mkConst nm (Array.mk (substLevelParamsListMap pList lList uls))
      | .app f a _          => Expr.mkApp (go f) (go a)
      | .lam nm t b bi _    => Expr.mkLam nm (go t) (go b) bi
      | .forallE nm t b bi _ => Expr.mkForallE nm (go t) (go b) bi
      | .letE nm t v b nd _ => Expr.mkLetE nm (go t) (go v) (go b) nd
      | .proj nm i s _      => Expr.mkProj nm i (go s)
      | .mdata md x _       => Expr.mkMData md (go x)
      | other               => other
    go e

/-- True if universe level `u` contains any `.mvar`. -/
def hasLevelMVar : Ix.Level → Bool
  | .zero _ | .param _ _ => false
  | .mvar _ _   => true
  | .succ x _   => hasLevelMVar x
  | .max x y _  => hasLevelMVar x || hasLevelMVar y
  | .imax x y _ => hasLevelMVar x || hasLevelMVar y

def listAnyLevelMVar : List Ix.Level → Bool
  | [] => false
  | u :: us => if hasLevelMVar u then true else listAnyLevelMVar us

/-- True if expression `e` contains any expression `.mvar`. -/
def hasExprMVar : Ix.Expr → Bool
  | .mvar _ _ => true
  | .app f a _ => hasExprMVar f || hasExprMVar a
  | .lam _ t b _ _ => hasExprMVar t || hasExprMVar b
  | .forallE _ t b _ _ => hasExprMVar t || hasExprMVar b
  | .letE _ t v b _ _ => hasExprMVar t || hasExprMVar v || hasExprMVar b
  | .proj _ _ s _ => hasExprMVar s
  | .mdata _ x _ => hasExprMVar x
  | _ => false

/-- True if expression `e` contains any expression `.mvar` or universe level `.mvar`. -/
def hasExprOrLevelMVar : Ix.Expr → Bool
  | .bvar _ _ | .fvar _ _ | .lit _ _ => false
  | .mvar _ _          => true
  | .sort u _          => hasLevelMVar u
  | .const _ us _      => listAnyLevelMVar us.toList
  | .app f a _         => hasExprOrLevelMVar f || hasExprOrLevelMVar a
  | .lam _ t b _ _     => hasExprOrLevelMVar t || hasExprOrLevelMVar b
  | .forallE _ t b _ _ => hasExprOrLevelMVar t || hasExprOrLevelMVar b
  | .letE _ t v b _ _  => hasExprOrLevelMVar t || hasExprOrLevelMVar v || hasExprOrLevelMVar b
  | .proj _ _ s _      => hasExprOrLevelMVar s
  | .mdata _ x _       => hasExprOrLevelMVar x

/-- Pure first-order level metavariable instantiation (zero `IxElabM` closure overhead). -/
def instantiateLevelMVarsPure (mctx : MetavarContext) : Nat → Ix.Level → Ix.Level
  | 0, u => u
  | fuel + 1, u =>
    match u with
    | .zero _ | .param _ _ => u
    | .succ x _ => Level.mkSucc (instantiateLevelMVarsPure mctx fuel x)
    | .max x y _ => Level.mkMax (instantiateLevelMVarsPure mctx fuel x) (instantiateLevelMVarsPure mctx fuel y)
    | .imax x y _ => Level.mkIMax (instantiateLevelMVarsPure mctx fuel x) (instantiateLevelMVarsPure mctx fuel y)
    | .mvar id _ =>
      match mctx.getLevelAssignment? id with
      | some assigned =>
        if hasLevelMVar assigned then instantiateLevelMVarsPure mctx fuel assigned else assigned
      | none => u

/-- Helper for `instantiateLevelMVars` (assumes `u` contains at least one level mvar). -/
@[inline] def instantiateLevelMVarsCore (fuel : Nat) (u : Ix.Level) : IxElabM Ix.Level :=
  fun _ st => .ok (instantiateLevelMVarsPure st.mctx fuel u) st

/-- Instantiate assigned level metavariables in `u` (structurally recursive on `fuel`). -/
@[inline] def instantiateLevelMVars (fuel : Nat) (u : Ix.Level) : IxElabM Ix.Level :=
  fun _ st =>
    if !hasLevelMVar u || st.mctx.lvlAssigns.isEmpty then .ok u st
    else .ok (instantiateLevelMVarsPure st.mctx fuel u) st

/-- Smart `max` constructor on already-normalized levels. -/
def mkMaxNorm (a b : Ix.Level) : Ix.Level :=
  if a == b then a
  else match a, b with
    | .zero _, _ => b
    | _, .zero _ => a
    | .succ x _, .succ y _ => Level.mkSucc (mkMaxNorm x y)
    | _, _ => Level.mkMax a b

/-- Smart `imax` constructor on already-normalized levels. -/
def mkIMaxNorm (a b : Ix.Level) : Ix.Level :=
  match b with
  | .zero _ => b
  | .succ _ _ => mkMaxNorm a b
  | _ =>
    if a == b then a
    else match a with
      | .zero _ | .succ (.zero _) _ => b
      | _ => Level.mkIMax a b

/-- Simplify `max` and `imax` universe levels where statically reducible. -/
def normalizeLevel : Ix.Level → Ix.Level
  | .zero h => .zero h
  | .succ x _ => Level.mkSucc (normalizeLevel x)
  | .max a b _ => mkMaxNorm (normalizeLevel a) (normalizeLevel b)
  | .imax a b _ => mkIMaxNorm (normalizeLevel a) (normalizeLevel b)
  | u => u

/-- Check whether `uvarId` occurs in `u`. -/
def occursLevelMVar (uvarId : Ix.Name) : Ix.Level → Bool
  | .zero _ | .param _ _ => false
  | .succ x _   => occursLevelMVar uvarId x
  | .max x y _  => occursLevelMVar uvarId x || occursLevelMVar uvarId y
  | .imax x y _ => occursLevelMVar uvarId x || occursLevelMVar uvarId y
  | .mvar id _  => id == uvarId

/-- True if `nm` is an unassigned `Type*` / `Sort*` level metavariable (`_ustar.<n>`). -/
def isTypeStarLevelMVarName : Ix.Name → Bool
  | .num (.str (.anonymous _) s _) _ _ => s == (str% "_ustar")
  | _ => false

/-- Pure first-order universe level unification (zero `IxElabM` closures). -/
def isLevelDefEqPure (st : ElabState) : Nat → Ix.Level → Ix.Level → Bool × ElabState
  | 0, u, v => (normalizeLevel u == normalizeLevel v, st)
  | fuel + 1, u, v =>
    let u := normalizeLevel (if !hasLevelMVar u || st.mctx.lvlAssigns.isEmpty then u else instantiateLevelMVarsPure st.mctx 32 u)
    let v := normalizeLevel (if !hasLevelMVar v || st.mctx.lvlAssigns.isEmpty then v else instantiateLevelMVarsPure st.mctx 32 v)
    if u == v then (true, st)
    else match u, v with
    | .mvar id1 _, .mvar id2 _ =>
      -- Preserve `_ustar.*` wildcard tags when unifying with regular `_uvar.*` level mvars
      -- so `Type*`/`Sort*`/`{α}` declarations promote cleanly instead of losing their tag!
      if isTypeStarLevelMVarName id1 && !isTypeStarLevelMVarName id2 then
        (true, { st with mctx := st.mctx.assignLevel id2 u })
      else
        (true, { st with mctx := st.mctx.assignLevel id1 v })
    | .mvar id _, _ =>
      if occursLevelMVar id v then (false, st)
      else (true, { st with mctx := st.mctx.assignLevel id v })
    | _, .mvar id _ =>
      if occursLevelMVar id u then (false, st)
      else (true, { st with mctx := st.mctx.assignLevel id u })
    | .succ a _, .succ b _ =>
      isLevelDefEqPure st fuel a b
    | .max a1 a2 _, .max b1 b2 _ =>
      let (ok1, st1) := isLevelDefEqPure st fuel a1 b1
      if ok1 then isLevelDefEqPure st1 fuel a2 b2 else (false, st1)
    | .imax a1 a2 _, .imax b1 b2 _ =>
      let (ok1, st1) := isLevelDefEqPure st fuel a1 b1
      if ok1 then isLevelDefEqPure st1 fuel a2 b2 else (false, st1)
    | _, _ => (false, st)

/-- Unify two universe levels `u` and `v`, assigning level metavariables when needed. -/
@[inline] def isLevelDefEq (fuel : Nat) (u v : Ix.Level) : IxElabM Bool :=
  fun _ st =>
    let (ok, st') := isLevelDefEqPure st fuel u v
    .ok ok st'

/-- Pure first-order fresh level mvar allocator. -/
@[inline] def mkFreshLevelMVarPure (st : ElabState) : Ix.Level × ElabState :=
  let (id, st') := mkFreshNamePure st (str% "_uvar")
  (Level.mkMVar id, st')

/-- Pure first-order fresh level mvar allocator specifically for `Type*` / `Sort*` / `Type _` / `Sort _`
    universe wildcards, which unify if constrained and otherwise generalize into fresh universe
    parameters `u_1, u_2, ...` at declaration finalization (without affecting strict `_uvar` checks). -/
@[inline] def mkFreshTypeStarLevelMVarPure (st : ElabState) : Ix.Level × ElabState :=
  let (id, st') := mkFreshNamePure st (str% "_ustar")
  (Level.mkMVar id, st')

/-- Pure first-order fresh expression mvar allocator. -/
@[inline] def mkFreshExprMVarPure (ctx : ElabContext) (st : ElabState)
    (type : Ix.Expr) (userName : Ix.Name := Name.mkAnon) : Ix.Expr × ElabState :=
  let (mvarId, st1) := mkFreshNamePure st (str% "_mvar")
  let decl : MetavarDecl := { mvarId, userName, lctx := ctx.lctx, type }
  (Expr.mkMVar mvarId, { st1 with mctx := st1.mctx.addExprMVarDecl decl })

/-- Create a fresh universe level metavariable `?u`. -/
@[inline] def mkFreshLevelMVar : IxElabM Ix.Level :=
  fun _ st =>
    let (u, st') := mkFreshLevelMVarPure st
    .ok u st'

/-- Create a fresh `Type*` / `Sort*` level metavariable `?ustar`. -/
@[inline] def mkFreshTypeStarLevelMVar : IxElabM Ix.Level :=
  fun _ st =>
    let (u, st') := mkFreshTypeStarLevelMVarPure st
    .ok u st'

/-- Create a fresh expression metavariable `?m : type` in the current `LocalContext`. -/
@[inline] def mkFreshExprMVar (type : Ix.Expr) (userName : Ix.Name := Name.mkAnon) : IxElabM Ix.Expr :=
  fun ctx st =>
    let (m, st') := mkFreshExprMVarPure ctx st type userName
    .ok m st'

def instNormLevelsPure (mctx : MetavarContext) : List Ix.Level → List Ix.Level
  | [] => []
  | u :: us =>
    let u' := if hasLevelMVar u then normalizeLevel (instantiateLevelMVarsPure mctx 32 u) else u
    u' :: instNormLevelsPure mctx us

/-- Pure first-order expression metavariable instantiation (zero `IxElabM` / `List.mapM` overhead). -/
def instantiateMVarsPure (mctx : MetavarContext) : Nat → Ix.Expr → Ix.Expr
  | 0, e => e
  | fuel + 1, e =>
    match e with
    | .bvar _ _ | .fvar _ _ | .lit _ _ => e
    | .sort u _ =>
      if !hasLevelMVar u || mctx.lvlAssigns.isEmpty then e
      else Expr.mkSort (normalizeLevel (instantiateLevelMVarsPure mctx 32 u))
    | .const nm us _ =>
      if mctx.lvlAssigns.isEmpty || !(listAnyLevelMVar us.toList) then e
      else
        Expr.mkConst nm (Array.mk (instNormLevelsPure mctx us.toList))
    | .mvar id _ =>
      match mctx.getExprAssignment? id with
      | some val =>
        if hasExprOrLevelMVar val then instantiateMVarsPure mctx fuel val else val
      | none =>
        match mctx.getDelayedAssignment? id with
        | some d =>
          let inner := instantiateMVarsPure mctx fuel (Expr.mkMVar d.pendingMVar)
          let closed := mkLambdaFVarsList d.lctx d.fvars inner
          if hasExprOrLevelMVar closed then instantiateMVarsPure mctx fuel closed else closed
        | none => e
    | .app f a _ =>
      Expr.mkApp (instantiateMVarsPure mctx fuel f) (instantiateMVarsPure mctx fuel a)
    | .lam nm t b bi _ =>
      Expr.mkLam nm (instantiateMVarsPure mctx fuel t) (instantiateMVarsPure mctx fuel b) bi
    | .forallE nm t b bi _ =>
      Expr.mkForallE nm (instantiateMVarsPure mctx fuel t) (instantiateMVarsPure mctx fuel b) bi
    | .letE nm t v b nd _ =>
      Expr.mkLetE nm (instantiateMVarsPure mctx fuel t) (instantiateMVarsPure mctx fuel v) (instantiateMVarsPure mctx fuel b) nd
    | .proj nm i s _ =>
      Expr.mkProj nm i (instantiateMVarsPure mctx fuel s)
    | .mdata md x _ =>
      Expr.mkMData md (instantiateMVarsPure mctx fuel x)

/-- Single bottom-up pass for `instantiateMVars` without repeating `hasExprOrLevelMVar` at internal nodes. -/
@[inline] def instantiateMVarsCore (fuel : Nat) (e : Ix.Expr) : IxElabM Ix.Expr :=
  fun _ st => .ok (instantiateMVarsPure st.mctx fuel e) st

/-- Instantiate assigned expression and universe level metavariables throughout `e`. -/
@[inline] def instantiateMVars (fuel : Nat) (e : Ix.Expr) : IxElabM Ix.Expr :=
  fun _ st =>
    if st.mctx.exprAssigns.isEmpty && st.mctx.lvlAssigns.isEmpty && st.mctx.delayedAssigns.isEmpty then .ok e st
    else if !hasExprOrLevelMVar e then .ok e st
    else .ok (instantiateMVarsPure st.mctx fuel e) st

/-- Check whether `mvarId` occurs in `e` (returns `true` if `mvarId` occurs). -/
def occursCheckMVar (mvarId : Ix.Name) : Ix.Expr → Bool
  | .mvar id _          => id == mvarId
  | .app f a _          => occursCheckMVar mvarId f || occursCheckMVar mvarId a
  | .lam _ t b _ _      => occursCheckMVar mvarId t || occursCheckMVar mvarId b
  | .forallE _ t b _ _  => occursCheckMVar mvarId t || occursCheckMVar mvarId b
  | .letE _ t v b _ _   => occursCheckMVar mvarId t || occursCheckMVar mvarId v || occursCheckMVar mvarId b
  | .proj _ _ s _       => occursCheckMVar mvarId s
  | .mdata _ x _        => occursCheckMVar mvarId x
  | _                   => false

/-- Collect any unassigned level metavariables in `u` and replace them with `.zero`
    (used when finalizing top-level declarations if a level mvar remained unconstrained). -/
def defaultUnassignedLevelMVars : Ix.Level → Ix.Level
  | .zero h     => .zero h
  | .param n h  => .param n h
  | .mvar _ _   => Level.mkZero
  | .succ x _   => Level.mkSucc (defaultUnassignedLevelMVars x)
  | .max x y _  => normalizeLevel (Level.mkMax (defaultUnassignedLevelMVars x) (defaultUnassignedLevelMVars y))
  | .imax x y _ => normalizeLevel (Level.mkIMax (defaultUnassignedLevelMVars x) (defaultUnassignedLevelMVars y))

def defaultUnassignedLevelsList : List Ix.Level → List Ix.Level
  | [] => []
  | u :: us => defaultUnassignedLevelMVars u :: defaultUnassignedLevelsList us

/-- True if `e` contains any universe level metavariable (`.mvar`). -/
def hasExprLevelMVar : Ix.Expr → Bool
  | .sort u _          => hasLevelMVar u
  | .const _ us _      => listAnyLevelMVar us.toList
  | .app f a _         => hasExprLevelMVar f || hasExprLevelMVar a
  | .lam _ t b _ _     => hasExprLevelMVar t || hasExprLevelMVar b
  | .forallE _ t b _ _ => hasExprLevelMVar t || hasExprLevelMVar b
  | .letE _ t v b _ _  => hasExprLevelMVar t || hasExprLevelMVar v || hasExprLevelMVar b
  | .proj _ _ s _      => hasExprLevelMVar s
  | .mdata _ x _       => hasExprLevelMVar x
  | _                  => false

def defaultUnassignedExprLevelMVarsCore : Ix.Expr → Ix.Expr
  | .sort u _           => Expr.mkSort (defaultUnassignedLevelMVars u)
  | c@(.const nm us _)  =>
    match us.toList with
    | []  => c
    | uls => Expr.mkConst nm (Array.mk (defaultUnassignedLevelsList uls))
  | .app f a _          => Expr.mkApp (defaultUnassignedExprLevelMVarsCore f) (defaultUnassignedExprLevelMVarsCore a)
  | .lam nm t b bi _    => Expr.mkLam nm (defaultUnassignedExprLevelMVarsCore t) (defaultUnassignedExprLevelMVarsCore b) bi
  | .forallE nm t b bi _ => Expr.mkForallE nm (defaultUnassignedExprLevelMVarsCore t) (defaultUnassignedExprLevelMVarsCore b) bi
  | .letE nm t v b nd _ => Expr.mkLetE nm (defaultUnassignedExprLevelMVarsCore t) (defaultUnassignedExprLevelMVarsCore v) (defaultUnassignedExprLevelMVarsCore b) nd
  | .proj nm i s _      => Expr.mkProj nm i (defaultUnassignedExprLevelMVarsCore s)
  | .mdata md x _       => Expr.mkMData md (defaultUnassignedExprLevelMVarsCore x)
  | other               => other

def defaultUnassignedExprLevelMVars (e : Ix.Expr) : Ix.Expr :=
  if !hasExprLevelMVar e then e else defaultUnassignedExprLevelMVarsCore e

def natToStrDigitsAux : Nat → Nat → List Char → String
  | 0, _, acc => String.ofList acc
  | _ + 1, n, acc =>
    let d := Char.ofNat (48 + n % 10)
    if n < 10 then String.ofList (d :: acc)
    else natToStrDigitsAux n (n / 10) (d :: acc)

def natToStrSimple (n : Nat) : String :=
  if n == 0 then str% "0" else natToStrDigitsAux (n + 1) n []

def collectTypeStarLevelAux : Ix.Level → List Ix.Name → List Ix.Name
  | .mvar id _, acc =>
    if isTypeStarLevelMVarName id && !acc.contains id then id :: acc else acc
  | .succ x _, acc => collectTypeStarLevelAux x acc
  | .max x y _, acc => collectTypeStarLevelAux y (collectTypeStarLevelAux x acc)
  | .imax x y _, acc => collectTypeStarLevelAux y (collectTypeStarLevelAux x acc)
  | _, acc => acc

def collectTypeStarLevelsList : List Ix.Level → List Ix.Name → List Ix.Name
  | [], acc => acc
  | u :: us, acc => collectTypeStarLevelsList us (collectTypeStarLevelAux u acc)

def collectTypeStarExprAux : Ix.Expr → List Ix.Name → List Ix.Name
  | .sort u _, acc => collectTypeStarLevelAux u acc
  | .const _ us _, acc => collectTypeStarLevelsList us.toList acc
  | .app f a _, acc => collectTypeStarExprAux a (collectTypeStarExprAux f acc)
  | .lam _ t b _ _, acc => collectTypeStarExprAux b (collectTypeStarExprAux t acc)
  | .forallE _ t b _ _, acc => collectTypeStarExprAux b (collectTypeStarExprAux t acc)
  | .letE _ t v b _ _, acc =>
    collectTypeStarExprAux b (collectTypeStarExprAux v (collectTypeStarExprAux t acc))
  | .proj _ _ s _, acc => collectTypeStarExprAux s acc
  | .mdata _ x _, acc => collectTypeStarExprAux x acc
  | _, acc => acc

def freshUnivParamNameLoop (used : List Ix.Name) : Nat → Nat → Ix.Name
  | 0, k => Name.simple (strAppendPure (str% "u_") (natToStrSimple k))
  | rem + 1, k =>
    let cand := Name.simple (strAppendPure (str% "u_") (natToStrSimple k))
    if used.contains cand then freshUnivParamNameLoop used rem (k + 1) else cand

def assignTypeStarLoop (used : List Ix.Name) :
    List Ix.Name → Nat → MetavarContext → List Ix.Name →
    MetavarContext × List Ix.Name
  | [], _, mctx, revNew => (mctx, revNew.reverse)
  | mvId :: rest, k, mctx, revNew =>
    let pName := freshUnivParamNameLoop (used ++ revNew) 64 k
    let mctx' := mctx.assignLevel mvId (Level.mkParam pName)
    assignTypeStarLoop used rest (k + 1) mctx' (pName :: revNew)

/-- Promote any remaining unassigned `Type*` / `Sort*` level metavariables (`_ustar.*`)
    in `e` into fresh universe parameters `u_1, u_2, ...` added to `st.autoBoundUnivs`,
    leaving strict `_uvar.*` level metavariables untouched! -/
def promoteTypeStarLevelMVarsPure (existingUnivs : List Ix.Name) (st : ElabState) (e : Ix.Expr) :
    Ix.Expr × ElabState :=
  let e0 := if !hasExprLevelMVar e then e else instantiateMVarsPure st.mctx 32 e
  if !hasExprLevelMVar e0 then (e0, st)
  else
    let stars := (collectTypeStarExprAux e0 []).reverse
    if stars.isEmpty then (e0, st)
    else
      let used := existingUnivs ++ st.autoBoundUnivs
      let (mctx', newParams) := assignTypeStarLoop used stars 1 st.mctx []
      let st' : ElabState := match st with
        | ⟨env, _, nextId, autoUnivs, lcs⟩ => ⟨env, mctx', nextId, autoUnivs ++ newParams, lcs⟩
      (instantiateMVarsPure mctx' 32 e0, st')

/-- Monadic wrapper for `promoteTypeStarLevelMVarsPure`. -/
def promoteTypeStarLevelMVars (existingUnivs : List Ix.Name) (e : Ix.Expr) : IxElabM Ix.Expr :=
  fun _ st =>
    let (e', st') := promoteTypeStarLevelMVarsPure existingUnivs st e
    .ok e' st'

/-! ## Weak-Head Normal Form (`whnf`) -/

/-- Decode a `Nat` value from an `Ix.Expr` (either `.lit (.natVal n)` or `Nat.zero` / `Nat.succ`). -/
def evalNatLit? : Nat → Ix.Expr → Option Nat
  | 0, _ => none
  | fuel + 1, e =>
    match stripMData e with
    | .lit (.natVal n) _ => some n
    | .const nm _ _ =>
      if nm == Name.mkStr2 (str% "Nat") (str% "zero") then some 0 else none
    | .app fn arg _ =>
      match stripMData fn with
      | .const nm _ _ =>
        if nm == Name.mkStr2 (str% "Nat") (str% "succ") then
          match evalNatLit? fuel arg with
          | some n => some (n + 1)
          | none   => none
        else none
      | _ => none
    | _ => none

/-- Decode a Unicode scalar codepoint (`Nat`) from `Char.ofNat n` (zero `Char`/`UInt32`). -/
def evalCharCode? (fuel : Nat) (e : Ix.Expr) : Option Nat :=
  match stripMData e with
  | .app fn arg _ =>
    match stripMData fn with
    | .const nm _ _ =>
      if nm == Name.mkStr2 (str% "Char") (str% "ofNat") then
        evalNatLit? fuel arg
      else none
    | _ => none
  | _ => none

/-- Decode a `List Nat` of Unicode scalar codepoints from `List.nil` / `List.cons Char c tail`. -/
def evalCharCodeList? : Nat → Ix.Expr → Option (List Nat)
  | 0, _ => none
  | fuel + 1, e =>
    let (fn, args) := getAppFnArgs (stripMData e)
    match fn with
    | .const nm _ _ =>
      if nm == Name.mkStr2 (str% "List") (str% "nil") && args.size == 1 then
        some []
      else if nm == Name.mkStr2 (str% "List") (str% "cons") && args.size == 3 then
        match evalCharCode? 16 (args.getD 1 e), evalCharCodeList? fuel (args.getD 2 e) with
        | some c, some cs => some (c :: cs)
        | _, _ => none
      else none
    | _ => none

/-- UTF-8 byte size of a Unicode scalar codepoint `c : Nat`. -/
def charCodeUtf8Size (c : Nat) : Nat :=
  if c < 0x80 then 1
  else if c < 0x800 then 2
  else if c < 0x10000 then 3
  else 4

/-- Encode a Unicode scalar codepoint `c : Nat` into UTF-8 bytes prepended to `tail`. -/
def encodeCodepointUtf8 (c : Nat) (tail : Sym) : Sym :=
  if c < 0x80 then
    .cons c tail
  else if c < 0x800 then
    .cons (0xC0 + c / 64) (.cons (0x80 + c % 64) tail)
  else if c < 0x10000 then
    .cons (0xE0 + c / 4096) (.cons (0x80 + (c / 64) % 64) (.cons (0x80 + c % 64) tail))
  else
    .cons (0xF0 + c / 262144) (.cons (0x80 + (c / 4096) % 64) (.cons (0x80 + (c / 64) % 64) (.cons (0x80 + c % 64) tail)))

/-- Encode a `List Nat` of Unicode scalar codepoints into a UTF-8 `Sym`. -/
def encodeCodepointsUtf8 : List Nat → Sym
  | [] => .nil
  | c :: rest => encodeCodepointUtf8 c (encodeCodepointsUtf8 rest)

/-- Decode a UTF-8 `Sym` into a `List Nat` of Unicode scalar codepoints. -/
def decodeUtf8Codepoints : Sym → List Nat
  | .nil => []
  | .cons b0 rest =>
    if b0 < 0x80 then
      b0 :: decodeUtf8Codepoints rest
    else if b0 < 0xE0 then
      match rest with
      | .cons b1 r1 => ((b0 - 0xC0) * 64 + (b1 - 0x80)) :: decodeUtf8Codepoints r1
      | _ => []
    else if b0 < 0xF0 then
      match rest with
      | .cons b1 (.cons b2 r2) =>
        ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) :: decodeUtf8Codepoints r2
      | _ => []
    else
      match rest with
      | .cons b1 (.cons b2 (.cons b3 r3)) =>
        ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) :: decodeUtf8Codepoints r3
      | _ => []

/-- Build a `List Char` expression from codepoints `cs : List Nat`. -/
def mkCharCodeListExpr (cs : List Nat) : Ix.Expr :=
  let charTy := Expr.mkConst (Name.simple (str% "Char")) #[]
  let nilExpr := Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "List") (str% "nil")) #[Level.mkZero]) charTy
  let consConst := Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "List") (str% "cons")) #[Level.mkZero]) charTy
  let charOfNat := Expr.mkConst (Name.mkStr2 (str% "Char") (str% "ofNat")) #[]
  let rec go : List Nat → Ix.Expr
    | [] => nilExpr
    | c :: rest =>
      let cExpr := Expr.mkApp charOfNat (Expr.mkNatLit c)
      Expr.mkApp (Expr.mkApp consConst cExpr) (go rest)
  go cs

/-- Expand a string literal `s` into constructor form `String.mk [Char.ofNat c₁, ...]`. -/
def strLitToCtorExpr (s : String) : Ix.Expr :=
  Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "String") (str% "mk")) #[])
    (mkCharCodeListExpr (decodeUtf8Codepoints (Sym.ofString s)))

/-- Construct `Bool.true` or `Bool.false` as an `Ix.Expr`. -/
def mkBoolExpr (b : Bool) : Ix.Expr :=
  Expr.mkConst (Name.mkStr2 (str% "Bool") (if b then (str% "true") else (str% "false"))) #[]

/-- Fast-path reduction for unary `Nat` / `String` / `Char` primitives on WHNF argument `a0`. -/
def tryReduceUnaryPrim (nm : Ix.Name) (a0 : Ix.Expr) : Option Ix.Expr :=
  if nm == Name.mkStr2 (str% "Nat") (str% "pred") then
    match evalNatLit? 16 a0 with
    | some n => some (Expr.mkNatLit (n - 1))
    | none => none
  else if nm == Name.mkStr2 (str% "Nat") (str% "succ") then
    match evalNatLit? 16 a0 with
    | some n => some (Expr.mkNatLit (n + 1))
    | none => none
  else if nm == Name.mkStr2 (str% "Char") (str% "toNat") then
    match evalCharCode? 16 a0 with
    | some c => some (Expr.mkNatLit c)
    | none => none
  else if nm == Name.mkStr2 (str% "Char") (str% "utf8Size") then
    match evalCharCode? 16 a0 with
    | some c => some (Expr.mkNatLit (charCodeUtf8Size c))
    | none => none
  else if nm == Name.mkStr2 (str% "String") (str% "utf8ByteSize") then
    match stripMData a0 with
    | .lit (.strVal s) _ => some (Expr.mkNatLit s.toUTF8.size)
    | _ => none
  else if nm == Name.mkStr2 (str% "String") (str% "length") then
    match stripMData a0 with
    | .lit (.strVal s) _ => some (Expr.mkNatLit (Sym.utf8CharCount (Sym.ofString s)))
    | _ => none
  else if nm == Name.mkStr2 (str% "String") (str% "isEmpty") then
    match stripMData a0 with
    | .lit (.strVal s) _ => some (mkBoolExpr (s.toUTF8.size == 0))
    | _ => none
  else if nm == Name.mkStr2 (str% "String") (str% "toList") then
    match stripMData a0 with
    | .lit (.strVal s) _ => some (mkCharCodeListExpr (decodeUtf8Codepoints (Sym.ofString s)))
    | _ => none
  else if nm == Name.mkStr2 (str% "String") (str% "ofList") || nm == Name.mkStr2 (str% "String") (str% "mk") then
    match evalCharCodeList? 128 a0 with
    | some cs => some (Expr.mkStrLit (Sym.toString (encodeCodepointsUtf8 cs)))
    | none => none
  else if nm == Name.mkStr2 (str% "String") (str% "singleton") then
    match evalCharCode? 16 a0 with
    | some c => some (Expr.mkStrLit (Sym.toString (encodeCodepointUtf8 c .nil)))
    | none => none
  else if nm == Name.mkStr2 (str% "String") (str% "back") then
    match stripMData a0 with
    | .lit (.strVal s) _ =>
      let rec lastCode (d : Nat) : List Nat → Nat
        | [] => d
        | [c] => c
        | _ :: rest => lastCode d rest
      let c := lastCode 65 (decodeUtf8Codepoints (Sym.ofString s))
      some (Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Char") (str% "ofNat")) #[]) (Expr.mkNatLit c))
    | _ => none
  else none

/-- Pure recursive `Nat` exponentiation (avoids `Nat.pow` primitive in Aiur backend). -/
def natPowPure (base : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => base * natPowPure base k

/-- Fast-path reduction for binary `Nat` / `String` primitives on WHNF arguments `a0`, `a1`. -/
def tryReduceBinaryPrim (nm : Ix.Name) (a0 a1 : Ix.Expr) : Option Ix.Expr :=
  if nm == Name.mkStr2 (str% "Nat") (str% "add") then
    match evalNatLit? 16 a0 with
    | some n1 => match evalNatLit? 16 a1 with | some n2 => some (Expr.mkNatLit (n1 + n2)) | none => none
    | none => none
  else if nm == Name.mkStr2 (str% "Nat") (str% "sub") then
    match evalNatLit? 16 a0 with
    | some n1 => match evalNatLit? 16 a1 with | some n2 => some (Expr.mkNatLit (n1 - n2)) | none => none
    | none => none
  else if nm == Name.mkStr2 (str% "Nat") (str% "mul") then
    match evalNatLit? 16 a0 with
    | some n1 => match evalNatLit? 16 a1 with | some n2 => some (Expr.mkNatLit (n1 * n2)) | none => none
    | none => none
  else if nm == Name.mkStr2 (str% "Nat") (str% "div") then
    match evalNatLit? 16 a0 with
    | some n1 => match evalNatLit? 16 a1 with | some n2 => some (Expr.mkNatLit (n1 / n2)) | none => none
    | none => none
  else if nm == Name.mkStr2 (str% "Nat") (str% "mod") then
    match evalNatLit? 16 a0 with
    | some n1 => match evalNatLit? 16 a1 with | some n2 => some (Expr.mkNatLit (n1 % n2)) | none => none
    | none => none
  else if nm == Name.mkStr2 (str% "Nat") (str% "pow") then
    match evalNatLit? 16 a0 with
    | some n1 =>
      match evalNatLit? 16 a1 with
      | some n2 => if n2 ≤ 256 then some (Expr.mkNatLit (natPowPure n1 n2)) else none
      | none => none
    | none => none
  else if nm == Name.mkStr2 (str% "Nat") (str% "beq") then
    match evalNatLit? 16 a0 with
    | some n1 => match evalNatLit? 16 a1 with | some n2 => some (mkBoolExpr (n1 == n2)) | none => none
    | none => none
  else if nm == Name.mkStr2 (str% "Nat") (str% "ble") then
    match evalNatLit? 16 a0 with
    | some n1 => match evalNatLit? 16 a1 with | some n2 => some (mkBoolExpr (n1 ≤ n2)) | none => none
    | none => none
  else if nm == Name.mkStr2 (str% "String") (str% "append") then
    match stripMData a0 with
    | .lit (.strVal s1) _ =>
      match stripMData a1 with
      | .lit (.strVal s2) _ =>
        some (Expr.mkStrLit (Sym.toString (Sym.append (Sym.ofString s1) (Sym.ofString s2))))
      | _ => none
    | _ => none
  else if nm == Name.mkStr2 (str% "String") (str% "push") then
    match stripMData a0 with
    | .lit (.strVal s) _ =>
      match evalCharCode? 16 a1 with
      | some c => some (Expr.mkStrLit (Sym.toString (Sym.append (Sym.ofString s) (encodeCodepointUtf8 c .nil))))
      | none => none
    | _ => none
  else none

def findRecRulePure (ctorName : Ix.Name) : List Ix.RecursorRule → Option Ix.RecursorRule
  | [] => none
  | r :: rest => if r.ctor == ctorName then some r else findRecRulePure ctorName rest

def listSliceMeta {α : Type} : List α → Nat → Nat → List α
  | [], _, _ => []
  | x :: xs, start, stop =>
    if stop == 0 then []
    else if start == 0 then x :: listSliceMeta xs 0 (stop - 1)
    else listSliceMeta xs (start - 1) (stop - 1)

@[inline] def arrAppendMeta {α : Type} (a b : Array α) : Array α :=
  Array.mk (a.toList ++ b.toList)

@[inline] def arrExtractMeta {α : Type} (a : Array α) (start stop : Nat) : Array α :=
  Array.mk (listSliceMeta a.toList start stop)

/-- Pure first-order Weak-Head Normal Form (`whnfPure`), zero `IxElabM` closure overhead. -/
def whnfPure (ctx : ElabContext) (st : ElabState) : Nat → Ix.Expr → Ix.Expr
  | 0, e => stripMData e
  | fuel + 1, e =>
    let e := stripMData e
    match e with
    -- 0. Assigned expression metavariable unfolding
    | .mvar mvarId _ =>
      match st.mctx.getExprAssignment? mvarId with
      | some val => whnfPure ctx st fuel val
      | none     => e
    -- 1. Local `let` free variable unfolding (ζ-local)
    | .fvar fvarId _ =>
      match ctx.lctx.findFVar? fvarId with
      | some decl =>
        match decl.value? with
        | some val => whnfPure ctx st fuel val
        | none     => e
      | none => e
    -- 2. `let x : t := v in b` (ζ-reduction)
    | .letE _ _ v b _ _ =>
      whnfPure ctx st fuel (instantiate1 b v)
    -- 3. Structure projection `.proj typeName idx s`
    | .proj typeName idx s _ =>
      let sWhnf := whnfPure ctx st fuel s
      let sExpanded := match sWhnf with
        | .lit (.strVal str) _ => strLitToCtorExpr str
        | other => other
      let (ctorFn, ctorArgs) := getAppFnArgs sExpanded
      match ctorFn with
      | .const ctorName _ _ =>
        match st.env.find? ctorName with
        | some (.ctorInfo cval) =>
          if cval.induct == typeName && cval.numParams + idx < ctorArgs.size then
            whnfPure ctx st fuel (ctorArgs.getD (cval.numParams + idx) e)
          else
            Expr.mkProj typeName idx sWhnf
        | _ => Expr.mkProj typeName idx sWhnf
      | _ => Expr.mkProj typeName idx sWhnf
    -- 4. Constant unfolding (δ-reduction)
    | .const nm us _ =>
      match st.env.find? nm with
      | some (.defnInfo dval) =>
        let body := substExprLevelParams dval.cnst.levelParams us dval.value
        whnfPure ctx st fuel body
      | _ => e
    -- 5. Application spine: β-reduction, ι-reduction, Nat/String/Char primitives, δ-unfolding
    | .app _ _ _ =>
      let (fn, args) := getAppFnArgs e
      let fnWhnf := whnfPure ctx st fuel fn
      let (headFn, headArgs) := getAppFnArgs fnWhnf
      let allArgs := arrAppendMeta headArgs args
      match headFn with
      -- 5a. β-reduction: `(fun x => body) a₀ a₁ ...`
      | .lam _ _ body _ _ =>
        if allArgs.isEmpty then headFn
        else
          let firstArg := allArgs.getD 0 headFn
          let restArgs := arrExtractMeta allArgs 1 allArgs.size
          let reduced := Expr.mkAppN (instantiate1 body firstArg) restArgs
          whnfPure ctx st fuel reduced
      -- 5b. Constant head: primitives, ι-reduction (`.recInfo`), or δ-unfolding (`.defnInfo`)
      | .const nm us _ =>
        let primHit? : Option Ix.Expr :=
          if allArgs.size == 1 then
            tryReduceUnaryPrim nm (whnfPure ctx st fuel (allArgs.getD 0 headFn))
          else if allArgs.size == 2 then
            tryReduceBinaryPrim nm
              (whnfPure ctx st fuel (allArgs.getD 0 headFn))
              (whnfPure ctx st fuel (allArgs.getD 1 headFn))
          else none
        match primHit? with
        | some res => res
        | none =>
          match st.env.find? nm with
          | some (.recInfo rval) =>
            let majorIdx := rval.numParams + rval.numMotives + rval.numMinors + rval.numIndices
            if majorIdx < allArgs.size then
              let majorWhnf := whnfPure ctx st fuel (allArgs.getD majorIdx headFn)
              let majorExpanded := match majorWhnf with
                | .lit (.natVal 0) _ => Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "zero")) #[]
                | .lit (.natVal (k + 1)) _ =>
                  Expr.mkApp (Expr.mkConst (Name.mkStr2 (str% "Nat") (str% "succ")) #[]) (Expr.mkNatLit k)
                | .lit (.strVal str) _ => strLitToCtorExpr str
                | other => other
              let (mFn, mArgs) := getAppFnArgs majorExpanded
              match mFn with
              | .const ctorName _ _ =>
                match findRecRulePure ctorName rval.rules.toList with
                | some rule =>
                  if mArgs.size ≥ rval.numParams + rule.nfields then
                    let fields := arrExtractMeta mArgs (mArgs.size - rule.nfields) mArgs.size
                    let paramsMotivesMinors := arrExtractMeta allArgs 0 (rval.numParams + rval.numMotives + rval.numMinors)
                    let extraArgs := arrExtractMeta allArgs (majorIdx + 1) allArgs.size
                    let rhsInst := substExprLevelParams rval.cnst.levelParams us rule.rhs
                    let applied := Expr.mkAppN rhsInst (arrAppendMeta (arrAppendMeta paramsMotivesMinors fields) extraArgs)
                    whnfPure ctx st fuel applied
                  else
                    Expr.mkAppN headFn allArgs
                | none => Expr.mkAppN headFn allArgs
              | _ => Expr.mkAppN headFn allArgs
            else
              Expr.mkAppN headFn allArgs
          | some (.defnInfo dval) =>
            match dval.hints with
            | .opaque => Expr.mkAppN headFn allArgs
            | _ =>
              let body := substExprLevelParams dval.cnst.levelParams us dval.value
              whnfPure ctx st fuel (Expr.mkAppN body allArgs)
          | _ =>
            Expr.mkAppN headFn allArgs
      | _ =>
        Expr.mkAppN headFn allArgs
    | _ => e

/-- Compute Weak-Head Normal Form (`whnf`) of `e`, bounded by `fuel : Nat`. -/
@[inline] def whnf (fuel : Nat) (e : Ix.Expr) : IxElabM Ix.Expr :=
  fun ctx st => .ok (whnfPure ctx st fuel e) st

/-! ## Type Inference (`inferType`, `ensureSort`, `ensureForall`) -/

def applyProjParamsPure (ctx : ElabContext) (st : ElabState) (fuelP : Nat) :
    List Ix.Expr → Ix.Expr → Ix.Expr
  | [], cur => cur
  | p :: rest, cur =>
    match stripMData (whnfPure ctx st fuelP cur) with
    | .forallE _ _ b _ _ => applyProjParamsPure ctx st fuelP rest (instantiate1 b p)
    | _ => applyProjParamsPure ctx st fuelP rest cur

def applyPrevProjsPure (ctx : ElabContext) (st : ElabState) (fuelP : Nat)
    (structName : Ix.Name) (s : Ix.Expr) : Nat → Nat → Ix.Expr → Ix.Expr
  | 0, _, cur => cur
  | rem + 1, i, cur =>
    match stripMData (whnfPure ctx st fuelP cur) with
    | .forallE _ _ b _ _ =>
      applyPrevProjsPure ctx st fuelP structName s rem (i + 1) (instantiate1 b (Expr.mkProj structName i s))
    | _ => applyPrevProjsPure ctx st fuelP structName s rem (i + 1) cur

def inferConstTypePure (ctx : ElabContext) (st : ElabState) (nm : Ix.Name) (us : Array Ix.Level) :
    ElabRes Ix.Expr :=
  match st.env.find? nm with
  | some ci =>
    let cnst := Expr.ConstantInfo.getCnstPure ci
    match cnst.levelParams.toList, us.toList with
    | [], [] => .ok cnst.type st
    | pList, uList =>
      if pList.length != uList.length then
        .error { pos? := ctx.refPos?, msg := str% "universe level count mismatch" }
      else
        let us' :=
          if !st.mctx.lvlAssigns.isEmpty && listAnyLevelMVar uList then
            Array.mk (instNormLevelsPure st.mctx uList)
          else us
        .ok (substExprLevelParams cnst.levelParams us' cnst.type) st
  | none =>
    .error { pos? := ctx.refPos?, msg := str% "unknown constant" }

def inferAppFastTyPure (e : Ix.Expr) : Option Ix.Expr :=
  let (headFn, appArgs) := getAppFnArgs e
  match headFn with
  | .const nm _ _ =>
    if appArgs.size == 6 &&
       (nm == Name.mkStr2 (str% "HAdd") (str% "hAdd") || nm == Name.mkStr2 (str% "HSub") (str% "hSub") ||
        nm == Name.mkStr2 (str% "HMul") (str% "hMul") || nm == Name.mkStr2 (str% "HDiv") (str% "hDiv") ||
        nm == Name.mkStr2 (str% "HMod") (str% "hMod") || nm == Name.mkStr2 (str% "HPow") (str% "hPow")) then
      some (appArgs.getD 2 e)
    else if appArgs.size == 3 && nm == Name.mkStr2 (str% "OfNat") (str% "ofNat") then
      some (appArgs.getD 0 e)
    else if (appArgs.size == 3 && (nm == Name.simple (str% "Eq") || nm == Name.simple (str% "Ne"))) ||
            (appArgs.size == 4 &&
             (nm == Name.mkStr2 (str% "LE") (str% "le") || nm == Name.mkStr2 (str% "LT") (str% "lt") ||
              nm == Name.mkStr2 (str% "GT") (str% "gt") || nm == Name.mkStr2 (str% "GE") (str% "ge"))) ||
            (appArgs.size == 2 &&
             (nm == Name.simple (str% "And") || nm == Name.simple (str% "Or") || nm == Name.simple (str% "Iff"))) ||
            (appArgs.size == 1 && nm == Name.simple (str% "Not")) then
      some Expr.mkProp
    else none
  | _ => none

def inferProjFieldTypePure (ctx : ElabContext) (st1 : ElabState) (fuel : Nat)
    (structName : Ix.Name) (idx : Nat) (s sTy : Ix.Expr) : ElabRes Ix.Expr :=
  let sTyWhnf := whnfPure ctx st1 fuel sTy
  let (sHead, sArgs) := getAppFnArgs sTyWhnf
  match sHead with
  | .const indName us _ =>
    match st1.env.find? indName with
    | some (.inductInfo ival) =>
      match ival.ctors[0]? with
      | some ctorName =>
        match st1.env.find? ctorName with
        | some (.ctorInfo cval) =>
          let initTy := substExprLevelParams cval.cnst.levelParams us cval.cnst.type
          let params := sArgs.toList.take ival.numParams
          let currTy := applyProjParamsPure ctx st1 fuel params initTy
          let currTy := applyPrevProjsPure ctx st1 fuel structName s idx 0 currTy
          match stripMData (whnfPure ctx st1 fuel currTy) with
          | .forallE _ dom _ _ _ => .ok dom st1
          | _ => .error { pos? := ctx.refPos?, msg := str% "invalid field projection index" }
        | _ => .error { pos? := ctx.refPos?, msg := str% "constructor not found for projection" }
      | none => .error { pos? := ctx.refPos?, msg := str% "inductive has no constructors for projection" }
    | _ => .error { pos? := ctx.refPos?, msg := str% "not an inductive type in projection" }
  | _ => .error { pos? := ctx.refPos?, msg := str% "cannot infer type of projection" }

def extractSortLevelPure (ctx : ElabContext) (st : ElabState) (fuel : Nat) (ty : Ix.Expr) :
    Ix.Level × ElabState :=
  let tyWhnf := whnfPure ctx st fuel ty
  match stripMData tyWhnf with
  | .sort u _ =>
    let u' := if !hasLevelMVar u || st.mctx.lvlAssigns.isEmpty then u else instantiateLevelMVarsPure st.mctx 32 u
    (normalizeLevel u', st)
  | _ => mkFreshLevelMVarPure st

/-- Pure first-order type inference (zero `IxElabM` closures, zero CPS `withLocalDecl`, zero `List.mapM`). -/
def inferTypePure (ctx : ElabContext) (st : ElabState) : Nat → Ix.Expr → ElabRes Ix.Expr
  | 0, _ => .error { pos? := ctx.refPos?, msg := str% "elaborator fuel exhausted in inferType" }
  | fuel + 1, e =>
    let e := stripMData e
    match e with
    | .bvar _ _ =>
      .error { pos? := ctx.refPos?, msg := str% "unexpected loose bound variable in inferType" }
    | .fvar fvarId _ =>
      match ctx.lctx.findFVar? fvarId with
      | some decl => .ok decl.type st
      | none      => .error { pos? := ctx.refPos?, msg := str% "unknown free variable" }
    | .mvar mvarId _ =>
      match st.mctx.getExprAssignment? mvarId with
      | some val => inferTypePure ctx st fuel val
      | none =>
        match st.mctx.findDecl? mvarId with
        | some decl => .ok decl.type st
        | none      => .error { pos? := ctx.refPos?, msg := str% "unknown metavariable" }
    | .sort u _ =>
      let u' := if !hasLevelMVar u || st.mctx.lvlAssigns.isEmpty then u else instantiateLevelMVarsPure st.mctx 32 u
      .ok (Expr.mkSort (Level.mkSucc (normalizeLevel u'))) st
    | .lit (.natVal _) _ =>
      .ok (Expr.mkConst (Name.simple (str% "Nat")) #[]) st
    | .lit (.strVal _) _ =>
      .ok (Expr.mkConst (Name.simple (str% "String")) #[]) st
    | .const nm us _ => inferConstTypePure ctx st nm us
    | .app f a _ =>
      match inferAppFastTyPure e with
      | some ty => .ok ty st
      | none =>
        match inferTypePure ctx st fuel f with
        | .error err => .error err
        | .ok fType st1 =>
          let fTypeWhnf := whnfPure ctx st1 fuel fType
          match stripMData fTypeWhnf with
          | .forallE _ _ body _ _ => .ok (instantiate1 body a) st1
          | _ =>
            match getAppFn (stripMData fTypeWhnf) with
            | .mvar _ _ =>
              let (codLvl, st2) := mkFreshLevelMVarPure st1
              let (codTy, st3) := mkFreshExprMVarPure ctx st2 (Expr.mkSort codLvl)
              .ok codTy st3
            | _ => .error { pos? := ctx.refPos?, msg := str% "application function expected" }
    | .lam nm dom body bi _ =>
      match inferTypePure ctx st fuel dom with
      | .error err => .error err
      | .ok _ st1 =>
        let (fvarId, fvarExpr, ctx', st2) := pushLocalDeclPure ctx st1 nm dom bi default
        match inferTypePure ctx' st2 fuel (instantiate1 body fvarExpr) with
        | .error err => .error err
        | .ok bodyTy st3 =>
          .ok (Expr.mkForallE nm dom (abstractFVar fvarId bodyTy) bi) st3
    | .forallE nm dom body bi _ =>
      match inferTypePure ctx st fuel dom with
      | .error err => .error err
      | .ok domTy st1 =>
        let (u1, st2) := extractSortLevelPure ctx st1 fuel domTy
        let resBody :=
          if !hasLooseBVars body then inferTypePure ctx st2 fuel body
          else
            let (_, fvarExpr, ctx', st3) := pushLocalDeclPure ctx st2 nm dom bi default
            inferTypePure ctx' st3 fuel (instantiate1 body fvarExpr)
        match resBody with
        | .error err => .error err
        | .ok bodyTy st4 =>
          let (u2, st5) := extractSortLevelPure ctx st4 fuel bodyTy
          .ok (Expr.mkSort (normalizeLevel (Level.mkIMax u1 u2))) st5
    | .letE nm ty val body _ _ =>
      let (_, fvarExpr, ctx', st1) := pushLocalDeclPure ctx st nm ty .default default (some val) (some .value) false
      inferTypePure ctx' st1 fuel (instantiate1 body fvarExpr)
    | .proj structName idx s _ =>
      match inferTypePure ctx st fuel s with
      | .error err => .error err
      | .ok sTy st1 => inferProjFieldTypePure ctx st1 fuel structName idx s sTy
    | .mdata _ inner _ =>
      inferTypePure ctx st fuel inner

/-- Infer the type of `e`, bounded by `fuel : Nat`. -/
@[inline] def inferType (fuel : Nat) (e : Ix.Expr) : IxElabM Ix.Expr :=
  fun ctx st => inferTypePure ctx st fuel e

/-! ## Higher-Order Unification & Definitional Equality (`isDefEq`) -/

/-- Pure first-order Miller pattern assignment (zero `IxElabM` / `observing?` closures). -/
def assignMVarPatternPure (ctx : ElabContext) (st : ElabState)
    (mvarId : Ix.Name) (args : Array Ix.Expr) (rhs : Ix.Expr) : Bool × ElabState :=
  let rhs := if st.mctx.exprAssigns.isEmpty && st.mctx.lvlAssigns.isEmpty && st.mctx.delayedAssigns.isEmpty || !hasExprOrLevelMVar rhs
    then rhs else instantiateMVarsPure st.mctx 32 rhs
  if occursCheckMVar mvarId rhs then (false, st)
  else if args.isEmpty then
    let st1 := match st.mctx.findDecl? mvarId with
      | some decl =>
        match stripMData decl.type with
        | .sort mLvl _ =>
          if hasLevelMVar mLvl then
            match inferTypePure ctx st 16 rhs with
            | .ok t stT =>
              match stripMData (whnfPure ctx stT 16 t) with
              | .sort rLvl _ => (isLevelDefEqPure stT 16 mLvl rLvl).2
              | _ => stT
            | .error _ => st
          else st
        | _ => st
      | none => st
    (true, { st1 with mctx := st1.mctx.assignExpr mvarId rhs })
  else
    let rec nameMem (t : Ix.Name) : List Ix.Name → Bool
      | [] => false
      | x :: xs => if x == t then true else nameMem t xs
    let rec collectDistinctFVars : List Ix.Expr → List Ix.Name → Option (Array Ix.Name)
      | [], revAcc => some (Array.mk revAcc.reverse)
      | arg :: rest, revAcc =>
        match stripMData arg with
        | .fvar fvId _ =>
          if nameMem fvId revAcc then none
          else collectDistinctFVars rest (fvId :: revAcc)
        | _ => none
    match collectDistinctFVars args.toList [] with
    | none => (false, st)
    | some fvarIds =>
      let lamVal := mkLambdaFVarsList ctx.lctx fvarIds.toList rhs
      if occursCheckMVar mvarId lamVal then (false, st)
      else (true, { st with mctx := st.mctx.assignExpr mvarId lamVal })

@[inline] def assignMVarPattern (mvarId : Ix.Name) (args : Array Ix.Expr) (rhs : Ix.Expr) : IxElabM Bool :=
  fun ctx st =>
    let (ok, st') := assignMVarPatternPure ctx st mvarId args rhs
    .ok ok st'

/-- Pure first-order pairwise level definitional equality. -/
def allLevelDefEqPure (st : ElabState) (fuel : Nat) : List Ix.Level → List Ix.Level → Bool × ElabState
  | [], [] => (true, st)
  | u :: us, v :: vs =>
    let (ok, st1) := isLevelDefEqPure st fuel u v
    if ok then allLevelDefEqPure st1 fuel us vs else (false, st1)
  | _, _ => (false, st)

/-- Check pairwise level definitional equality on two lists of equal length. -/
@[inline] def allLevelDefEq (fuel : Nat) (us vs : List Ix.Level) : IxElabM Bool :=
  fun _ st =>
    let (ok, st') := allLevelDefEqPure st fuel us vs
    .ok ok st'

/-- Check pairwise expression definitional equality on two lists of equal length. -/
def allExprDefEq (isDefEqFuel : Ix.Expr → Ix.Expr → IxElabM Bool) :
    List Ix.Expr → List Ix.Expr → IxElabM Bool
  | [], [] => return true
  | a :: as, b :: bs => do
    let ok ← isDefEqFuel a b
    if ok then allExprDefEq isDefEqFuel as bs else return false
  | _, _ => return false

def allExprDefEqWith (recEq : ElabContext → ElabState → Ix.Expr → Ix.Expr → Bool × ElabState)
    (ctx : ElabContext) (st : ElabState) :
    List Ix.Expr → List Ix.Expr → Bool × ElabState
  | [], [] => (true, st)
  | a :: as, b :: bs =>
    let (ok, st1) := recEq ctx st a b
    if ok then allExprDefEqWith recEq ctx st1 as bs else (false, st1)
  | _, _ => (false, st)

/-- Split helper for `isDefEqPure`: handle head metavariable patterns (keeps chip narrow). -/
def isDefEqMVarStep (recEq : ElabContext → ElabState → Ix.Expr → Ix.Expr → Bool × ElabState)
    (ctx : ElabContext) (st : ElabState) (fuel : Nat)
    (t s tFn sFn : Ix.Expr) (tArgs sArgs : Array Ix.Expr) : Option (Bool × ElabState) :=
  match tFn with
  | .mvar mId1 _ =>
    match sFn with
    | .mvar mId2 _ =>
      let (sameOk, st1) :=
        if mId1 == mId2 then allExprDefEqWith recEq ctx st tArgs.toList sArgs.toList
        else (false, st)
      if sameOk then some (true, st1)
      else
        let (ok1, st2) := assignMVarPatternPure ctx st1 mId1 tArgs s
        if ok1 then some (true, st2)
        else some (assignMVarPatternPure ctx st2 mId2 sArgs t)
    | _ =>
      let (ok, st1) := assignMVarPatternPure ctx st mId1 tArgs s
      if ok then some (true, st1)
      else some (assignMVarPatternPure ctx st1 mId1 tArgs (whnfPure ctx st1 fuel s))
  | _ =>
    match sFn with
    | .mvar mId2 _ =>
      let (ok, st1) := assignMVarPatternPure ctx st mId2 sArgs t
      if ok then some (true, st1)
      else some (assignMVarPatternPure ctx st1 mId2 sArgs (whnfPure ctx st1 fuel t))
    | _ => none

/-- Split helper for `isDefEqPure`: handle structural head forms before WHNF (keeps chip narrow). -/
def isDefEqStructStep (recEq : ElabContext → ElabState → Ix.Expr → Ix.Expr → Bool × ElabState)
    (ctx : ElabContext) (st : ElabState) (fuel : Nat)
    (t s : Ix.Expr) : Option (Bool × ElabState) :=
  match t with
  | .sort u _ =>
    match s with
    | .sort v _ => some (isLevelDefEqPure st 32 u v)
    | _ => none
  | .bvar i _ =>
    match s with
    | .bvar j _ => some (i == j, st)
    | _ => none
  | .fvar x _ =>
    match s with
    | .fvar y _ =>
      if x == y then some (true, st)
      else
        let tW := whnfPure ctx st fuel t
        let sW := whnfPure ctx st fuel s
        if tW == t && sW == s then some (false, st)
        else some (recEq ctx st tW sW)
    | _ => none
  | .lit l1 _ =>
    match s with
    | .lit l2 _ =>
      let eq := match l1, l2 with
        | .natVal n1, .natVal n2 => Nat.beq n1 n2
        | .strVal s1, .strVal s2 => strBeqPure s1 s2
        | _, _ => false
      some (eq, st)
    | _ => none
  | .lam nm1 d1 b1 bi1 _ =>
    match s with
    | .lam _ d2 b2 _ _ =>
      let (domOk, st1) := recEq ctx st d1 d2
      if !domOk then some (false, st1)
      else
        let (_, fv, ctx', st2) := pushLocalDeclPure ctx st1 nm1 d1 bi1 default
        some (recEq ctx' st2 (instantiate1 b1 fv) (instantiate1 b2 fv))
    | _ =>
      let (_, fv, ctx', st1) := pushLocalDeclPure ctx st nm1 d1 bi1 default
      some (recEq ctx' st1 (instantiate1 b1 fv) (Expr.mkApp s fv))
  | .forallE nm1 d1 b1 bi1 _ =>
    match s with
    | .forallE _ d2 b2 _ _ =>
      let (domOk, st1) := recEq ctx st d1 d2
      if !domOk then some (false, st1)
      else
        let (_, fv, ctx', st2) := pushLocalDeclPure ctx st1 nm1 d1 bi1 default
        some (recEq ctx' st2 (instantiate1 b1 fv) (instantiate1 b2 fv))
    | _ => none
  | _ =>
    match s with
    | .lam nm2 d2 b2 bi2 _ =>
      let (_, fv, ctx', st1) := pushLocalDeclPure ctx st nm2 d2 bi2 default
      some (recEq ctx' st1 (Expr.mkApp t fv) (instantiate1 b2 fv))
    | _ => none

/-- Split helper for `isDefEqWhnfStep`: compare binder/sort WHNF heads (keeps choices small).
    Requires both spines to have empty arguments so unreduced applications never collide. -/
def isDefEqWhnfBinderStep (recEq : ElabContext → ElabState → Ix.Expr → Ix.Expr → Bool × ElabState)
    (ctx : ElabContext) (st : ElabState)
    (twFn swFn : Ix.Expr) (twArgs swArgs : Array Ix.Expr) : Option (Bool × ElabState) :=
  match twFn with
  | .sort u _ =>
    if !twArgs.isEmpty || !swArgs.isEmpty then some (false, st)
    else
      match swFn with
      | .sort v _ => some (isLevelDefEqPure st 32 u v)
      | _ => some (false, st)
  | .lam nm1 d1 b1 bi1 _ =>
    if !twArgs.isEmpty || !swArgs.isEmpty then some (false, st)
    else
      match swFn with
      | .lam _ d2 b2 _ _ =>
        let (domOk, st1) := recEq ctx st d1 d2
        if !domOk then some (false, st1)
        else
          let (_, fv, ctx', st2) := pushLocalDeclPure ctx st1 nm1 d1 bi1 default
          some (recEq ctx' st2 (instantiate1 b1 fv) (instantiate1 b2 fv))
      | _ => some (false, st)
  | .forallE nm1 d1 b1 bi1 _ =>
    if !twArgs.isEmpty || !swArgs.isEmpty then some (false, st)
    else
      match swFn with
      | .forallE _ d2 b2 _ _ =>
        let (domOk, st1) := recEq ctx st d1 d2
        if !domOk then some (false, st1)
        else
          let (_, fv, ctx', st2) := pushLocalDeclPure ctx st1 nm1 d1 bi1 default
          some (recEq ctx' st2 (instantiate1 b1 fv) (instantiate1 b2 fv))
      | _ => some (false, st)
  | _ => none

/-- Split helper for `isDefEqWhnfStep`: compare const/fvar/proj WHNF heads (keeps choices small). -/
def isDefEqWhnfAtomStep (recEq : ElabContext → ElabState → Ix.Expr → Ix.Expr → Bool × ElabState)
    (ctx : ElabContext) (st : ElabState)
    (twFn swFn : Ix.Expr) (twArgs swArgs : Array Ix.Expr) : Bool × ElabState :=
  match twFn with
  | .const c1 us1 _ =>
    match swFn with
    | .const c2 us2 _ =>
      if c1 == c2 then
        let (lOk, st1) := allLevelDefEqPure st 32 us1.toList us2.toList
        if lOk then allExprDefEqWith recEq ctx st1 twArgs.toList swArgs.toList else (false, st1)
      else (false, st)
    | _ => (false, st)
  | .fvar f1 _ =>
    match swFn with
    | .fvar f2 _ =>
      if f1 == f2 then allExprDefEqWith recEq ctx st twArgs.toList swArgs.toList
      else (false, st)
    | _ => (false, st)
  | .proj sn1 idx1 e1 _ =>
    match swFn with
    | .proj sn2 idx2 e2 _ =>
      if sn1 == sn2 && idx1 == idx2 then
        let (eOk, st1) := recEq ctx st e1 e2
        if eOk then allExprDefEqWith recEq ctx st1 twArgs.toList swArgs.toList else (false, st1)
      else (false, st)
    | _ => (false, st)
  | _ => (false, st)

/-- Split helper for `isDefEqPure`: post-WHNF structural comparison (keeps chip narrow). -/
def isDefEqWhnfStep (recEq : ElabContext → ElabState → Ix.Expr → Ix.Expr → Bool × ElabState)
    (ctx : ElabContext) (st : ElabState)
    (tW sW : Ix.Expr) : Bool × ElabState :=
  let (twFn, twArgs) := getAppFnArgs tW
  let (swFn, swArgs) := getAppFnArgs sW
  match twFn with
  | .mvar mId _ => assignMVarPatternPure ctx st mId twArgs sW
  | _ =>
    match swFn with
    | .mvar mId _ => assignMVarPatternPure ctx st mId swArgs tW
    | _ =>
      match isDefEqWhnfBinderStep recEq ctx st twFn swFn twArgs swArgs with
      | some res => res
      | none => isDefEqWhnfAtomStep recEq ctx st twFn swFn twArgs swArgs

/-- Structural worker for `isDefEqPure`: outer structural recursion on `unfoldFuel : Nat`
    caps nested post-WHNF delta-unfolding depth (preventing exponential DAG-to-tree blowup on
    deep Mathlib algebraic instance hierarchies like `CommRing`/`Ideal.Quotient`/`Algebra`!),
    while inner structural recursion on `fuel : Nat` handles arbitrarily deep syntactic ASTs.
    100% structural `Nat.rec`: zero `WellFounded.fix`, zero `Nat.brecOn`. -/
def isDefEqPureWithUnfold (recUnfold : ElabContext → ElabState → Ix.Expr → Ix.Expr → Bool × ElabState)
    (canUnfold : Bool) (ctx : ElabContext) (st : ElabState) :
    Nat → Ix.Expr → Ix.Expr → Bool × ElabState
  | 0, t, s => (stripMData t == stripMData s, st)
  | fuel + 1, t0, s0 =>
    let recEq (c : ElabContext) (s : ElabState) (a b : Ix.Expr) :=
      isDefEqPureWithUnfold recUnfold canUnfold c s fuel a b
    let t1 := stripMData t0
    let s1 := stripMData s0
    let mEmpty := st.mctx.exprAssigns.isEmpty && st.mctx.lvlAssigns.isEmpty && st.mctx.delayedAssigns.isEmpty
    let t := if mEmpty || !hasExprOrLevelMVar t1 then t1 else instantiateMVarsPure st.mctx 16 t1
    let s := if mEmpty || !hasExprOrLevelMVar s1 then s1 else instantiateMVarsPure st.mctx 16 s1
    if t == s then (true, st)
    else
      let (tFn, tArgs) := getAppFnArgs t
      let (sFn, sArgs) := getAppFnArgs s
      match isDefEqMVarStep recEq ctx st fuel t s tFn sFn tArgs sArgs with
      | some res => res
      | none =>
        match isDefEqStructStep recEq ctx st fuel t s with
        | some res => res
        | none =>
          let (spineOk, stSpine) :=
            if tArgs.isEmpty || sArgs.isEmpty then (false, st)
            else
              let tArgList := tArgs.toList
              let sArgList := sArgs.toList
              match tFn with
              | .const c1 us1 _ =>
                match sFn with
                | .const c2 us2 _ =>
                  if c1 == c2 then
                    let (lOk, stL) := allLevelDefEqPure st 32 us1.toList us2.toList
                    if lOk then allExprDefEqWith recEq ctx stL tArgList sArgList else (false, stL)
                  else (false, st)
                | _ => (false, st)
              | .fvar f1 _ =>
                match sFn with
                | .fvar f2 _ =>
                  if f1 == f2 then allExprDefEqWith recEq ctx st tArgList sArgList else (false, st)
                | _ => (false, st)
              | _ => (false, st)
          if spineOk then (true, stSpine)
          else if !canUnfold then
            isDefEqWhnfStep recEq ctx st t s
          else
            let tW := whnfPure ctx st (min fuel 24) t
            let sW := whnfPure ctx st (min fuel 24) s
            if tW == sW then (true, st)
            else
              let natEq? : Option Bool :=
                match evalNatLit? 16 tW with
                | some n1 =>
                  match evalNatLit? 16 sW with
                  | some n2 => some (n1 == n2)
                  | none => none
                | none => none
              match natEq? with
              | some b => (b, st)
              | none =>
                if tW == t && sW == s then
                  isDefEqWhnfStep recEq ctx st tW sW
                else
                  isDefEqWhnfStep recUnfold ctx st tW sW

/-- Outer structural recursion capping nested post-WHNF delta-unfolding depth to `unfoldFuel`. -/
def isDefEqPureUnfoldLoop (fuel : Nat) : Nat → ElabContext → ElabState → Ix.Expr → Ix.Expr → Bool × ElabState
  | 0, ctx, st, t, s =>
    isDefEqPureWithUnfold (fun _ s' a b => (stripMData a == stripMData b, s')) false ctx st fuel t s
  | uFuel + 1, ctx, st, t, s =>
    isDefEqPureWithUnfold (isDefEqPureUnfoldLoop (min fuel 32) uFuel) true ctx st fuel t s

/-- Pure expression definitional equality (non-mutual `Nat.rec` on `fuel`: O(1) kernel reduction,
    zero `WellFounded.fix`, zero `Nat.brecOn`). -/
def isDefEqPure (ctx : ElabContext) (st : ElabState) (fuel : Nat) (t s : Ix.Expr) : Bool × ElabState :=
  isDefEqPureUnfoldLoop fuel 6 ctx st t s

def allExprDefEqPure (ctx : ElabContext) (st : ElabState) (fuel : Nat)
    (ts ss : List Ix.Expr) : Bool × ElabState :=
  allExprDefEqWith (fun c s a b => isDefEqPure c s fuel a b) ctx st ts ss

/-- Check whether two expressions `t` and `s` are definitionally equal, solving
    expression and universe level metavariables as needed. Bounded by `fuel : Nat`. -/
@[inline] def isDefEq (fuel : Nat) (t s : Ix.Expr) : IxElabM Bool :=
  fun ctx st =>
    let (ok, st') := isDefEqPure ctx st fuel t s
    .ok ok st'

/-- Pure first-order `ensureSort`. -/
def ensureSortPure (ctx : ElabContext) (st : ElabState) (fuel : Nat) (type : Ix.Expr) : ElabRes Ix.Level :=
  match inferTypePure ctx st fuel type with
  | .error e => .error e
  | .ok sortExpr st1 =>
    let tyWhnf := whnfPure ctx st1 fuel sortExpr
    match stripMData tyWhnf with
    | .sort u _ => .ok u st1
    | _ =>
      let (u, st2) := mkFreshLevelMVarPure st1
      let (ok, st3) := isDefEqPure ctx st2 fuel tyWhnf (Expr.mkSort u)
      if !ok then
        .error { pos? := ctx.refPos?, msg := str% "type expected, got expression of non-sort type" }
      else
        .ok (instantiateLevelMVarsPure st3.mctx 16 u) st3

/-- Ensure `type` is a valid type (i.e., `inferType fuel type` is definitionally equal to `Sort ?u`) and return `?u`. -/
@[inline] def ensureSort (fuel : Nat) (type : Ix.Expr) : IxElabM Ix.Level :=
  fun ctx st => ensureSortPure ctx st fuel type

/-! ## Bounded Backtracking Typeclass Synthesis (`synthInstance?`) -/

/-- Pure first-order allocation of one fresh universe level metavariable per parameter in `ps`. -/
def mkFreshLevelMVarsForPure (st : ElabState) : List Ix.Name → List Ix.Level → Array Ix.Level × ElabState
  | [], acc => (Array.mk acc.reverse, st)
  | _ :: rest, acc =>
    let (u, st1) := mkFreshLevelMVarPure st
    mkFreshLevelMVarsForPure st1 rest (u :: acc)

/-- Allocate one fresh universe level metavariable per parameter in `ps` without `Array.push`. -/
@[inline] def mkFreshLevelMVarsFor (ps : List Ix.Name) (acc : List Ix.Level) : IxElabM (Array Ix.Level) :=
  fun _ st =>
    let (us, st') := mkFreshLevelMVarsForPure st ps acc
    .ok us st'

/-- Pure first-order `mkConstWithFreshMVarLevels`. -/
def mkConstWithFreshMVarLevelsPure (ctx : ElabContext) (st : ElabState) (constName : Ix.Name) :
    ElabRes (Ix.Expr × Ix.Expr) :=
  match st.env.find? constName with
  | none =>
    .error { pos? := ctx.refPos?, msg := str% "unknown constant" }
  | some ci =>
    let cnst := Expr.ConstantInfo.getCnstPure ci
    match cnst.levelParams.toList with
    | [] => .ok (Expr.mkConst constName #[], cnst.type) st
    | ps =>
      let (us, st1) := mkFreshLevelMVarsForPure st ps []
      let expr := Expr.mkConst constName us
      let ty := substExprLevelParams cnst.levelParams us cnst.type
      .ok (expr, ty) st1

/-- Instantiate a constant's universe parameters with fresh level metavariables
    and return `(constExpr, instantiatedType)`. -/
@[inline] def mkConstWithFreshMVarLevels (constName : Ix.Name) : IxElabM (Ix.Expr × Ix.Expr) :=
  fun ctx st => mkConstWithFreshMVarLevelsPure ctx st constName

/-- Pure first-order `whnfForall`. -/
@[inline] def whnfForallPure (ctx : ElabContext) (st : ElabState) (fuel : Nat) (ty : Ix.Expr) : Ix.Expr :=
  match stripMData ty with
  | .forallE _ _ _ _ _ => ty
  | _                  => whnfPure ctx st fuel ty

/-- Return `ty` immediately if it is already a `.forallE`, otherwise call `whnf fuel ty`. -/
@[inline] def whnfForall (fuel : Nat) (ty : Ix.Expr) : IxElabM Ix.Expr :=
  fun ctx st => .ok (whnfForallPure ctx st fuel ty) st

/-- Unwrap `outParam T` / `semiOutParam T` / `optParam T _` / `autoParam T _` wrappers to `T`
    when allocating fresh metavariables so MVar type-checking never gets stuck on `outParam`! -/
def unwrapParamMarker (ty : Ix.Expr) : Ix.Expr :=
  let (fn, args) := getAppFnArgs (stripMData ty)
  match fn with
  | .const nm _ _ =>
    if (nm == Name.simple (str% "outParam") || nm == Name.simple (str% "semiOutParam")) && !args.isEmpty then
      args.getD (args.size - 1) ty
    else if (nm == Name.simple (str% "optParam") || nm == Name.simple (str% "autoParam")) && args.size >= 2 then
      args.getD 0 ty
    else ty
  | _ => ty

/-- Pure first-order `insertImplicitArgs`. -/
def insertImplicitArgsPure (ctx : ElabContext) (st : ElabState) :
    Nat → Ix.Expr → Ix.Expr → List Ix.Expr → (Ix.Expr × List Ix.Expr × Ix.Expr) × ElabState
  | 0, fn, fnTy, instGoals => ((fn, instGoals, fnTy), st)
  | fuel + 1, fn, fnTy, instGoals =>
    let fnTyWhnf := whnfForallPure ctx st 32 fnTy
    match stripMData fnTyWhnf with
    | .forallE nm dom body bi _ =>
      if bi == .implicit || bi == .strictImplicit || bi == .instImplicit then
        let (mvar, st1) := mkFreshExprMVarPure ctx st (unwrapParamMarker dom) nm
        let fn' := Expr.mkApp fn mvar
        let body' := instantiate1 body mvar
        let instGoals' := if bi == .instImplicit then mvar :: instGoals else instGoals
        insertImplicitArgsPure ctx st1 fuel fn' body' instGoals'
      else
        ((fn, instGoals, fnTyWhnf), st)
    | _ =>
      ((fn, instGoals, fnTyWhnf), st)

/-- Insert fresh metavariables for leading `.implicit`, `.strictImplicit`, and `.instImplicit`
    binders of `(fn, fnType)`, returning `(appliedFn, revInstGoals, remainingFnType)`. -/
@[inline] def insertImplicitArgs (fuel : Nat) (fn fnTy : Ix.Expr) (instGoals : List Ix.Expr) :
    IxElabM (Ix.Expr × List Ix.Expr × Ix.Expr) :=
  fun ctx st =>
    let (res, st') := insertImplicitArgsPure ctx st fuel fn fnTy instGoals
    .ok res st'

/-- Pure first-order `openForallMVars`. -/
def openForallMVarsPure (ctx : ElabContext) (st : ElabState) :
    Nat → Ix.Expr → Ix.Expr → List Ix.Expr → (Ix.Expr × List Ix.Expr × Ix.Expr) × ElabState
  | 0, fn, fnTy, instGoals => ((fn, instGoals.reverse, fnTy), st)
  | fuel + 1, fn, fnTy, instGoals =>
    let fnTyWhnf := whnfForallPure ctx st 32 fnTy
    match stripMData fnTyWhnf with
    | .forallE nm dom body bi _ =>
      let (mvar, st1) := mkFreshExprMVarPure ctx st (unwrapParamMarker dom) nm
      let fn' := Expr.mkApp fn mvar
      let body' := instantiate1 body mvar
      let instGoals' := if bi == .instImplicit then mvar :: instGoals else instGoals
      openForallMVarsPure ctx st1 fuel fn' body' instGoals'
    | _ =>
      ((fn, instGoals.reverse, fnTyWhnf), st)

/-- Open all leading `.forallE` binders of `fnType` as fresh metavariables, returning
    `(appliedFn, instGoals, resultType)` where `instGoals` are `[...]` instance subgoals. -/
@[inline] def openForallMVars (fuel : Nat) (fn fnTy : Ix.Expr) (instGoals : List Ix.Expr) :
    IxElabM (Ix.Expr × List Ix.Expr × Ix.Expr) :=
  fun ctx st =>
    let (res, st') := openForallMVarsPure ctx st fuel fn fnTy instGoals
    .ok res st'

/-- Extract the head constant name of the return type of a telescope (without allocating mvars). -/
def returnHeadConstName? : Nat → Ix.Expr → Option Ix.Name
  | 0, _ => none
  | fuel + 1, ty =>
    match stripMData ty with
    | .forallE _ _ body _ _ => returnHeadConstName? fuel body
    | e =>
      match getAppFn e with
      | .const nm _ _ => some nm
      | _             => none

def synthSolveSubGoalsWith (ctx : ElabContext)
    (recSynth : ElabState → Ix.Expr → Option Ix.Expr × ElabState) :
    ElabState → List Ix.Expr → Bool × ElabState
  | st0, [] => (true, st0)
  | st0, sg :: rest =>
    match inferTypePure ctx st0 32 sg with
    | .error _ => (false, st0)
    | .ok sgTy st1 =>
      match recSynth st1 sgTy with
      | (some sgVal, st2) =>
        let (sgOk, st3) := isDefEqPure ctx st2 32 sg sgVal
        if sgOk then synthSolveSubGoalsWith ctx recSynth st3 rest else (false, st3)
      | (none, st2) => (false, st2)

def synthTryLocalDeclsWith (ctx : ElabContext) (className : Ix.Name) (goalWhnf : Ix.Expr)
    (recSynth : ElabState → Ix.Expr → Option Ix.Expr × ElabState) :
    ElabState → List LocalDecl → Option Ix.Expr × ElabState
  | st0, [] => (none, st0)
  | st0, decl :: rest =>
    let mightMatch : Bool :=
      if decl.binderInfo == .instImplicit then
        match returnHeadConstName? 16 decl.type with
        | some cName => cName == className
        | none       => true
      else
        match stripMData decl.type with
        | .const cName _ _ => cName == className
        | .app _ _ _       =>
          match getAppFn decl.type with
          | .const cName _ _ => cName == className
          | _                => false
        | _ => false
    if !mightMatch then
      synthTryLocalDeclsWith ctx className goalWhnf recSynth st0 rest
    else
      let fvar := Expr.mkFVar decl.fvarId
      let ((cand, subGoals, resTy), st1) := openForallMVarsPure ctx st0 16 fvar decl.type []
      let (ok, st2) := isDefEqPure ctx st1 32 resTy goalWhnf
      if !ok then
        synthTryLocalDeclsWith ctx className goalWhnf recSynth st0 rest
      else
        let (subOk, st3) := synthSolveSubGoalsWith ctx recSynth st2 subGoals
        if !subOk then
          synthTryLocalDeclsWith ctx className goalWhnf recSynth st0 rest
        else
          (some (instantiateMVarsPure st3.mctx 32 cand), st3)

def synthTryGlobalInstsWith (ctx : ElabContext) (goalWhnf : Ix.Expr)
    (recSynth : ElabState → Ix.Expr → Option Ix.Expr × ElabState) :
    ElabState → List InstanceEntry → Option Ix.Expr × ElabState
  | st0, [] => (none, st0)
  | st0, entry :: rest =>
    match mkConstWithFreshMVarLevelsPure ctx st0 entry.instName with
    | .error _ => synthTryGlobalInstsWith ctx goalWhnf recSynth st0 rest
    | .ok (instConst, instTy) st1 =>
      let ((cand, subGoals, resTy), st2) := openForallMVarsPure ctx st1 16 instConst instTy []
      let (ok, st3) := isDefEqPure ctx st2 32 resTy goalWhnf
      if !ok then
        synthTryGlobalInstsWith ctx goalWhnf recSynth st0 rest
      else
        let (subOk, st4) := synthSolveSubGoalsWith ctx recSynth st3 subGoals
        if !subOk then
          synthTryGlobalInstsWith ctx goalWhnf recSynth st0 rest
        else
          (some (instantiateMVarsPure st4.mctx 32 cand), st4)

/-- Pure bounded backtracking typeclass synthesis (non-mutual `Nat.rec` on `fuel`,
    zero `WellFounded.fix`, zero `Nat.brecOn`, O(1) kernel reduction).
    Restricts untabled DFS to shallow depth (`<= 2` when `<= 6` ground instances, or 0-subgoal
    direct hit when `> 6` instances or `goalWhnf` contains unassigned MVars!) so multi-hop /
    polymorphic synthesis is handled by tabled `DiscrTree` `Meta.synthInstanceV2?` with ZERO
    exponential blowup or MVar memory explosion! -/
def synthInstancePure (ctx : ElabContext) :
    Nat → ElabState → Ix.Expr → Option Ix.Expr × ElabState
  | 0, st, _ => (none, st)
  | fuel + 1, st, goalType =>
    let shallowRec (s : ElabState) (_ : Ix.Expr) := (none, s)
    let goalWhnf := whnfPure ctx st 32 goalType
    let nextFuel := min fuel 1
    let recSynth (s : ElabState) (g : Ix.Expr) := synthInstancePure ctx nextFuel s g
    match getAppFn goalWhnf with
    | .const className _ _ =>
      match synthTryLocalDeclsWith ctx className goalWhnf recSynth st ctx.lctx.revDecls with
      | (some v, st1) => (some v, st1)
      | (none, st1) =>
        let matchingInsts := st1.env.instancesByClass.get? className |>.getD []
        if hasExprMVar goalWhnf || matchingInsts.length > 6 then
          -- Fast 0-subgoal direct-hit attempt only (zero untabled recursion); multi-hop goes to tabled `synthInstanceV2?`!
          synthTryGlobalInstsWith ctx goalWhnf shallowRec st1 (matchingInsts.take 24)
        else
          synthTryGlobalInstsWith ctx goalWhnf recSynth st1 matchingInsts
    | _ => (none, st)

/-- Bounded backtracking typeclass synthesis for `goalType : Ix.Expr`.
    1. Checks local context declarations in reverse order (innermost first).
    2. Checks registered global `env.instancesByClass` matching the head class name. -/
@[inline] def synthInstance? (fuel : Nat) (goalType : Ix.Expr) : IxElabM (Option Ix.Expr) :=
  fun ctx st =>
    let (res, st') := synthInstancePure ctx fuel st goalType
    .ok res st'

/-- Canonical TC instance ordering key (Pollack Defense 3):
    `(priority desc, local-before-imported, name asc)`. -/
def instanceEntryCanonLt (localSet : NameSet) (a b : InstanceEntry) : Bool :=
  if a.prio > b.prio then true
  else if a.prio < b.prio then false
  else
    let aLoc := localSet.contains a.instName
    let bLoc := localSet.contains b.instName
    if aLoc && !bLoc then true
    else if !aLoc && bLoc then false
    else Name.cmpStruct a.instName b.instName == .lt

/-- Sort typeclass instance bucket canonically by `(priority desc, local-before-imported, name asc)`. -/
def sortInstancesCanonical (localSet : NameSet) (entries : List InstanceEntry) :
    List InstanceEntry :=
  let rec insert (x : InstanceEntry) : List InstanceEntry → List InstanceEntry
    | [] => [x]
    | y :: ys => if instanceEntryCanonLt localSet y x then y :: insert x ys else x :: y :: ys
  entries.foldr insert []

end Ix.Frontend.Elab
